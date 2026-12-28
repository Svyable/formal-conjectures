/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Lean
public meta import FormalConjecturesUtil.Attributes.Basic
public meta import FormalConjecturesUtil.Metadata

/-! # Optional compiled statement and local-candidate evidence

Preserve the native category and formal-proof metadata, distinguish statement
changes from annotation changes, and check explicitly supplied local candidates.
This does not follow proof URLs or decide registry equivalence.
-/

@[expose] public meta section

open Lean ProblemAttributes FormalConjectures.Metadata

namespace StatementEvidence

/-- Ignore binder spellings and elaborator metadata, not binder kinds or indices. -/
partial def eraseMarkers : Expr → Expr
  | .forallE _ t b bi => .forallE .anonymous (eraseMarkers t) (eraseMarkers b) bi
  | .lam _ t b bi => .lam .anonymous (eraseMarkers t) (eraseMarkers b) bi
  | .app f a => .app (eraseMarkers f) (eraseMarkers a)
  | .letE _ t v b nd => .letE .anonymous (eraseMarkers t) (eraseMarkers v) (eraseMarkers b) nd
  | .proj n i e => .proj n i (eraseMarkers e)
  | .mdata _ e => eraseMarkers e
  | e => e

/-- Canonical names for the declaration's universe parameters, in declaration order. -/
def normalizedType (info : ConstantInfo) : Expr :=
  info.type.instantiateLevelParams info.levelParams
    (List.range info.levelParams.length |>.map fun i => Level.param (.num .anonymous i))

/-- A structural review key, not a definitional equality or implication claim. -/
def typeKey (info : ConstantInfo) : String :=
  reprStr (info.levelParams.length, eraseMarkers (normalizedType info))

def kindString : FormalProofKind → String
  | .formalConjecturesProof => "formal_conjectures"
  | .lean4 => "lean4"
  | .otherSystem => "other_system"

/-- The native condition declarations are themselves statement evidence. -/
def conditionInfo (env : Environment) (n : Name) : Json :=
  Json.mkObj [("name", toJson n.toString),
    ("statementKey", toJson ((env.find? n).map typeKey))]

def proofInfo (env : Environment) (tag : FormalProofTag) : Json :=
  let info : FormalProofInfo := ⟨kindString tag.proofKind, tag.proofLink, tag.conditions.map Name.toString⟩
  Json.mkObj [("annotation", info.toJson),
    ("conditions", toJson (tag.conditions.map (conditionInfo env))),
    ("externalMatch", toJson "unknown: annotation only")]

def allowed (n : Name) : Bool :=
  n == `propext || n == `Classical.choice || n == `Quot.sound

/-- Check only an explicitly supplied candidate in this same compiled environment.
Do not turn URL reachability or the target's expected placeholder into a proof claim. -/
def localCandidate (target : ConstantInfo) (candidate : Name) : CoreM Json := do
  let env ← getEnv
  let some c := env.find? candidate
    | return Json.mkObj [("name", toJson candidate.toString), ("status", toJson "not_loaded")]
  let .thmInfo _ := c
    | return Json.mkObj [("name", toJson candidate.toString), ("status", toJson "not_a_theorem")]
  let typeMatches ← if target.levelParams.length == c.levelParams.length then
      Meta.MetaM.run' (Meta.isDefEq (normalizedType target) (normalizedType c))
    else pure false
  let ax ← collectAxioms candidate
  let bodyAvailable := (c.value? true).isSome
  let standard := ax.all allowed
  let status := if !typeMatches then "type_mismatch"
    else if !bodyAvailable then "body_unavailable"
    else if !standard then "nonstandard_axioms"
    else "local_type_matches_standard_axiom_report"
  return Json.mkObj [("name", toJson candidate.toString), ("status", toJson status),
    ("typeMatches", toJson typeMatches), ("bodyAvailable", toJson bodyAvailable),
    ("axioms", toJson (ax.map Name.toString)), ("axiomCoverage", toJson "legacy-collector-unresolved-unknown"),
    ("linkIdentity", toJson "unknown: local candidate not bound to external URL")]

def capture (n : Name) (candidate : Option Name) : CoreM Json := do
  let env ← getEnv
  let some target := env.find? n
    | return Json.mkObj [("name", toJson n.toString), ("status", toJson "not_loaded")]
  let cats := (← getTags).filter (·.declName == n)
  let tags := (← getFormalProofTags).filter (·.declName == n)
  let proofs := (tags.map (proofInfo env)).qsort (fun a b => a.compress < b.compress)
  let categories := (cats.map (fun t => toString t.category)).qsort (· < ·)
  let question ← getQuestionKind? n
  let body := target.value? true
  let candidateResult ← match candidate with
    | none => pure Json.null
    | some c => localCandidate target c
  return Json.mkObj [
    ("name", toJson n.toString), ("status", toJson "loaded"),
    ("module", toJson ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString)),
    ("statementKey", toJson (typeKey target)),
    ("typeConstants", toJson (target.type.getUsedConstants.qsort Name.lt |>.map Name.toString)),
    ("categories", toJson categories), ("formalProofs", toJson proofs),
    ("question", toJson (question.map toString)),
    ("bodyHasSorry", toJson (body.map Expr.hasSorry)), ("localCandidate", candidateResult)]

end StatementEvidence

/-- Numeric file components are string names, not numeric Name indices. -/
def moduleName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

/-- CLI: module target [candidate-module candidate-name]. Imports trusted built modules only. -/
unsafe def main (args : List String) : IO Unit := do
  let (mod, target, candidate) ← match args with
    | [m, t] => pure (moduleName m, t.toName, none)
    | [m, t, cm, c] => pure (moduleName m, t.toName, some (moduleName cm, c.toName))
    | _ => throw <| IO.userError "usage: statement_evidence MODULE TARGET [CANDIDATE_MODULE CANDIDATE]"
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let extra := (candidate.map (fun p => #[{module := p.1 : Import}])).getD #[]
  let env ← importModules (#[{module := mod}] ++ extra) {} (trustLevel := 0)
    (loadExts := true) (level := .private)
  let result ← (StatementEvidence.capture target (candidate.map Prod.snd)).toIO'
      {fileName := "", fileMap := default} {env}
  IO.println (Json.mkObj [("schema", toJson "fc-statement-evidence/v1"),
    ("lean", toJson Lean.versionString), ("target", result)]).compress
