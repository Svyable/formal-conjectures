from compare import compare
import json
from pathlib import Path
import sys
root=Path(sys.argv[1])
read=lambda n:json.loads((root/f"{n}.json").read_text())
pair=lambda n:compare(read("before-"+n),read("after-"+n))
for n in ("strengthened","weakened"):
    d=pair(n)
    assert d["statementChanged"] and not d["categoryChanged"] and not d["proofAnnotationChanged"]
d=pair("linkOnly")
assert not d["statementChanged"] and d["proofAnnotationChanged"] and not d["categoryChanged"]
d=pair("categoryOnly")
assert not d["statementChanged"] and not d["proofAnnotationChanged"] and d["categoryChanged"]
assert pair("renamedOld")["status"]=="missing_in_at_least_one_environment"
d=pair("conditionalLink")
assert not d["statementChanged"] and not d["proofAnnotationChanged"] and d["conditionEvidenceChanged"]
for n,status in (("good","local_type_matches_standard_axiom_report"),("wrong","type_mismatch"),
                 ("usesPlaceholder","nonstandard_axioms"),("missing","not_loaded")):
    d=read(n)["target"]
    assert d["bodyHasSorry"] is True and d["localCandidate"]["status"]==status,d
a=read("before-categoryOnly"); b=json.loads(json.dumps(a)); b["target"]["formalProofs"]=[{"annotation":{"kind":"lean4","link":"https://example.invalid/new","conditions":[]},"conditions":[]}]; assert compare(a,b)["proofAnnotationChanged"] and not compare(a,b)["conditionEvidenceChanged"]
assert "sorryAx" in read("usesPlaceholder")["target"]["localCandidate"]["axioms"]
print("FC statement, metadata, conditional-assumption and actual local candidate controls passed")
for n in ("strengthened","weakened","linkOnly","categoryOnly","renamedOld","conditionalLink"):
    print(n,json.dumps(pair(n),sort_keys=True))
