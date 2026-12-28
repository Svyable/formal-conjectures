import json
from pathlib import Path
import sys

def compare(a,b):
    if (a["schema"],a["lean"],a["target"]["name"]) != (b["schema"],b["lean"],b["target"]["name"]):
        return {"status":"not_comparable"}
    x,y=a["target"],b["target"]
    if x["status"]!="loaded" or y["status"]!="loaded":
        return {"status":"missing_in_at_least_one_environment","before":x["status"],"after":y["status"]}
    return {"status":"loaded_both","name":x["name"],
            "statementChanged":x["statementKey"]!=y["statementKey"],
            "typeConstantsChanged":x["typeConstants"]!=y["typeConstants"],
            "categoryChanged":x["categories"]!=y["categories"],
            "proofAnnotationChanged":[z["annotation"] for z in x["formalProofs"]]!=[z["annotation"] for z in y["formalProofs"]],
            "conditionEvidenceChanged":sorted((z["conditions"] for z in x["formalProofs"] if z["conditions"]),key=lambda z:json.dumps(z,sort_keys=True))!=sorted((z["conditions"] for z in y["formalProofs"] if z["conditions"]),key=lambda z:json.dumps(z,sort_keys=True)),
            "questionChanged":x["question"]!=y["question"],"moduleChanged":x["module"]!=y["module"],
            "placeholderBefore":x["bodyHasSorry"],"placeholderAfter":y["bodyHasSorry"],
            "externalProofMatch":"unknown; metadata is not a statement certificate"}

if __name__=="__main__":
    a,b=(json.loads(Path(p).read_text()) for p in sys.argv[1:3])
    print(json.dumps(compare(a,b),sort_keys=True,indent=2))
