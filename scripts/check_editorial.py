"""Check the Fermat review record before running an expensive replay.

The reviewer checks mathematical meaning. This guard checks that the reviewed
words, theorem selection and input files still match the candidate.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

import yaml


def require(condition, message):
    if not condition:
        raise ValueError(message)


def text_in(quote, body):
    return (isinstance(quote, str) and quote.strip()
            and " ".join(quote.split()) in " ".join(body.split()))


def check_account(root: Path, abstract: str):
    record = (root / "abstract-coverage.json").read_bytes()
    data = json.loads(record)
    review = data["review"]
    require(data["schema_version"] == 2 and review["decision"] == "pass"
            and review["method"] == "manual-semantic-review"
            and review["independent"] is True and review["reviewer"].strip()
            and review["rationale"].strip(), "An independent review is required")
    paths = {
        "metadata": "formalization.yaml", "comparator": "comparator.json",
        "challenge": "Challenge.lean", "solution": "Solution.lean",
        **{s: s for s in ("README.md", "LOCAL_VERIFICATION.md", "SOURCE_PROVENANCE.md",
                          "lake-manifest.json", "lean-toolchain", "lakefile.toml")},
    }
    for label in ("metadata", "comparator"):
        require(data[label + "_path"] == paths[label], f"Wrong {label} path")
    actual = {k: sha256((root / p).read_bytes()).hexdigest() for k, p in paths.items()}
    require(actual == data["input_sha256"], "Reviewed files changed. Review the new wording and inputs.")

    config = json.loads((root / "comparator.json").read_text())
    require((config["challenge_module"], config["solution_module"]) == ("Challenge", "Solution"),
            "Review module selection changed")
    require(config["definition_names"] == review["definitions"], "Review definitions changed")
    selected = config["theorem_names"]
    families = data["families"]
    mapped = Counter(name for f in families for name in f["theorems"])
    require(selected and len(set(selected)) == len(selected) and mapped == Counter(selected),
            "Each selected theorem needs exactly one family")
    require(len({f["id"] for f in families}) == len(families), "Duplicate family")
    readme = (root / "README.md").read_text()
    for family in families:
        require(family["boundary_test"].strip() and family["account"].strip()
                and family["theorems"], f"Missing scope or boundary for {family['id']}")
        for key, body in (("abstract_quotes", abstract), ("readme_quotes", readme)):
            quotes = family[key]
            require(isinstance(quotes, list) and quotes and all(text_in(q, body) for q in quotes),
                    f"Review excerpt missing for {family['id']} in {key}")

    challenge = (root / "Challenge.lean").read_text()
    attached = {"FermatRank." + name: prose for prose, name in re.findall(
        r"/--((?:(?!-/).)*)-/\s*theorem\s+(\w+)", challenge, re.DOTALL)}
    require(set(data["docstring_quotes"]) == set(selected), "Check the selected docstrings")
    for name, quote in data["docstring_quotes"].items():
        require(text_in(quote, attached.get(name, "")), f"Missing attached account for {name}")
    return {"review_sha256": sha256(record).hexdigest(), "reviewed_inputs": actual,
            "selected_theorems": len(selected)}


def check_candidate(root, commit, pipeline):
    # Use the same pinned validator and options as the downstream workflow.
    from scripts.submission_contract import load_formalization_metadata, submission_request

    workflow = yaml.safe_load((root / ".github/workflows/full-rehearsal.yml").read_text())
    job = workflow["jobs"]["full_verification"]
    require("manifest_guard" in job["needs"] and job["uses"].endswith("@" + pipeline)
            and job["with"]["pipeline_commit"] == pipeline, "Check the rehearsal dependency and pin")
    request, _ = submission_request({"inputs": {
        "repository": "shaikidris/fermat-prime-rank-palomar", "commit": commit,
        "request_id": commit[:12], "options": job["with"]["options"],
    }})
    require(request["comparator_config_path"] == "comparator.json"
            and request["authorization_relationship"] == "I am a responsible author or maintainer",
            "Inspect the supplied rehearsal options")
    metadata = load_formalization_metadata(root / "formalization.yaml")
    return check_account(root, metadata["project"]["description"])
