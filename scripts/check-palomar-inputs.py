import hashlib
import importlib.metadata
import pathlib
import sys

import json
import jsonschema
import yaml

from scripts.source_requirements import inspect_lean_sources
from scripts.submission_contract import load_formalization_metadata
from scripts.verify_submission import load_comparator_config

root = pathlib.Path.cwd()
metadata_file = root / "formalization.yaml"
schema_file = pathlib.Path(sys.argv[1])
schema = json.loads(schema_file.read_text())
metadata = yaml.safe_load(metadata_file.read_text())
print("Python", sys.version.split()[0], "PyYAML", yaml.__version__, "jsonschema", importlib.metadata.version('jsonschema'))
print("Schema", schema['$id'])
print("Schema SHA-256", hashlib.sha256(schema_file.read_bytes()).hexdigest())
print("Metadata SHA-256", hashlib.sha256(metadata_file.read_bytes()).hexdigest())
jsonschema.Draft7Validator(schema).validate(metadata)
print("formalization.yaml v0.4 schema: PASS")
_ = load_formalization_metadata(metadata_file)
print("Palomar metadata minimum: PASS")
source_report, issues = inspect_lean_sources(root)
for issue in issues:
    print(issue)
if issues:
    raise SystemExit(1)
print("Palomar source header and length checks: PASS for", source_report['files_checked'], "files")
for config in ("comparator.json", "comparator.components.json"):
    result = load_comparator_config(root / config)
    print(config + ": PASS", result['theorem_names'], result['permitted_axioms'])
