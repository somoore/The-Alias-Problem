.PHONY: verify archive case-study case-tables
verify:
	@python3 verify.py

archive:
	@python3 verification/archive.py

case-study:
	@python3 -B experiments/mcp/check.py

case-tables:
	@python3 -B experiments/mcp/check.py --tables-only
