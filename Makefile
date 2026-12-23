.PHONY: verify archive
verify:
	@python3 verify.py

archive:
	@python3 verification/archive.py
