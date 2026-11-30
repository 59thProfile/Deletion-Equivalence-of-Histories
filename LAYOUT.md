# Proposed layout for the new repository

This repository is already laid out the way it could live on its own. Moving it is `git remote add origin <url> &&
git push -u origin main`; the history, including the preregistration commit `75feb6e`, comes along.

```
math-spikes/
  README.md            what the spikes are and the rules they follow
  RESULTS.md           the four verdicts, the numbers, and what went wrong
  LAYOUT.md            this file
  common/guard.py      records the commit of every run and refuses a dirty tree
  s1-merge/            PREREG.md, run.py (--self-test), results/s1.json
  s2-backout/          PREREG.md, run.py (--self-test), posthoc.py (labelled not preregistered), results/
  s3-sheet/            PREREG.md, run.py (--self-test, --export), check_page.mjs, page/index.html, results/
  s4-blame/            PREREG.md (with addendum 1), run.py (--self-test), results/
```

## Conventions worth keeping

- One directory per spike. `PREREG.md` lands in its own commit before any code for that spike. Changes after that are
  numbered addenda, each committed before the run it affects.
- `run.py` with no arguments is the preregistered run and writes `results/<spike>.json` with the commit sha in it.
  `run.py --self-test` runs the plants. Exit codes: 0 pass, 1 a finding, 2 could not measure.
- Post hoc analysis lives in a separate file whose docstring says it was not preregistered.
- Python 3 standard library only, and Node for the one page check, so a fresh clone runs with nothing installed.

## Suggested next additions

- A `Makefile` or `run-all.sh` that runs every self-test, then every preregistered run, and fails on any FAIL verdict.
- A pages directory (or GitHub Pages) that serves `s3-sheet/page/index.html` and future demos.
- A `paper/` link or copy of "When Is Counterfactual Deletion Tractable?" so the theorems the spikes cite sit beside
  them.
