# Programs of the independent referee

Written by the independent AI referee (OpenAI Codex) of `../../reviews/`. They are unchanged apart from a usage header.

- `audit.py` (report ANS-001): `python3 audit.py exhaustive > exhaustive.json` takes about a second;
  `python3 audit.py windows > windows.json` takes several minutes.
- `check_emitters.py` (report ANS-002): `python3 check_emitters.py --terms 200000` writes `check_results.json` to the
  current folder.
- `exhaustive.json`, `windows.json`, `check_results.json`, `early_counterexamples.json`: the outputs the referee recorded.

Re-run on 2026-12-05:
- `audit.py` reproduced `exhaustive.json` (the same statistics) and `windows.json` (byte-identical).
- `check_emitters.py` reproduced every entry of `check_results.json`. It also writes one more key,
  `unrestricted_6_4_identity_failures`; the referee recorded those five initial-index failures separately in
  `early_counterexamples.json`.
