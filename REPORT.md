# Release Report — Moser Cube Records v2 (`n = 8..13`)

**Sole human author:** Pranav Bijwe (2026)

This v2 release extends `pranavbijwe/moser-cube-records` from four to six
consecutive certified lower bounds for Moser's 1966 geometric cube problem
(OEIS A003142, Erdős Problem #185, $c'_{n,3}$):

- `n = 8`: **2,908** (+6 over Polymath1 2010 `2,902`; maximal)
- `n = 9`: **8,631** (+9 over Polymath1 2010 `8,622`; maximal)
- `n = 10`: **24,820** (+22 over Polymath1 2010 `24,798` / +34 over $A_B$ `24,786`; maximal)
- `n = 11`: **71,810** (+44 over Polymath1 2010 `71,766`; maximal)
- `n = 12`: **212,500** (+77 over Polymath1 2010 `212,423`; 0 / 121,804,592 lines)
- `n = 13`: **615,017** (+142 over Polymath1 2010 `614,875`; 0 / 609,554,401 lines)

Clean end-to-end replay (`bash verify/replay.sh`, logged in
`replay_logs/replay_clean.log`) exits `0`:
- Python stdlib all-lines verifier (`n = 8..11`): 30,337,530 lines checked, 0 violations.
- C++20 `-O3` pairwise + all-lines verifier (`n = 8..11`): 2,923,775,478 pairs, 0 violations, NC1+NC2 caught.
- C++20 `-O3` dual-engine all-lines + parity-bucketed pairs verifier (`n = 12, 13`): 731,358,993 lines checked, 0 violations, exact Engine A/B 2-pt match, NC1+NC2 caught.
- Standalone zero-Mathlib pinned **Lean 4.37.0** kernel certificate (`lean/MoserCubeFormalCert.lean`): **12/12 theorems** (`moser_n{8..13}_{no_collinear_triple,card}`), 0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
