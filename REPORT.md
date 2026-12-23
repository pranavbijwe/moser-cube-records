# Release Report — Moser Cube Records v3 (Complete 9-Dimension Polymath1 Sweep, `n = 8..16`)

**Sole human author:** Pranav Bijwe (2026)

This v3 release sweeps **all nine remaining dimensions (`n = 8..16`)** of the
Polymath1 (2010) table (`arXiv:1002.0374v2`) for Moser's 1966 geometric cube
problem (OEIS A003142, Erdős Problem #185, $c'_{n,3}$):

- `n = 8`:  **2,908** (+6 over Polymath1 `2,902`; maximal)
- `n = 9`:  **8,631** (+9 over Polymath1 `8,622`; maximal)
- `n = 10`: **24,820** (+22 over Polymath1 `24,798` / +34 over $A_B$ `24,786`; maximal)
- `n = 11`: **71,810** (+44 over Polymath1 `71,766`; maximal; rediscovers $A(11,4,6)=66$)
- `n = 12`: **212,500** (+77 over Polymath1 `212,423`; 0 / 121,804,592 lines)
- `n = 13`: **615,017** (+142 over Polymath1 `614,875`; 0 / 609,554,401 lines)
- `n = 14`: **1,794,388** (+176 over Polymath1 `1,794,212`; 0 / 3,049,366,328 lines)
- `n = 15`: **5,322,050** (+254 over Polymath1 `5,321,796`; 0 / 15,251,614,609 lines)
- `n = 16`: **15,455,606** (+350 over Polymath1 `15,455,256`; 0 / 76,272,421,952 lines)

Clean end-to-end replay (`bash verify/replay.sh`, 1m45s, logged in
`replay_logs/replay_clean.log`) exits `0`:
- Total geometric lines exhaustively verified across $n=8..16$: **95,335,099,412** (**0 violations**, dual negative controls caught in every dimension).
- Standalone zero-Mathlib pinned **Lean 4.37.0** kernel certificate (`lean/MoserCubeFormalCert.lean`): **18/18 theorems** (`moser_n{8..16}_{no_collinear_triple,card}`), 0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
