# Verification record

- Lean v4.33.1, Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
- Both modules compiled on the pinned libraries with one thread and warnings treated as errors; fresh import probe file also exited zero. The exact outputs are in [axioms.txt](axioms.txt). Seven probes are on the arithmetic recurrence (under explicitly stated digit-law assumptions); one is on finiteness of the state space. Only the standard Lean axioms occur. The full paper theorem is not formalized.
- `python3 verification/check.py` checks 100,914 small arrays, 454,113 carries, 3,354 singular small arrays, 9,648 deep signed arrays, 3,216 tested singular registers at depth, and 110,250 simultaneous recurrence register checks. Sums and divisions are exact. These are finite regression cases, not a proof of the infinite statement.
- Independent mathematical reviews checked the actual center-set lift, exact Q10.9 formulation and scope, recurrence at singular coordinates, uniqueness of block recognition, and interpretation through whole-tile patches. The publication does not claim external peer review or priority.
