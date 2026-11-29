# OEIS A005150: digit changes and digit counts in the look-and-say sequence

A Lean proof of the full registered conjunction for seed 1 and OEIS offset 1. The conjectures are due to Bill McEachen and Ya-Ping Lu; @jrflga contributed the upstream Lean statement. The Conway atom data follow the [cosmological decay table](https://en.wikipedia.org/wiki/Look-and-say_sequence#Cosmological_decay). No claim of worldwide priority.

The seed at term 8 splits into two atoms. Certified stable boundaries reduce all later words to an integer incidence recurrence. After a further 17 shifts, a degree-73 polynomial annihilates the orbit. Synthetic division isolates the growing mode; a certified polynomial remainder bounds the residual by a multiple of 1.29^n. Interval arithmetic on 74 exact samples bounds the absolute digit-change amplitude and the limiting signed digit frequency.

`Solution.lean` checks the full proposition using only `propext`, `Classical.choice` and `Quot.sound`. With Lean v4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474 on the Lean path, run `bash replay.sh` from this directory. `Defs.lean` contains the upstream definitions, not its conjectured theorem. `statement.lean` is the unmodified upstream statement. `oeis-a005150.lean` is the one-file submission version. Modular kernel verification is distinct from official checker acceptance.
