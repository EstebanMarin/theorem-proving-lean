# Theorem Proving in Lean 4 — Examples

Worked examples for each chapter of
[Theorem Proving in Lean 4](https://lean-lang.org/theorem_proving_in_lean4/).
The chapter files use core Lean only; Mathlib is a dependency for
experiments and for the Mathlib tactics in the tips page below.

## Build

```sh
lake build
```

Files live in `TPIL/`, one per chapter (`Ch02` … `Ch12`).

## Explainers

Interactive HTML pages in `explainers/`. Open `explainers/index.html` in a
browser; no server needed.

| page | what it covers |
|---|---|
| `ch02-type-theory-for-engineers.html` | types, terms and universes |
| `ch02-dependent-pairs.html` | Σ types |
| `ch02-namespace-vs-section.html` | what each one scopes |
| `ch03-picking-a-side.html` | `Or.inl`, `Or.inr`, `Or.elim`, `em` |
| `ch04-quantifiers.html` | ∀ as a function, ∃ as a box, equality, `calc` |
| `ch05-tactics.html` | tactic workbench: goal window, which-tactic route, stepper, dictionary, quiz |
| `ch05-cheatsheet.html` | one-page cheat sheet: read the goal, pick the next tactic, placeholders, common mistakes |
| `lean-tricks.html` | make Lean find the proof: `exact?`, `apply?`, `rw?`, `simp?`, `hint`, `aesop?`, automatic closers, lookup commands, `plausible`, Emacs keys |

## Tips: let Lean help

- Stuck on a goal? Try `exact?`. It prints `Try this: exact …`.
- `simp?` shows which lemmas `simp` used, so you can write `simp only […]`.
- `omega` closes linear arithmetic on ℕ/ℤ; `decide` closes finite, computable goals.
- `#check name` shows what a lemma says; `#print name` shows a proof term.
- Leave holes with `sorry` or `refine … ?_` and read the goal at the hole.

See `explainers/lean-tricks.html` for the full list, with real output.
