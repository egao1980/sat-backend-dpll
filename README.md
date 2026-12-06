# sat-backend-dpll

[sat-protocol](https://github.com/egao1980/sat-protocol) backend: DPLL with unit propagation, pure-literal elimination and decision heuristics (pluggable decision order). A CDCL backend: [sat-backend-cdcl](https://github.com/egao1980/sat-backend-cdcl).

**Status:** 0.2.0 (slice L2, Track L). DRAT proofs since 0.2.0 (sat-protocol 0.4.0). Brief: [cl-stack/docs/capabilities/logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/logic.md).

Loading `sat-backend-dpll` makes a `dpll-backend` the default `sat-protocol:*sat-backend*` when none is set. `(make-instance 'dpll-backend :heuristic :first :pure-literals nil)` selects the plain first-variable search; `dpll-backend-statistics` reports decisions, propagations, pure literals and conflicts of the last call. Tests: sat-protocol's conformance suite plus DPLL-specific tests.

## Proofs (0.2.0)

The backend has sat-protocol's `:proof` feature (sat-protocol 0.4.0). With a sink, an UNSAT answer comes with a DRAT proof:

```lisp
(solve cnf :proof *standard-output*)          ; DRAT text
(let ((c (make-proof-collector)))
  (solve cnf :proof c)
  (proof-record-lines (first (proof-records c))))
```

- One clause per refuted branch: the negated path (assumptions and decision values). RUP.
- One clause per pure literal: the literal, then the negated path. RAT on the literal.
- A refuted subtree's clauses are deleted once its parent's clause is in.
- The search is the same with or without a sink. Without one, the only cost is a NIL test per refuted branch (PHP(10,9), 362879 decisions: 646 ms against 603 ms for 0.1.0; a collector 1.7 s, DRAT text to a null stream 1.9 s).

## License

MIT, see [LICENSE](LICENSE).
