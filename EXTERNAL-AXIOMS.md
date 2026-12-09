# External Axioms

`Entanglement` introduces no custom axioms. Audited declarations depend only on Lean 4's standard axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

Verify locally with:

```bash
lake env lean Entanglement/AuditAxioms.lean
lake comparator
```
