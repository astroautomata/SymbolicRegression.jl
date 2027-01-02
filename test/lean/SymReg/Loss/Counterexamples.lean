import SymReg.Loss.Witnesses

namespace SymReg.Loss
open DynExpr

/-- An explicit index list should select columns, targets and weights for the
ordinary elementwise objective just as a SubDataset does. -/
def explicit_index : Prop :=
  ∀ (e : Expr) (d : Dataset) (o : Options) (idx : List Nat),
    o.lossFunction = none → o.lossFunctionExpression = none →
    (evalLoss e d o true (some idx)).map Prod.fst =
      (evalLoss e { d with indices := some idx } o).map Prod.fst

theorem explicit_index_refuted : ¬ explicit_index := by
  intro h
  let run := numericDataset [[.fin 1], [.fin 3]] (some [.fin 0, .fin 0]) (some [.fin 1, .fin 3])
  let d := run.toOption.get (by decide +kernel)
  let e := Expr.expression (.feature 1) 0
  have hbad := h e d squaredOptions [1] rfl rfl
  have hdifferent :
      (evalLoss e d squaredOptions true (some [1])).map Prod.fst ≠
        (evalLoss e { d with indices := some [1] } squaredOptions).map Prod.fst := by
    decide +kernel
  exact hdifferent hbad

end SymReg.Loss
