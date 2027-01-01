import Core.Return187
open Lean Meta Elab Command
-- Specialize only the two former Hilbert arguments. Keep all other binders.
run_cmd liftTermElabM do
  for old in [`II177.cor11,`II177.cor12,`II177.evaluated,`II178.collision,
      `II175.cor29,`II183.cor51,`II183.finiteLift,`II185.cor52] do
    let ci ← getConstInfo old
    let name := `II187 ++ old.getString!.toName
    forallTelescope ci.type fun xs _ => do
      let mut args := #[]
      let mut keep := #[]
      let mut field := none
      for x in xs do
        let n := (← x.fvarId!.getDecl).userName
        if n == `C then field := some x
        if n == `hU || n == `hL then
          let some c := field | throwError "No C"
          let v ← withLocalDeclD `t (mkConst `Nat) fun t => do
            mkLambdaFVars #[t] (← mkAppM (if n == `hU then `II182.upper else `II187.lower) #[c,t])
          args := args.push v
        else
          args := args.push x
          keep := keep.push x
      let val ← mkLambdaFVars keep (mkAppN (mkConst old) args)
      let ty ← inferType val
      addDecl (.thmDecl {name,levelParams := [],type := ty,value := val})

theorem II187.separation (C σ : Type) [Field C] [IsAlgClosed C] [Fintype σ] :
    A152.SeparationStatement C σ :=
  A165.separation (A173.hilbertUpper C σ) (A186.hilbertLower C σ)
