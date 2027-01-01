import StableI.Face.ChainFinal

/-!
# Theorem 2.8 of Article I-R8 without the subspace theorem

This module is a separately buildable target: `lake build StableI.Face`.
Neither its constants nor its import closure contain the library that proves
the subspace theorem (`audit/Face.lean`, `lean/tools/check_face_imports.py`).

Main result: `StableI.Face.specializes`, whose type is the same expression as
the type of the historical `I4Base.PrintedFace.specializes` (Theorem 2.8,
label `face`).

| File | Content |
|---|---|
| `Face/Dominance.lean` | valuation-dominance criterion for determinants (Lemma 7.4) |
| `Face/RayDeterminant.lean` | separation of weights, top-heavy schedule, ray determinants |
| `Face/RayMultipliers.lean` | the interface `RayMultiplierSupply` and its two providers |
| `Face/Chain.lean`, `Face/ChainFinal.lean` | the upper chain, generated from the baseline |
| `Face/Evaluation.lean` | six evaluation lemmas, generated, for compile-time independence |
-/
