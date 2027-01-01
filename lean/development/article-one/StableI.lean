import StableI.Face
import StableI.FaceLocalBound
import StableI.Closures

/-!
# Article I-R8 · maintained additions

`StableI` collects the maintained additions for the stable edition I-R8 of
"Mahler Equations in Several Bases: Rank and Algebraic Relations among Values".
The historical formalization is the library `ArticleI` of the pinned project;
nothing here changes it.

* `StableI.Face` (module and namespace): Theorem 2.8 (two-prime face criterion,
  label `face`) with no subspace theorem, either in its constants or in its
  import closure.
* `StableI.FaceLocalBound`: Theorem 8.1 under the face condition (label
  `localbound`), at a complex and at a finite place, with no subspace theorem
  in its constants. This module imports historical modules whose import
  closure contains the provider library; it uses none of its constants.
* `StableI.Closures` (namespace `StableI.Closed`): closed forms of the
  remaining historical statements that took Matveev's bound or Theorem A(3)
  as a premise, discharged by `Port103.realQ` and `Port103.third`.

Audits: `audit/Face.lean` (dependencies and types), `audit/FaceAdversarial.lean`.
-/
