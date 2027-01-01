import ArticleOne.BJointDegree
noncomputable section
namespace I6B
open ArticleI MvPolynomial Elim
open scoped Classical
variable {I T : Type} [Fintype T] {k d H b e u L d₀ : ℕ} {α : K}

def outputs (m C : T → ℕ) (w : Fin e → K) (q : T → K)
    (W : T → MvPolynomial (Fin k) (Polynomial K)) (α : K)
    (x : Inputs k d H b e u m C) (t : T) :=
  joint (m t) α (q t) (encode x.1) (W t) (encodeCo w (x.2 t))

set_option maxHeartbeats 1000000 in
theorem auxiliary (ha : InDisc α) (hd : 0 < d₀) (hl : 0 < L)
    {P : MvPolynomial I K} (hp : P ≠ 0) (deg : P.totalDegree ≤ u) (le : u ≤ d)
    (m C : T → ℕ) (hm : ∀ t, 0 < m t)
    (A : T → I → Fin k → K) (li : ∀ t, LinearIndependent K (A t)) (B : T → I → Polynomial K)
    (q : T → K) (nq : ∀ t, q t ≠ 0)
    (a : I → ℕ → K) (v : Fin k → ℕ → K) (x : I → ℂ)
    (vx : Values (fun i => PowerSeries.mk (a i)) α x) (rel : P.eval₂ embed x = 0)
    (rep : ∀ t i, Represents (PowerSeries.mk (fun n => liftSeq (m t) (a i) n -
      ∑ j, A t i j * v j n)) (B t i) (den L))
    (w : Fin e → K) (lw : LinearIndependent ℚ w) (bounds : T → Finset K)
    (bd : ∀ z : Inputs k d H b e u m C, ∀ t s n,
      ((outputs m C w q (fun t => multiple P (A t) (B t) d₀ L u) α z t).coeff s).coeff n ∈ bounds t)
    (size : (∏ t, (bounds t).card^(m t*(d+k).choose k)) <
      b^((H+1)*(d+k).choose k) * ∏ t, (C t)^(e*(m t*(d-u+k).choose k))) :
    ∃ z z' : Box k d H b, encode z - encode z' ≠ 0 ∧
      ∀ t r, r^(m t) = α → ∀ y : Fin k → ℂ, Values (fun j => PowerSeries.mk (v j)) r y →
        (fiber r (encode z - encode z')).eval₂ embed y = 0 := by
  let _ : DecidableEq (T → MvPolynomial (Fin k) (Polynomial K)) := Classical.decEq _
  let X := Inputs k d H b e u m C
  let W := fun t => multiple P (A t) (B t) d₀ L u
  let F : X → _ := outputs m C w q W α
  have cmp : (Finset.univ.image F).card < Fintype.card X := by
    rw [input_card u m C hm]
    apply lt_of_le_of_lt _ size
    apply output_card m hm _ bounds
    · rintro _ h t
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact joint_degree _ _ _ (pol_degree _).1 ((multiple_degree _ _ _ _ _ _).trans deg)
        (pol_degree _).1 le
    · rintro _ h t s
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact residue_short (hm t) _ _
    rintro _ h
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
    exact bd z
  have inj : Function.Injective (fun z : X => (encode z.1,fun t => encodeCo w (z.2 t))) := by
    intro z z' h
    apply Prod.ext (encode_inj (congrArg Prod.fst h))
    exact funext fun t => encodeCo_inj w lw (congrFun (congrArg Prod.snd h) t)
  obtain ⟨z,z',ne,zeros⟩ := joint_zeros ha hd hl hp deg m hm A li B q nq a v x vx rel rep
    (fun z : X => encode z.1) (fun z t => encodeCo w (z.2 t)) inj
    (fun z t s => (pol_degree _).2 s |>.trans_lt (Nat.sub_lt (hm t) (by decide))) cmp
  exact ⟨z.1,z'.1,ne,zeros⟩
end I6B
