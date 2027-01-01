import Core.Law168
noncomputable section
namespace II168
open MvPolynomial
variable {J Ω E : Type} [Field Ω] [Field E] {n l : ℕ}
    (A B D : J → Ω) [hp : Fact l.Prime] [CharP Ω l]
    [LinearOrder (J × Fin n)]
    (earlier : ∀ i : J, ∀ k j : Fin n, k.val < j.val → (i,k) < (i,j))
    (z : J × Fin n)

abbrev Seg {K : Type} [LinearOrder K] (i : K) := Option (Set.Iio i)

def pred (i : J × Fin n) : Option (J × Fin n) :=
  if h : 0 < i.2.val then some (i.1,⟨i.2.val-1,by omega⟩) else none

include earlier in
theorem parents :
    ∃ p : Seg z → Option (Seg z),
      (∀ i j, p i = some j → initial z j < initial z i) ∧
      ∀ i, Option.map (initial z) (p i) = pred (initial z i) := by
  have H (i : Seg z) : ∃ o : Option (Seg z),
      (∀ j, o = some j → initial z j < initial z i) ∧
      Option.map (initial z) o = pred (initial z i) := by
    by_cases h : 0 < (initial z i).2.val
    · let k : Fin n := ⟨(initial z i).2.val-1,by omega⟩
      have lt : ((initial z i).1,k) < initial z i :=
        earlier _ k (initial z i).2 (by simp [k];omega)
      obtain ⟨j,hj⟩ := initial_mem (lt.le.trans (initial_le z i))
      exact ⟨some j,by intro v hv; cases hv; rwa [hj],by simp [hj,k,h,pred]⟩
    · exact ⟨none,by simp,by simp [h,pred]⟩
  choose p h e using H
  exact ⟨p,h,e⟩

omit hp [CharP Ω l] in
theorem restrict (ι : Ω →+* E) (p : Seg z → Option (Seg z))
    (h : ∀ i, Option.map (initial z) (p i) = pred (initial z i))
    (x : J × Fin n → E) (i : Seg z) :
    eval₂Hom ι (x ∘ initial z) (wire A B D (initial z) p l i) =
      mixed ι l A B D n x (initial z i) := by
  have E : (p i).elim 0 (x ∘ initial z) = (pred (initial z i)).elim 0 x := by
    rw [← h]
    cases p i <;> rfl
  rw [wireEval,E]
  unfold mixed lines pred
  split <;> simp

variable [Fintype J] [IsAlgClosed Ω] (ι : Ω →+* E) (σ : Ω ≃+* Ω)
    (τ : E ≃+* E) (comm : ∀ a, τ (ι a) = ι (σ a))

set_option maxHeartbeats 600000 in
include earlier comm in
theorem reduce (x : J × Fin n → E) (u : J × Fin n → Ω)
    (sol : ∀ i, ι (u i) + mixed ι l A B D n (τ ∘ x) i = x i)
    (ha : ∀ i, A i ≠ 0) (hb : ∀ i, B i ≠ 0)
    (den : II166.KDense (fun y => lines l A B D n (σ ∘ y)))
    (dep : ∃ P, P ≠ 0 ∧ eval₂Hom ι x P = 0) : Relation l ι σ x (lines l A B D n) := by
  classical
  obtain ⟨z,hz,bad⟩ := first ι x dep
  obtain ⟨p,hp',he⟩ := parents earlier z
  let e := initial z
  let L := wire A B D e p l
  let : LinearOrder (Seg z) := LinearOrder.lift' e (initial_inj z)
  have link (y) : lines l A B D n y ∘ e = (fun i => eval (y ∘ e) (L i)) :=
    funext fun i => (restrict A B D z (RingHom.id Ω) p he y i).symm
  have law := last (l:=l) A B D e p (fun i h =>
    (not_lt_of_ge (initial_le z i)) (hp' i none h))
  have add := wireAdd (l:=l) A B D e p
  have de : II166.KDense (action σ L add) :=
    densityDown _ _ e (initial_inj z) (fun y => link (σ ∘ y)) den
  apply pad ι σ x _ (fun y i => eval y (L i)) e (initial_inj z) link
  refine depend ι σ τ comm L (u ∘ e) _ _ _ ?_ hz add law (ha _) (hb _) ?_
    (cap A B D e p) ?_ ?_ bad
  · funext i
    exact (congrArg (fun y => ι (u (e i)) + y) (restrict A B D z ι p he (τ ∘ x) i)).trans
      (sol (e i))
  · intro P van
    apply rename_injective some (Option.some_injective _)
    rw [map_zero]
    apply de
    rintro k ⟨m,_,h⟩
    rw [eval_rename]
    exact van m k h
  · intro i j h
    exact below A B D e p i j h (fun eq => (not_lt_of_ge
      (show e i ≤ e j from le_of_lt h)) (hp' i j eq))
  · exact fun i => pivot A B D e p i (ha _) (fun eq => (lt_irrefl _) (hp' i i eq))
section
variable {K : Type} [Fintype K] {N : ℕ}

theorem order : ∃ o : LinearOrder (K × Fin N),
    ∀ i : K, ∀ k j : Fin N, k.val < j.val → @LT.lt _ o.toLT (i,k) (i,j) := by
  let f (z : K × Fin N) := toLex (z.2,(Fintype.equivFin K) z.1)
  have inj : Function.Injective f := by
    intro x y eq
    have H := congrArg ofLex eq
    exact Prod.ext ((Fintype.equivFin K).injective (congrArg Prod.snd H)) (congrArg Prod.fst H)
  exact ⟨LinearOrder.lift' f inj,fun _ _ _ h => Prod.Lex.left _ _ h⟩
end
end II168
