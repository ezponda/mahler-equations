import Core.Return184
noncomputable section
namespace II185
open II105 II106 II108 PowerSeries Finset
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {q : ℕ}
    {I : Type} {G : I → Type} (N : I → Set (K × K))
    (F : ∀ b : Block N, G b.1 → Germ K)

theorem finiteJoint (ct : Cor312 q N F) {m : ℕ} (hm : 0 < m)
    (e : Fin m ↪ Index q G N) :
    AlgebraicIndependent K (fun a : Option (Fin m) => a.elim X (series F ∘ e)) := by
  let T := univ.image (tag ∘ e)
  let J := univ.sup (fun i => (jet (e i)).order)
  let L := univ.sup (lab ∘ e)
  let f : Fin m ↪ Window N G q T J :=
    ⟨fun i => ⟨e i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,
      le_sup (f:=fun i => (jet (e i)).order) (mem_univ i)⟩,
      fun i j h => e.injective (congrArg Subtype.val h)⟩
  obtain ⟨B,h⟩ := ct T J
  rw [algebraicIndependent_iff]
  intro P hp
  by_contra pn
  obtain ⟨n,ne,_⟩ := h m (max 2 P.totalDegree) L f hm (le_max_left _ _)
    (fun i => le_sup (f:=lab ∘ e) (mem_univ i)) P pn (le_max_right _ _)
  apply ne
  change coeff n (MvPolynomial.aeval (fun a : Option (Fin m) => a.elim X (series F ∘ e)) P) = 0
  rw [hp,map_zero]

theorem joint (ct : Cor312 q N F) (z : Index q G N) :
    AlgebraicIndependent K (fun a : Option (Index q G N) => a.elim X (series F)) := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  let S := insert z (eraseNone ht.toFinset)
  have mem (i : Index q G N) (hi : some i ∈ t) : i ∈ S :=
    mem_insert_of_mem (mem_eraseNone.mpr (ht.mem_toFinset.mpr hi))
  let en : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let e : Fin S.card ↪ Index q G N := en.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have ai := finiteJoint N F ct (card_pos.mpr ⟨z,mem_insert_self ..⟩) e
  let j : t → Option (Fin S.card) := fun a => match a with
    | ⟨none,_⟩ => none
    | ⟨some i,h⟩ => some (en.symm ⟨i,mem i h⟩)
  have inv (a : t) : Option.map e (j a) = a.val := by
    rcases a with ⟨_|i,h⟩
    · rfl
    · change some (en (en.symm ⟨i,mem i h⟩)).val = some i
      rw [en.apply_symm_apply]
  have inj : Function.Injective j := fun a b h =>
    Subtype.ext ((inv a).symm.trans ((congrArg (Option.map e) h).trans (inv b)))
  convert ai.comp j inj using 1
  funext a
  change a.val.elim X (series F) = (j a).elim X (series F ∘ e)
  rw [← inv a]
  cases j a <;> rfl
end II185
