import CandidateI.Thin.CompLevels

/-!
# Lemma `thincomp`(iii): words of operators

Article I, proof of Lemma `thincomp`(iii) (`papers/I/thin.tex`): "applying (i) `k` times, their
observations lie in `𝒪^k X`".

* `word_mem_iter`: for a word `o_1 ⋯ o_m`, `B_{o_1} ⋯ B_{o_m} u ∈ 𝒪^m U` for `u ∈ U`.
* `word_value`: for `A ∈ V_l` and a word with `l + m ≤ k`,
  `B_{o_1} ⋯ B_{o_m} (emb l (ob A))` is `ob(F_{o_1} ⋯ F_{o_m} A)` placed at level `l + m`.
-/

set_option autoImplicit false

namespace CandidateI.Thin.Comp

open Module CandidateI.Petridis

theorem word_mem_iter {𝕜 W ι : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (B : ι → Module.End 𝕜 W) (U : Submodule 𝕜 W) :
    ∀ (w : List ι) (u : W), u ∈ U → w.foldr (fun i v => B i v) u ∈ (act B)^[w.length] U
  | [], u, hu => hu
  | i :: w, u, hu => by
    rw [List.foldr_cons, List.length_cons, Function.iterate_succ_apply']
    exact Submodule.mem_iSup_of_mem i ⟨_, word_mem_iter B U w u hu, rfl⟩

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {O : Type*}
variable {S : Type*} [CommRing S] [Algebra K S]

theorem word_value (ob : S →ₗ[K] V) (Vl : ℕ → Submodule K S) (k : ℕ) (F : O → S)
    (T : O → V →ₗ[K] V) (hob : ∀ o, ∀ l < k, ∀ A ∈ Vl l, ob (F o * A) = T o (ob A))
    (hmul : ∀ o, ∀ l < k, ∀ A ∈ Vl l, F o * A ∈ Vl (l + 1))
    (hmaps : ∀ o, ∀ l < k, ∀ x ∈ (Vl l).map ob, T o x ∈ (Vl (l + 1)).map ob)
    (l : ℕ) (A : S) (hA : A ∈ Vl l) :
    ∀ (w : List O) (hw : l + w.length ≤ k) (u : Wsub (fun l => (Vl l).map ob) k),
      (u : Fin (k + 1) → V) = Pi.single (⟨l, by omega⟩ : Fin (k + 1)) (ob A) →
      (w.map F).prod * A ∈ Vl (l + w.length) ∧
      ((w.foldr (fun o v => gradedOp (fun l => (Vl l).map ob) k (T o) (hmaps o) v) u :
          Wsub (fun l => (Vl l).map ob) k) : Fin (k + 1) → V) =
        Pi.single (⟨l + w.length, by omega⟩ : Fin (k + 1)) (ob ((w.map F).prod * A))
  | [], hw, u, hu => by
    refine ⟨by simpa using hA, ?_⟩
    simpa using hu
  | o :: w, hw, u, hu => by
    have hw' : l + w.length ≤ k := by
      rw [List.length_cons] at hw
      omega
    obtain ⟨hmem, hval⟩ := word_value ob Vl k F T hob hmul hmaps l A hA w hw' u hu
    have hlt : l + w.length < k := by
      rw [List.length_cons] at hw
      omega
    set m : Fin (k + 1) := ⟨l + w.length, by omega⟩ with hm
    set v := w.foldr (fun o v => gradedOp (fun l => (Vl l).map ob) k (T o) (hmaps o) v) u
      with hv
    have hy : ob ((w.map F).prod * A) ∈ (Vl (m : ℕ)).map ob := ⟨_, hmem, rfl⟩
    have hvemb : v = emb (fun l => (Vl l).map ob) k m ⟨_, hy⟩ := by
      apply Subtype.ext
      rw [emb_apply]
      exact hval
    refine ⟨?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, List.length_cons, mul_assoc]
      exact hmul o _ hlt _ hmem
    · rw [List.foldr_cons, ← hv, hvemb,
        gradedOp_emb (fun l => (Vl l).map ob) k (T o) (hmaps o) m hlt]
      have hmv : (m : ℕ) = l + w.length := rfl
      have e1 : (⟨(m : ℕ) + 1, by omega⟩ : Fin (k + 1)) =
          ⟨l + (o :: w).length, by omega⟩ := by
        apply Fin.ext
        simp only [List.length_cons]
        omega
      rw [e1, List.map_cons, List.prod_cons, mul_assoc, hob o _ hlt _ hmem]

end CandidateI.Thin.Comp
