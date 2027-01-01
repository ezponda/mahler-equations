import Core.Return182
namespace II183
open MvPolynomial
variable {K R Ω S ι : Type} [Field K] [CommRing R] [Algebra K R] [Field Ω] [Algebra K Ω]
    [CommRing S] [Algebra K S] {m : ℕ}

private theorem degHom {T U α β : Type} [CommRing T] [CommRing U]
    (F : MvPolynomial α T →+* MvPolynomial β U)
    (hc : ∀ t, (F (C t)).totalDegree = 0) (hx : ∀ i, (F (X i)).totalDegree ≤ 1)
    (P : MvPolynomial α T) : (F P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [monomial_eq,map_mul]
  apply (totalDegree_mul _ _).trans
  rw [hc,zero_add,Finsupp.prod,map_prod]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hs)
  apply Finset.sum_le_sum
  intro i _
  rw [map_pow]
  exact (totalDegree_pow _ _).trans (mul_le_of_le_one_right (Nat.zero_le _) (hx i))

private theorem degMap {T U α : Type} [CommRing T] [CommRing U] [Nontrivial U]
    (f : T →+* U) (P : MvPolynomial α T) : (map f P).totalDegree ≤ P.totalDegree :=
  degHom _ (by simp) (by simp) P

private theorem leftDeg (P : MvPolynomial (Fin m) K) :
    P.totalDegree ≤ (rename (Sum.inl : Fin m → Fin m ⊕ ι) P).totalDegree := by
  let F : MvPolynomial (Fin m ⊕ ι) K →+* MvPolynomial (Fin m) K :=
    eval₂Hom C (Sum.elim X (fun _ => 0))
  have eq : F.comp (rename Sum.inl).toRingHom = RingHom.id _ :=
    ringHom_ext (by simp [F]) (by simp [F])
  have e : F (rename Sum.inl P) = P := DFunLike.congr_fun eq P
  have h := degHom F (by simp [F]) (by rintro (i|i) <;> simp [F]) (rename Sum.inl P)
  rwa [e] at h

private theorem substEval {T : Type} [CommRing T] (f : R →+* T)
    (z : ι → T) (A : Fin m → MvPolynomial ι R) (P : MvPolynomial (Fin m) K) :
    eval₂ f z (eval₂Hom (C.comp (algebraMap K R)) A P) =
      eval₂ (f.comp (algebraMap K R)) (fun i => eval₂ f z (A i)) P := by
  have eq : (eval₂Hom f z).comp (eval₂Hom (C.comp (algebraMap K R)) A) =
      eval₂Hom (f.comp (algebraMap K R)) (fun i => eval₂ f z (A i)) := by
    apply ringHom_ext
    · simp
    · intro i
      rw [RingHom.comp_apply,eval₂Hom_X',eval₂Hom_X']
      rfl
  exact DFunLike.congr_fun eq P

theorem lift (sp : R →ₐ[K] K) (germ : R →ₐ[K] S)
    (u : Fin m → Ω) (U : Fin m → S) (y : ι → Ω) (Y : ι → S)
    (A : Fin m → MvPolynomial ι R) (deg : ∀ i, (A i).totalDegree ≤ 1)
    (hs : ∀ i, eval₂ ((algebraMap K Ω).comp sp.toRingHom) y (A i) = u i)
    (hg : ∀ i, eval₂ germ.toRingHom Y (A i) = U i)
    (ind : AlgebraicIndependent K y) (P : MvPolynomial (Fin m) K) (hp : aeval u P = 0) :
    ∃ Q : MvPolynomial (Fin m ⊕ ι) R, Q.totalDegree = P.totalDegree ∧
      map sp.toRingHom Q = rename Sum.inl P ∧ eval₂ germ.toRingHom (Sum.elim U Y) Q = 0 := by
  let : Nontrivial R := ⟨0,1,fun e => zero_ne_one (α := K) (by simpa using congrArg sp e)⟩
  let B := eval₂Hom (C.comp (algebraMap K R)) A
  let Q : MvPolynomial (Fin m ⊕ ι) R :=
    rename Sum.inl (map (algebraMap K R) P) - rename Sum.inr (B P)
  have ss : sp.toRingHom.comp (algebraMap K R) = RingHom.id K :=
    RingHom.ext (fun a => sp.commutes a)
  have zero : map sp.toRingHom (B P) = 0 := by
    apply ind
    rw [map_zero,aeval_eq_eval₂Hom,eval₂Hom_map_hom]
    change eval₂ _ _ (eval₂Hom _ A P) = _
    rw [substEval,RingHom.comp_assoc,ss,RingHom.comp_id,funext hs]
    exact hp
  have spec : map sp.toRingHom Q = rename Sum.inl P := by
    unfold Q
    rw [map_sub,map_rename,map_rename,zero,map_zero,sub_zero,map_map,ss,map_id]

  refine ⟨Q,le_antisymm ?_ ?_,spec,?_⟩
  · apply (totalDegree_sub _ _).trans
    apply max_le
    · exact (totalDegree_rename_le _ _).trans (degMap _ _)
    · apply (totalDegree_rename_le _ _).trans
      exact degHom B (by simp [B]) (by simpa [B] using deg) P
  · have h := degMap sp.toRingHom Q
    rw [spec] at h
    exact (leftDeg P).trans h
  · unfold Q B
    rw [eval₂_sub,eval₂_rename,eval₂_rename,eval₂_map,substEval]
    change eval₂ _ U P - eval₂ _ (fun i => eval₂ germ.toRingHom Y (A i)) P = 0
    rw [funext hg,sub_self]
end II183
