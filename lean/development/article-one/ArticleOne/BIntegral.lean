import ArticleOne.BAtoms
noncomputable section
namespace I6B
open ArticleI MvPolynomial
open scoped Classical
variable {S : Alphabet} {M b D : ℕ} {I J : Type} [Fintype I] [Fintype J]

def minus (a v : Weight S M b D) : Weight S M b D :=
  ⟨a.indexPos,a.maskPos,fun r τ => a.A r τ - v.A r τ,
    fun r τ => (totalDegree_sub _ _).trans (max_le (a.bound r τ) (v.bound r τ))⟩

theorem minus_seq (a v : Weight S M b D) :
    (minus a v).seq = a.seq - v.seq := by
  funext n
  by_cases z : n = 0 <;> simp [Weight.seq,minus,z]

theorem quotient_indep (v : J → Weight S M b D) :
    LinearIndependent K (fun j => periods.mkQ (v j).seq) ↔ Independent (fun j => (v j).seq) := by
  rw [Fintype.linearIndependent_iff]
  have E (c : J → K) : (∑ j, c j • periods.mkQ (v j).seq) = 0 ↔
      Periodic (fun n => ∑ j, c j * (v j).seq n) := by
    have H : (∑ j, c j • periods.mkQ (v j).seq) = periods.mkQ (∑ j, c j • (v j).seq) := by
      simp only [map_sum,map_smul]
    rw [H,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    rw [show (∑ j, c j • (v j).seq) = fun n => ∑ j, c j * (v j).seq n from
      by funext n; simp]
    rfl
  simp only [E,Independent]

theorem decompose (v : J → Weight S M b D) (a : Weight S M b D)
    (mem : periods.mkQ a.seq ∈ Submodule.span K (Set.range fun j => periods.mkQ (v j).seq)) :
    ∃ c : J → K, Periodic (a.seq - (combine v a.indexPos a.maskPos c).seq) := by
  obtain ⟨c,h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp mem
  refine ⟨c,?_⟩
  have E : (combine v a.indexPos a.maskPos c).seq = ∑ j, c j • (v j).seq := by
    funext n; simp [combine_seq]
  rw [E]
  change _ ∈ periods
  rw [← Submodule.Quotient.mk_eq_zero]
  change periods.mkQ _ = 0
  simp only [map_sub,map_sum,map_smul,h,sub_self]

theorem integral_basis (a : I → Weight S M b D) (hs : Bases S) {e : S → ℕ}
    (norm : Normal S M e) :
    ∃ (J : Type) (_ : Fintype J) (v : J → Weight S M b D),
      (∀ j, Integral (v j)) ∧ Independent (fun j => (v j).seq) ∧
      ∀ i, ∃ c : J → K, HasPeriod M (fun n => (a i).seq n - ∑ j, c j * (v j).seq n) := by
  let f := fun j => periods.mkQ (atoms a j).seq
  obtain ⟨T,sub,eq,li⟩ := exists_linearIndependent K (Set.range f)
  let _ : Fintype T := ((Set.finite_range f).subset sub).fintype
  choose j hj using fun t : T => (show ∃ j, f j = t.val from sub t.property)
  let v := fun t => atoms a (j t)
  have E : (fun t => periods.mkQ (v t).seq) = (Subtype.val : T → _) := funext hj
  refine ⟨T,inferInstance,v,fun t => atom_int _ _ _ _,(quotient_indep v).mp (by rwa [E]),?_⟩
  intro i
  have mem : periods.mkQ (a i).seq ∈ Submodule.span K (Set.range fun t => periods.mkQ (v t).seq) := by
    rw [E,Subtype.range_coe,eq]
    exact atom_span a i
  obtain ⟨c,p⟩ := decompose v (a i) mem
  let u := combine v (a i).indexPos (a i).maskPos c
  have H := (test13A (minus (a i) u) hs norm).2.2.mp (by rw [minus_seq]; exact p)
  rw [minus_seq] at H
  refine ⟨c,?_⟩
  rwa [show (fun n => (a i).seq n - ∑ j, c j * (v j).seq n) = (a i).seq - u.seq
    from by funext n; simp [u,combine_seq]]
end I6B
