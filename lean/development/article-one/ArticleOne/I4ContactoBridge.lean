import ArticleOne.I4ContactoSeeds
open ArticleI Polynomial
namespace I4Contacto
noncomputable section

def Represents (R : RatFunc K) (S : Series) :=
  ∃ P Q : K[X], Q ≠ 0 ∧ R = emb P / emb Q ∧ (P : Series) = (Q : Series)*S

variable {R T : RatFunc K} {S U : Series}
lemma polyRep (P : K[X]) : Represents (emb P) (P : Series) :=
  ⟨P,1,one_ne_zero,by simp,by simp⟩
lemma Represents.add (h : Represents R S) (k : Represents T U) :
    Represents (R+T) (S+U) := by
  obtain ⟨P,Q,q,rfl,e⟩ := h
  obtain ⟨A,B,b,rfl,f⟩ := k
  refine ⟨P*B+Q*A,Q*B,mul_ne_zero q b,?_,?_⟩
  · rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero q) (RatFunc.algebraMap_ne_zero b)]
    simp [emb]
  · simp only [coe_add,coe_mul,e,f]
    ring
lemma Represents.mul (h : Represents R S) (k : Represents T U) :
    Represents (R*T) (S*U) := by
  obtain ⟨P,Q,q,rfl,e⟩ := h
  obtain ⟨A,B,b,rfl,f⟩ := k
  refine ⟨P*A,Q*B,mul_ne_zero q b,?_,?_⟩
  · rw [div_mul_div_comm,map_mul,map_mul]
  · simp only [coe_mul,e,f]
    ring
lemma Represents.sub (h : Represents R S) (k : Represents T U) :
    Represents (R-T) (S-U) := by
  simpa [sub_eq_add_neg] using h.add ((polyRep (-1)).mul k)
lemma Represents.unique (h : Represents R S) (k : Represents T S) : R = T := by
  obtain ⟨P,Q,q,e,f⟩ := h.sub k
  rw [sub_self,mul_zero] at f
  have z : P = 0 := by
    ext n
    simpa [coeff_coe] using congrArg (PowerSeries.coeff n) f
  rw [z,map_zero,zero_div] at e
  exact sub_eq_zero.mp e
lemma sumRep {ι : Type*} [Fintype ι] (r : ι → RatFunc K) (u : ι → Series)
    (h : ∀ i, Represents (r i) (u i)) : Represents (∑ i, r i) (∑ i, u i) := by
  classical
  generalize (Finset.univ : Finset ι) = I
  induction I using Finset.induction_on with
  | empty => simpa using polyRep 0
  | insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih
lemma denseRep (a : Label) {p : ℕ} (g : Rot p) {s : ℕ} (hs : 0 < s) :
    Represents (dense a g.val s) (rotate g (V s (basisSeed (some a)))) :=
  ⟨_,_,compNZ hs (denNZ a (g.val^s)),rfl,(seedForm a).choose_spec.2 g hs⟩

structure Term (p : ℕ) where
  a : Label
  d : ℕ
  pos : 0 < d
  g : Rot p
  c : K

namespace Term
variable {p : ℕ}
def top (x : Term p) := C x.c * shift (x.g.val^x.d) (num x.a)
def bot (x : Term p) := shift (x.g.val^x.d) (den x.a)
def rat (x : Term p) := pull x.d x.top x.bot
def ps (x : Term p) : Series := x.c • rotate x.g (V x.d (basisSeed (some x.a)))
lemma ratEq (x : Term p) : x.rat = emb (C x.c) * dense x.a x.g.val x.d := by
  rw [rat,pull,top,mul_comp,C_comp,map_mul,mul_div_assoc]
  rfl
lemma rep (x : Term p) : Represents x.rat x.ps := by
  rw [ratEq,ps,PowerSeries.smul_eq_C_mul]
  simpa using (polyRep (C x.c)).mul (denseRep x.a x.g x.pos)
lemma bound (x : Term p) : x.rat.intDegree ≤ 0 := by
  rw [ratEq]
  by_cases z : emb (C x.c) = 0
  · simp [z]
  by_cases e : dense x.a x.g.val x.d = 0
  · simp [e]
  rw [RatFunc.intDegree_mul z e,emb,RatFunc.intDegree_polynomial,natDegree_C]
  simpa using denseBound x.a x.g.val x.pos
end Term

variable {ι τ : Type*} [Fintype ι] [Fintype τ] {p : ℕ}

theorem rationalIdentity (A E : ι → K[X]) (P : K[X]) (x : ι → τ → Term p)
    (h : ∑ i, (A i : Series) * ((E i : Series) + ∑ t, (x i t).ps) = (P : Series)) :
    ∑ i, emb (A i)*(emb (E i)+∑ t, (x i t).rat) = emb P := by
  apply Represents.unique _ (polyRep P)
  rw [← h]
  exact sumRep _ _ fun i => (polyRep _).mul ((polyRep _).add (sumRep _ _ fun t => (x i t).rep))
