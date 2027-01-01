import Core.Head161
noncomputable section
namespace II161
open II105 II106 II107 II108 II150 II151 II153 Finset PowerSeries
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}


open II154 II159
variable {R : Subring K}

open II157 II119

variable {T : Tags N G} {d : Pair l j T J}
variable {i : I} {k : ℕ}

def top (e : ↥(alphabet t i)) (b : Rect d.P d.Q) : Terms t d i k :=
  (e,b,⟨⟨(0,k),mem_antidiagonal.mpr (zero_add k)⟩,⟨k,mem_range.mpr k.lt_succ_self⟩⟩)

theorem top_eq (z : Terms t d i k) (h : z.2.2.2.val = k) :
    z = top z.1 z.2.1 := by
  obtain ⟨e,b,⟨⟨⟨r,s⟩,hr⟩,⟨v,hv⟩⟩⟩ := z
  change v = k at h
  have E : r+s = k := mem_antidiagonal.mp hr
  have H : v < s+1 := mem_range.mp hv
  obtain rfl : r = 0 := by omega
  obtain rfl : s = k := by omega
  subst v
  rfl

def short (t : Data l q I G) (i : I) : ↥(alphabet t i) := ⟨1,by simp [alphabet]⟩
def far (t : Data l q I G) (i : I) : ↥(alphabet t i) := ⟨l,by simp [alphabet]⟩

theorem sumTop {A : Type} [AddCommMonoid A] (f : Terms t d i k → A)
    (h : ∀ z, f z ≠ 0 → (z.1.val = 1 ∨ z.1.val = l) ∧ z.2.2.2.val = k) :
    ∑ z, f z = (∑ b, f (top (short t i) b)) + ∑ b, f (top (far t i) b) := by
  let w (a : Bool × Rect d.P d.Q) : Terms t d i k :=
    top (if a.1 then short t i else far t i) a.2
  have inj : Function.Injective w := by
    rintro ⟨x,b⟩ ⟨y,c⟩ eq
    have e := congrArg (fun z : Terms t d i k => z.1.val) eq
    have u : b = c := congrArg (fun z : Terms t d i k => z.2.1) eq
    subst c
    cases x <;> cases y
    · rfl
    · exact (hp.out.ne_one e).elim
    · exact (hp.out.ne_one e.symm).elim
    · rfl
  have E : ∑ z, f z = ∑ a, f (w a) := by
    rw [← sum_image inj.injOn]
    symm
    refine sum_subset (subset_univ _) ?_
    intro z _ hz
    by_contra hn
    obtain ⟨h1,h2⟩ := h z hn
    apply hz
    rcases h1 with hs|hf
    · refine mem_image.mpr ⟨(true,z.2.1),mem_univ _,?_⟩
      exact (congrArg (fun e => top (k:=k) (d:=d) e z.2.1)
        (show short t i = z.1 from Subtype.ext hs.symm)).trans (top_eq z h2).symm
    · refine mem_image.mpr ⟨(false,z.2.1),mem_univ _,?_⟩
      exact (congrArg (fun e => top (k:=k) (d:=d) e z.2.1)
        (show far t i = z.1 from Subtype.ext hf.symm)).trans (top_eq z h2).symm
  rw [E,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

theorem factorTop (e : ↥(alphabet t i)) (a b : Rect d.P d.Q) :
    factor t d i k a (top e b) =
    poly j d.P d.Q t i e a b * Polynomial.C ((q*e.val : ℕ) : base l j)^k := by
  have H (P : Polynomial (base l j)) : II159.part 0 P = P := by
    apply Polynomial.coe_injective (base l j)
    rw [← (part_spec _ _).2,diff_zero]
  simp [factor,top,H,II159.diag]

theorem nilShift (C : Type) [Field C] [Algebra (ZMod l) C] (a b : Fin d.Q.natDegree) :
    redCoeffs l j C (mulX d.Q a b) = if b.val+1 = a.val then 1 else 0 := by
  apply II157.reduction _ d.q'
  rw [redCoeffs,← Polynomial.map_map,d.nil,Polynomial.map_pow,Polynomial.map_X]
