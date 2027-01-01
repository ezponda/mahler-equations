import Core.Compare176
import Core.Exact176
import Core.Converse176
noncomputable section
namespace II176
open scoped Classical
open II106 II155 II174 II175
variable {k : Type} [Field k] {l q : ℕ} [hp : Fact l.Prime] [CharP k l] [IsAlgClosed k]
    {I : Type} {G : I → Type} (t : Data l q I G) (w : Setup k q)

theorem iff23 (an : ∀ i, red k (t.A i) ≠ 0) (cop : Nat.Coprime q l) :
    R1 k t ↔ K1 t w := exactTest t w an cop (converse w cop)

def divisor (k : Type) [Field k] (i : I) := ord (rf (red k (t.A i)))

omit hp [CharP k l] [IsAlgClosed k] in
theorem divisor_apply (i : I) (m : ℕ) (x : kˣ) :
    divisor t k i (x^m) = divA t i m x := by
  rw [divisor,ordRF,Units.val_pow_eq_pow_val]
  rfl

omit hp [CharP k l] [IsAlgClosed k] in
theorem oneComparison (d e : kˣ →₀ ℚ) (x : kˣ) (ne : e x ≠ 0) :
    (∀ r : ℚ, 0 < r → ¬ ∀ y, d y = r * e y) ↔
    (0 < d x / e x → ∃ y ∈ d.support ∪ e.support, d y ≠ d x / e x * e y) := by
  constructor
  · intro h p
    by_contra! no
    apply h _ p
    intro y
    by_cases mem : y ∈ d.support ∪ e.support
    · exact no y mem
    simp only [Finset.mem_union,not_or,Finsupp.notMem_support_iff] at mem
    simp [mem.1,mem.2]
  · intro h r p he
    have a : d x / e x = r := (div_eq_iff ne).mpr (he x)
    rw [a] at h
    obtain ⟨y,_,n⟩ := h p
    exact n (he y)
end II176
