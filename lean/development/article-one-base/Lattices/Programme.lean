import Lattices.SeriesCodes
import Lattices.Fractions
set_option synthInstance.maxSize 4096
/-! An explicit total interpreter. All finite formulae over the evaluated
solution field have codes. No equality tests on complex numbers occur. -/
namespace Cert
open ArticleI ShortB MvPolynomial
def count (B : Finset ℕ) (n j : ℕ) :=
  (j.divisors.filter (fun d => n ∣ d ∧ d/n ≠ 0 ∧ (d/n).primeFactors ⊆ B)).card

lemma count_ok (B : Finset ℕ) (n j : ℕ) :
    (count B n j : ℂ) = column ℂ (B : Set ℕ) n j := by
  classical
  rw [count,← Finset.sum_boole,column]
  apply Finset.sum_congr rfl
  intro d _
  rw [Lattice.unweight]
  have eq : d/n ≠ 0 ∧ (d/n).primeFactors ⊆ B ↔ supported (B : Set ℕ) (d/n) := by
    refine ⟨fun h => ⟨h.1,fun p hp e => h.2 (Nat.mem_primeFactors.mpr ⟨hp,e,h.1⟩)⟩,?_⟩
    intro h
    exact ⟨h.1,fun p hp => h.2 p (Nat.mem_primeFactors.mp hp).1
      (Nat.mem_primeFactors.mp hp).2.1⟩
  simp only [eq]

def prefixName (u : Atom) (D n : ℕ) (s : Finset ℕ) :=
  cut D fun j => mul (power (atom u) j) (const (rat (count s n j : ℚ)))

theorem prefixes {α : K} (ha : InDisc α) :
    ∃ u D, ∀ n s, Rep (prefixName u D n s) (value (s : Set ℕ) n (embed α)) := by
  obtain ⟨u,hu⟩ := atoms α
  obtain ⟨r,lt,hr⟩ := exists_between ha.2
  have pos := (norm_nonneg _).trans_lt lt
  obtain ⟨D,s⟩ := slope (div_nonneg (norm_nonneg _) pos.le)
    ((div_lt_one pos).mpr lt) (mass r)
  refine ⟨u,D,fun n B => cut_ok (f := ShortB.term (B : Set ℕ) n (embed α)) ?_ ?_⟩
  · intro j
    apply (hu.power_ok j).mul_ok
    rw [← count_ok]
    simpa only [rat_val,Rat.cast_natCast] using literal (rat (count B n j : ℚ))
  · exact fun t => (uniform_tail _ _ _ lt hr).trans (s t)

def traceSet {k : ℕ} (a : Fin k → ℕ) (b : Fin k → Bool) (B : Finset ℕ) :=
  B ∪ ((Finset.univ.filter (fun i => b i = true)).image a)
lemma trace_ok {k : ℕ} (a : Fin k → ℕ) (b : Fin k → Bool) (B : Finset ℕ) :
    (traceSet a b B : Set ℕ) = background a B b := by
  ext p
  simp [traceSet,background]

abbrev Rows (k : ℕ) := Fin k → Fin k → Bool
def rowAt {k : ℕ} (b : Rows k) (i : ℕ) := if h : i < k then b ⟨i,h⟩ else fun _ => false
abbrev Input := Atom × ℕ × ℕ × Finset ℕ × ℕ
abbrev Leaves := Atom ⊕ FinVal ⊕ Input
abbrev Cmd := Leaves ⊕ (ℕ × ℕ) ⊕ (ℕ × ℕ) ⊕ (G × ℕ × ℕ)
def leaf {k : ℕ} (a : Fin k → ℕ) (b : Rows k) : Leaves → Name
| .inl x => atom x
| .inr (.inl r) => finite r
| .inr (.inr (u,D,n,B,i)) => prefixName u D n (traceSet a (rowAt b i) B)

def run {k : ℕ} (a : Fin k → ℕ) (b : Rows k) : ℕ → ℕ → Name
| 0, _ => zero
| t+1, j =>
   match Encodable.decode (α := Cmd) j with
   | none => zero
   | some (.inl l) => leaf a b l
   | some (.inr (.inl (v,w))) => add (run a b t v) (run a b t w)
   | some (.inr (.inr (.inl (v,w)))) => mul (run a b t v) (run a b t w)
   | some (.inr (.inr (.inr (g,d,v)))) => inverse g d (run a b t v)

abbrev FunctionOnData := ∀ {k : ℕ}, (Fin k → ℕ) → Rows k → ℂ
def HasCode (x : FunctionOnData) :=
  ∃ (j m : ℕ), ∀ t ≥ m, ∀ {k : ℕ} (a : Fin k → ℕ) (b : Rows k),
    Rep (run a b t j) (x a b)

theorem code_leaf {x : FunctionOnData} (l : Leaves)
    (h : ∀ {k : ℕ} (a : Fin k → ℕ) (b : Rows k), Rep (leaf a b l) (x a b)) : HasCode x := by
  refine ⟨Encodable.encode (α := Cmd) (.inl l),1,?_⟩
  rintro (_|t) ht k a b
  · omega
  rw [run,Encodable.encodek]
  exact h a b

variable {x y : FunctionOnData}
theorem sum_code (hx : HasCode x) (hy : HasCode y) :
    HasCode (fun a b => x a b + y a b) := by
  obtain ⟨i,u,hi⟩ := hx
  obtain ⟨j,v,hj⟩ := hy
  refine ⟨Encodable.encode (α := Cmd) (.inr (.inl (i,j))),max u v+1,?_⟩
  rintro (_|t) ht k a b
  · omega
  rw [run,Encodable.encodek]
  exact (hi t (by omega) a b).add_ok (hj t (by omega) a b)

theorem product_code (hx : HasCode x) (hy : HasCode y) :
    HasCode (fun a b => x a b * y a b) := by
  obtain ⟨i,u,hi⟩ := hx
  obtain ⟨j,v,hj⟩ := hy
  refine ⟨Encodable.encode (α := Cmd) (.inr (.inr (.inl (i,j)))),max u v+1,?_⟩
  rintro (_|t) ht k a b
  · omega
  rw [run,Encodable.encodek]
  exact (hi t (by omega) a b).mul_ok (hj t (by omega) a b)

lemma constants (x : K) : HasCode (fun _ _ => embed x) := by
  obtain ⟨u,h⟩ := atoms x
  exact code_leaf (.inl u) (fun _ _ => h)

lemma inverse_code {z : ℂ} (h : HasCode (fun _ _ => z)) :
    HasCode (fun _ _ => z⁻¹) := by
  by_cases nz : z = 0
  · rw [nz,inv_zero]
    simpa using constants 0
  obtain ⟨c,D,hc⟩ := inverse_ok nz
  obtain ⟨j,v,hj⟩ := h
  refine ⟨Encodable.encode (α := Cmd) (.inr (.inr (.inr (c,D,j)))),v+1,?_⟩
  rintro (_|t) ht k a b
  · omega
  rw [run,Encodable.encodek]
  exact hc _ (hj t (by omega) a b)

theorem coefficient {α : K} (ha : InDisc α) {z : ℂ} (hz : z ∈ Lattice.F α) :
    HasCode (fun _ _ => z) := by
  induction hz using IntermediateField.adjoin_induction K with
  | mem z h =>
    obtain ⟨f,rfl⟩ := h
    obtain ⟨d,hd⟩ := all_finite ha f
    exact code_leaf (.inr (.inl d)) (fun _ _ => hd)
  | algebraMap x => exact constants x
  | add _ _ _ _ hx hy => exact sum_code hx hy
  | mul _ _ _ _ hx hy => exact product_code hx hy
  | inv _ _ hx => exact inverse_code hx

theorem poly_code {α : K} (ha : InDisc α) {w : ℕ} (B : Fin w → Finset ℕ)
    (n : Fin w → ℕ) (P : MvPolynomial (Fin w) (Lattice.F α)) :
    HasCode (fun a b => aeval (vals
      (fun i => background a (B i) (rowAt b i.val)) n (embed α)) P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C]
    exact coefficient ha c.property
  | add _ _ hx hy =>
    simp only [map_add]
    exact sum_code hx hy
  | mul_X _ i hx =>
    simp only [map_mul,aeval_X]
    apply product_code hx
    obtain ⟨u,D,hD⟩ := prefixes ha
    apply code_leaf (.inr (.inr (u,D,n i,B i,i.val)))
    intro k a b
    change Rep (prefixName u D (n i) (traceSet a (rowAt b i.val) (B i)))
      (value (background a (B i) (rowAt b i.val)) (n i) (embed α))
    rw [← trace_ok]
    exact hD _ _
end Cert
