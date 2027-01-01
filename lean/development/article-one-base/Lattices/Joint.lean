import Lattices.Fields
noncomputable section
namespace Lattice.Joint
open ShortB ArticleI Filter Topology MvPolynomial
open scoped Classical
abbrev Point := {α : K // InDisc α}
abbrev Task := Σ w : ℕ, Σ r : Point, (Fin w → Finset ℕ) × (Fin w → ℕ) × MvPolynomial (Fin w) (F r.val) × ℕ × ℕ

lemma nz (r : Point) : embed r.val ≠ 0 := (map_ne_zero_iff embed embed.injective).mpr r.property.1

theorem tasks : ∃ f : ℕ → Task, Function.Surjective f := by
  let : Countable K := K_count
  let : ∀ (w : ℕ) (r : Point), Countable (MvPolynomial (Fin w) (F r.val)) := fun w r => by
    let : Countable (F r.val) := F_count r.val
    exact mv_count _ _
  let : Nonempty Task := ⟨⟨1,⟨_,reciprocal (b := 2) le_rfl⟩,fun _ => ∅,fun _ => 1,0,0,0⟩⟩
  exact exists_surjective_nat _

variable (s : ℕ → Task)
abbrev Mask (k : ℕ) := Σ j : Fin (k+1), Fin (s j.val).1 → Fin k → Bool

def recVal {k : ℕ} (a : Fin k → ℕ) (i : Mask s k) : ℂ :=
  let u := (s i.1.val).2
  aeval (vals (fun l => background a (u.2.1 l) (i.2 l)) u.2.2.1 (embed u.1.val)) u.2.2.2.1

def factor {k : ℕ} (i : Mask s k) : ℝ :=
  let u := (s i.1.val).2
  ‖embed u.1.val‖ ^ (u.2.2.2.2.1 + 1)

def sizeM {k : ℕ} (i : Mask s k) : ℝ := ((s i.1.val).2.2.2.2.2.2 + 1 : ℕ)

def good (k : ℕ) (a : Fin k → ℕ) (p : ℕ) : Prop :=
  k * Finset.univ.sup a < p ∧ p.Prime ∧ ∀ i : Mask s k,
   ‖recVal s a i‖ < (sizeM s i)⁻¹ * factor s i ^ p ∨
      sizeM s i * factor s i ^ p < ‖recVal s a i‖

lemma pick (k : ℕ) (a : Fin k → ℕ) : ∃ p, good s k a p := by
  obtain ⟨p,h,pr,hg⟩ := stage Finset.univ (recVal s a) (factor s)
    (fun i _ => pow_pos (norm_pos_iff.mpr (nz (s i.1.val).2.1)) _)
    (fun i _ => pow_lt_one₀ (norm_nonneg _) (s i.1.val).2.1.property.2 (Nat.succ_ne_zero _))
    (fun i => (sizeM s i)⁻¹) (sizeM s) (by intros; unfold sizeM; positivity)
    (k * Finset.univ.sup a)
  exact ⟨p,h,pr,fun i => hg i (Finset.mem_univ _)⟩

lemma sequence_exists : ∃ p : ℕ → ℕ, ∀ k, good s k (fun i => p i.val) (p k) := by
  let f : (k : ℕ) → ((j : ℕ) → j < k → ℕ) → ℕ :=
    fun k a => (pick s k (fun i => a i.val i.isLt)).choose
  refine ⟨Nat.strongRec (motive := fun _ => ℕ) f,fun k => ?_⟩
  conv_rhs => rw [Nat.strongRec_eq f k]
  exact (pick s k _).choose_spec


def hits {k : ℕ} (a : Fin k → ℕ) (p : ℕ) (t : Task) : Prop :=
  ∀ b : Fin t.1 → Fin k → Bool,
    let u := t.2
    let x := aeval (vals (fun l => background a (u.2.1 l) (b l)) u.2.2.1 (embed u.1.val)) u.2.2.2.1
    let m : ℝ := ((u.2.2.2.2.2 + 1) : ℕ)
    let r := ‖embed u.1.val‖ ^ (u.2.2.2.2.1 + 1)
    ‖x‖ < m⁻¹ * r ^ p ∨ m * r ^ p < ‖x‖

lemma all_tests (sur : Function.Surjective s) {p : ℕ → ℕ} (mono : StrictMono p)
    (hg : ∀ k, good s k (fun i => p i.val) (p k))
    (r : Point) (w : ℕ) (I : Fin w → Set ℕ) (n : Fin w → ℕ) (ok : ∀ i, allowed p (I i)) :
    Tested (F r.val) (fun k => vals (fun i => prior p (I i) k) n (embed r.val))
      (fun k => (embed r.val)^(p k)) := by
  intro P d m hd hm
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨j,hj⟩ := sur ⟨w,r,fun i => (ok i).2.toFinset,n,P,d,m⟩
  filter_upwards [eventually_ge_atTop j] with k hk
  have h : hits (fun l : Fin k => p l.val) (p k) (s j) :=
    fun b => (hg k).2.2 ⟨⟨j,by omega⟩,b⟩
  rw [hj] at h
  dsimp only [hits] at h
  have g := h (fun i (l : Fin k) => decide (p l.val ∈ I i))
  have eq := funext (fun i => read_bits mono (I i) (ok i) k)
  rw [eq] at g
  rw [norm_pow,← pow_mul,Nat.mul_comm, pow_mul]
  exact g


theorem classicalFree : ∃ p : ℕ → ℕ, StrictMono p ∧ (∀ k, (p k).Prime) ∧
    ∀ α : K, InDisc α → Free (F α) p (embed α) := by
  obtain ⟨f,sur⟩ := tasks
  obtain ⟨p,hg⟩ := sequence_exists f
  have pr : ∀ k, (p k).Prime := fun k => (hg k).2.1
  have growth : ∀ k, (k+1)*p k < p (k+1) := by
    intro k
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _
      (Finset.le_sup (f := fun i : Fin (k+1) => p i.val)
        (Finset.mem_univ (⟨k,by omega⟩ : Fin (k+1))))) (hg (k+1)).1
  have mono : StrictMono p := strictMono_nat_of_lt_succ fun k =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)) (growth k)

  refine ⟨p,mono,pr,fun α ha => free_of_tests pr mono growth (nz ⟨α,ha⟩) ha.2 ?_⟩
  intro w I n ok _
  exact all_tests f sur mono hg ⟨α,ha⟩ w I n ok
end Lattice.Joint
