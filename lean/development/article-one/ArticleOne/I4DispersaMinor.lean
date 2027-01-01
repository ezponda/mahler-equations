import ArticleOne.I4DispersaReduced
import ArticleOne.I4DispersaSeries
noncomputable section
namespace I4Dispersa
open Finset
open ArticleI MvPowerSeries Matrix
open scoped Classical
variable {S : Alphabet} {k ι R : Type} [Field k] [CommRing R] [Fintype ι] {b : ℕ}

def minor (C : ι → MvPowerSeries S R) (a : ι → (S →₀ ℕ)) :=
  Matrix.of fun j i => coeff (a j) (C i)

theorem testMinor [DecidableEq ι] (red : R →+* k) (C : ι → MvPowerSeries S R)
    (a : ι → (S →₀ ℕ)) (lo : ∀ i, b < size (a i))
    (nz : red (minor C a).det ≠ 0) :
    ∀ lin : (ι → k) →ₗ[k] k, lin ≠ 0 → ∃ t : S →₀ ℕ, b < size t ∧
      lin (fun i => red (coeff t (C i))) ≠ 0 := by
  intro lin ne
  by_contra! h
  rw [red.map_det,RingHom.mapMatrix_apply] at nz
  have formula (v : ι → k) : lin v = ∑ i, v i * lin (Pi.single i 1) := by
    have e : v = ∑ i, v i • Pi.single i (1:k) := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [e,map_sum]
    simp
  have z : (fun i => lin (Pi.single i 1)) = 0 := by
    apply mulVec_injective_of_det_ne_zero nz
    rw [mulVec_zero]
    ext i
    have eq := h (a i) (lo i)
    rw [formula] at eq
    exact eq
  apply ne
  apply LinearMap.ext
  intro v
  rw [formula]
  exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (congrFun z i)

def genuine (C : ι → MvPowerSeries S R) (U : ℝ) (emb : R →+* ℂ) (i : ι) :=
  PowerSeries.mk fun n => emb (cut C U n i)

theorem smooth {C : ι → MvPowerSeries S k} {N : ℕ} {U L : ℝ} (cap : Cutoff L N)
    (hs : PrimeSet S) (x : Fin N) (hx : cut C U x.val ≠ 0) :
    ∃ a : S →₀ ℕ, x.val = index S a ∧ weight (primes S) a ≤ L := by
  unfold cut at hx
  split at hx
  · rename_i h
    obtain ⟨a,e,_⟩ := h
    refine ⟨a,e.symm,?_⟩
    rw [← logIndex hs]
    exact (cap _ (indexPos hs a)).mp (e.symm ▸ x.isLt)
  · exact (hx rfl).elim
variable {N p n J H c E M d g : ℕ} {U L : ℝ} [CharP k p] [ExpChar k p]
    {I : Type} [Fintype I]

theorem sectionContact (s : Scale S N p n b J U L) (w : Widths s H c E)
    (red : R →+* k) (onto : Function.Surjective red) (emb : R →+* ℂ) (faith : Function.Injective emb)
    (C : ι → MvPowerSeries S R)
    (r : Reduced (fun i => MvPowerSeries.map red (C i)) b)
    (gap : ∀ a z : S →₀ ℕ, weight (primes S) a ≤ L → weight (primes S) z ≤ L →
      index S z < index S a → index S a ≤ g*(index S a-index S z))
    (hg : 1 ≤ g) (hc : g*(d+1) ≤ c) (top : H+d*E ≤ M) (cutoff : M < N)
    (margin : 2*(d+2)*d < J) (hp : p.Prime) (lt : d < p) (sz : (d : Cardinal) ≤ Cardinal.mk k)
    (t : I → ℕ) (e : I → ι →₀ ℕ) (inj : Function.Injective fun j => (t j,e j))
    (bounds : ∀ j, t j ≤ H ∧ (e j).degree ≤ d)
    (z : I → ℂ) (hz : z ≠ 0) :
    ∃ i ≤ M, PowerSeries.coeff i (auxiliary (genuine C U emb) t e z) ≠ 0 := by
  let V (x : Fin N) := cut C U x.val
  let A := fun i => MvPowerSeries.map red (C i)
  have f : (fun (x : Fin N) i => red (V x i)) = fun x => cut A U x.val :=
    funext fun x => cut_map C U x.val red
  refine seriesContact V t e inj bounds red onto emb faith hg hc ?_ top ?_ margin ?_
    p hp lt sz _ cutoff (fun x i => by simp [genuine,V]) z hz
  · intro l hl
    obtain ⟨i,hi⟩ := detects s r l hl
    exact ⟨i,by rw [cut_map]; exact hi⟩
  · intro x y hx hy le
    unfold V at hx hy
    rw [cut_map] at hx hy
    obtain ⟨a,ea,ha⟩ := smooth s.cap s.hs x hx
    obtain ⟨z,ez,hz⟩ := smooth s.cap s.hs y hy
    rw [ea,ez] at le ⊢
    exact gap a z ha hz (by omega)
  · rw [f]
    exact actualBands s r w
end I4Dispersa
