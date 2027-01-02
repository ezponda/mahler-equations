import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4ContactoPowerRoom
open ArticleI ArticleI.Manuscript Real Filter Topology Finset
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {S : Alphabet} {ι I : Type} [Fintype ι] {b : ι → S → ℝ}

theorem shrink (le : ∀ i, mass (b i) ≤ 1) (strict : ∑ i, (1-mass (b i)) < 1) :
    ∃ r ε : ℝ, 0 < r ∧ r < 1 ∧ 0 < ε ∧ (∀ i, 0 < mass (b i)) ∧
      (∀ i, r^3*mass (b i) ≤ 1) ∧ 3*ε+∑ i, (1-r^3*mass (b i)) < 1 := by
  let g (x : ℝ) := ∑ i, (1-x^3*mass (b i))
  have cont : Continuous g := by unfold g; fun_prop
  have one : g 1 < 1 := by simpa [g] using strict
  have ev : ∀ᶠ x in 𝓝[<] (1:ℝ), g x < 1 :=
    (cont.continuousWithinAt).eventually (gt_mem_nhds one)
  obtain ⟨r,h,pr,lt⟩ := (ev.and ((eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ)<1))).and self_mem_nhdsWithin)).exists
  change r < 1 at lt
  have pos (i) : 0 < mass (b i) := by
    have e := single_le_sum (f:=fun i => 1-mass (b i)) (fun j _ => sub_nonneg.mpr (le j)) (mem_univ i)
    linarith
  refine ⟨r,(1-g r)/4,pr,lt,by linarith,pos,?_,?_⟩
  · intro i
    exact (mul_le_of_le_one_left (pos i).le (pow_le_one₀ pr.le lt.le)).trans (le i)
  change 3*((1-g r)/4)+g r < 1
  linarith

theorem strictSupply (a : Family S I) (arith : ExternalInput.MinimalTuples)
    (pb : ∀ i p, 0 ≤ b i p) (le : ∀ i, mass (b i) ≤ 1)
    (strict : ∑ i, (1-mass (b i)) < 1) (cov : LimitCover (operatorSupport a) b)
    (d J : ℕ) : PackingSupply (rows a) ι d J := by
  obtain ⟨r,ε,pr,lt,ep,pos,up,room⟩ := shrink le strict
  obtain ⟨L,h⟩ := exclude a.primes arith up ep room
  have all := eventually_all.mpr (fun i => powerRoom a.primes (b i) (pos i) pr lt ep L d J)
  filter_upwards [all,divisors a.primes cov pb pr lt] with M bounds dv
  let D := fun i => index S (powers (b i) r M)
  have pd (i) : 0 < D i := indexPos a.primes _
  refine ⟨D,pd,?_,h D d J (level M) (M^2) pd (fun i => smoothIndexPrimeFactors S a.primes _) ?_⟩
  · intro t st low _
    have ok := (exactSupport a t).mp st
    obtain ⟨i,l,m,rfl,_⟩ := st
    exact dv m ok low
  intro j Y lo hi
  have py : 0 < Y := lt_of_lt_of_le (by exact_mod_cast pd j) lo
  exact ⟨((bounds j).1 Y lo).1,((bounds j).1 Y lo).2,fun i => (bounds i).2 Y py hi⟩
