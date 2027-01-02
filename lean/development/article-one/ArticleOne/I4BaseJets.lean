import MahlerEquations.ArticleI.ExternalInputs
import ArticleOne.I4BaseEuler
import ArticleOne.I4BaseTri
noncomputable section
namespace I4Base
open ArticleI ArticleI.Manuscript Finset
open scoped Classical
variable {S : Alphabet} {I : Type} [Fintype I] {N : ℕ}

def falling (n j : ℕ) : K := ∏ k ∈ range j, ((n : K) - k)
def mix (r j n : ℕ) : K := falling n (min r j) * (n : K)^(j-r)

theorem step (r j n : ℕ) (h : r < j) :
    mix (r+1) j n = mix r j n + (-(r:K)) * mix r (j-1) n := by
  unfold mix falling
  rw [min_eq_left h,min_eq_left h.le,min_eq_left (by omega : r ≤ j-1),prod_range_succ,
    show j-r = j-(r+1)+1 by omega,show j-1-r = j-(r+1) by omega,pow_succ]
  ring

def predJet (i : I × Fin N) : I × Fin N := (i.1,⟨i.2.val-1,by omega⟩)

def sample (r : ℕ) (f : I → Series) (x : K) (i : I × Fin N) (n : ℕ) : ℂ :=
  embed (mix r i.2.val n) * term (f i.1) (embed x) n

set_option maxHeartbeats 850000 in
theorem mixed [ExternalInput.Evertse] (arith : I4Dispersa.PureTarget) (hs : PrimeSet S)
    (T : I → Finset S) (ne : ∀ i, (T i).Nonempty) (inj : Function.Injective T)
    (f : I → Series) (hf : ∀ i, PascalOn (T i) (f i))
    (x : K) (hx : InDisc x) (r : ℕ) :
    ∃ y : I × Fin N → ℂ, (∀ i, HasSum (sample r f x i) (y i)) ∧ AlgebraicIndependent K y := by
  induction r with
  | zero =>
    let g (i : I × Fin N) := euler i.2.val (f i.1)
    have sol (i : I × Fin N) : I4Dispersa.Pure S (g i) := by
      have e := eulerEquation hs (hf i.1) i.2.val
      exact ⟨den S (weights (T i.1) i.2.val),1,by rw [← MvPolynomial.constantCoeff_eq,origin]; exact one_ne_zero,
        e.2.trans (opOne _).symm⟩
    obtain ⟨_,y,v,_⟩ := arith S hs x hx _ g sol
    refine ⟨y,?_,jointEuler (I := I × Fin N) arith hs (fun i => T i.1) (fun i => ne i.1) (fun i => i.2.val)
      (fun i k e => Prod.ext (inj (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e)))
      (fun i => f i.1) (fun i => hf i.1) x hx y v⟩
    intro i
    have e : sample 0 f x i = term (g i) (embed x) := by
      funext n
      simp [sample,mix,falling,term,g,coeffEuler,eulerLet,mul_assoc]
    rw [e]
    exact v i
  | succ r ih =>
    obtain ⟨y,v,ai⟩ := ih
    let z (i : I × Fin N) := y i + if r < i.2.val then embed (-(r:K)) * y (predJet i) else 0
    refine ⟨z,?_,?_⟩
    · intro i
      by_cases h : r < i.2.val
      · have a := (v i).add ((v (predJet i)).mul_left (embed (-(r:K))))
        unfold z
        rw [ite_eq_left h]
        convert a using 1
        funext n
        simp only [sample,step r _ n h,map_add,map_mul,predJet,add_mul,mul_assoc]
      · have e : sample (r+1) f x i = sample r f x i := by
          funext n
          simp [sample,mix,min_eq_right (by omega : i.2.val ≤ r+1),min_eq_right (le_of_not_gt h),
            Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.sub_eq_zero_of_le (by omega : i.2.val ≤ r+1)]
        simpa [e,z,h] using v i
    · apply triangular (fun i => i.2.val) predJet (fun _ => 1)
        (fun i => if r < i.2.val then -(r:K) else 0) (fun _ => one_ne_zero) ai
      intro i
      by_cases h : r < i.2.val
      · simp [z,predJet,h,show i.2.val-1 < i.2.val by omega]
      · simp [z,h]

/-- Termwise ordinary derivative, using x ≠ 0 to write x^(n-j). -/
def derivativeTerm (j : ℕ) (f : Series) (x : K) (n : ℕ) : ℂ :=
  embed ((x^j)⁻¹) * (embed (falling n j) * term f (embed x) n)

theorem jointPure [ExternalInput.Evertse] (arith : I4Dispersa.PureTarget) (hs : PrimeSet S)
    (T : I → Finset S) (ne : ∀ i, (T i).Nonempty) (inj : Function.Injective T)
    (f : I → Series) (hf : ∀ i, PascalOn (T i) (f i))
    (x : K) (hx : InDisc x) (m : ℕ) :
    ∃ z : I × Fin m → ℂ, (∀ i, HasSum (derivativeTerm i.2.val (f i.1) x) (z i)) ∧
      AlgebraicIndependent K z := by
  obtain ⟨y,v,ai⟩ := mixed (N := m) arith hs T ne inj f hf x hx m
  let a (i : I × Fin m) := (x ^ i.2.val)⁻¹
  refine ⟨fun i => embed (a i) * y i,?_,?_⟩
  · intro i
    unfold derivativeTerm
    simpa [sample,derivativeTerm,mix,min_eq_right i.2.isLt.le,
      Nat.sub_eq_zero_of_le i.2.isLt.le,a] using (v i).mul_left (embed (a i))
  · exact triangular (fun _ => 0) id a (fun _ => 0)
      (fun i => inv_ne_zero (pow_ne_zero _ hx.1)) ai (fun i => by simp)
end I4Base
