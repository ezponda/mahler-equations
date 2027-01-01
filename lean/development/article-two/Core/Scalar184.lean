import Core.Places183
noncomputable section
namespace II184
open II106 II108 II183 PowerSeries
open scoped Classical
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))
    (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    {m : ℕ} (z : Fin m → Index q G N) (level : Fin m → ℕ)

def Scalar (u : Index q G N) := jet u = (0,0,0)
def dilates (f g : PowerSeries K) := ∃ n : ℕ, ∃ hn : 0 < n, g = expand n hn.ne' f

theorem plainTag (u : Index q G N) (hu : Scalar N u) :
    plain F u = II105.hassePair 0 0 (F (tag u).1 (tag u).2) := by
  rcases u with ⟨⟨b,g,n,j,r,s⟩,h⟩
  change (j,r,s) = (0,0,0) at hu
  obtain ⟨rfl,e⟩ := Prod.mk.inj hu
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rfl

theorem descendant (hq : 2 ≤ q) (sc : ∀ i, Scalar N (z i)) (H : ℕ) (u : Ends t N z level H) :
    ∃ i, dilates (formal N F hq (level i) (z i)) (formal N F hq H u.val) := by
  obtain ⟨i,ht,hd,le,a,b,c⟩ := ancestry t N z level u.property
  have su : Scalar N u.val := by
    rw [sc i] at a b c
    exact Prod.ext (Nat.eq_zero_of_le_zero a)
      (Prod.ext (Nat.eq_zero_of_le_zero b) (Nat.eq_zero_of_le_zero c))
  have dv := Nat.mul_dvd_mul (pow_dvd_pow q le) hd
  obtain ⟨n,en⟩ := dv
  have hn : 0 < n := by
    have hu : 0 < lab u.val := u.val.property.1
    have pp : 0 < q^H*lab u.val := by positivity
    rw [en] at pp
    exact Nat.pos_of_ne_zero (fun e => by simp [e] at pp)
  refine ⟨i,n,hn,?_⟩
  unfold formal
  rw [← expand_mul,plainTag N F u.val su,plainTag N F (z i) (sc i),ht]
  congr 2
  exact en.trans (Nat.mul_comm _ _)

def evalSeries (Ω : Type) [NormedField Ω] [Algebra K Ω] (f : PowerSeries K) :=
  ∑' n : ℕ, algebraMap K Ω (coeff n f) * algebraMap K Ω α ^ n

theorem formalValue (hq : 2 ≤ q) (H : ℕ) (u : Index q G N) :
    evalSeries α Ω (formal N F hq H u) = II181.valAt N Ω α F H u := by
  let n := q^H*lab u
  have hn : 0 < n := by have : 0 < lab u := u.property.1;unfold n;positivity
  let f := formal N F hq H u
  let g := fun k : ℕ => algebraMap K Ω (coeff k f) * algebraMap K Ω α ^ k
  have h : ∀ b ∉ Set.range (fun i => n*i), g b = 0 := by
    intro b hb
    have d : ¬ n ∣ b := by rintro ⟨i,rfl⟩;exact hb ⟨i,rfl⟩
    simp [g,f,formal,coeff_expand,show ¬ q^H*u.val.2.2.1 ∣ b from d]
  change (∑' i, g i) = _
  have sub : Function.support g ⊆ Set.range (fun i => n*i) := by
    intro b hb
    exact by_contra fun e => hb (h b e)
  rw [← Function.Injective.tsum_eq (mul_right_injective₀ hn.ne') sub]
  have np : 0 < q^H*u.val.2.2.1 := hn
  simp [g,f,formal,n,lab,Nat.mul_div_cancel_left _ np,coeff_expand,plain,II181.valAt]

def LiftAt (Ω : Type) [NormedField Ω] [Algebra K Ω] (U : Fin m → PowerSeries K) :=
  ∀ P : MvPolynomial (Fin m) K, MvPolynomial.aeval (fun i => evalSeries α Ω (U i)) P = 0 →
    ∃ (s : ℕ) (Y : Fin s → PowerSeries K), (∀ j, ∃ i, dilates (U i) (Y j)) ∧
      ∃ Q : MvPolynomial (Fin m ⊕ Fin s) (Polynomial K),
        MvPolynomial.map (Polynomial.evalRingHom α) Q = MvPolynomial.rename Sum.inl P ∧
        MvPolynomial.eval₂ (algebraMap (Polynomial K) (PowerSeries K)) (Sum.elim U Y) Q = 0
end II184
