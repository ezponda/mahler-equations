import ArticleOne.I4ContactoAngleScoreDensity
open Real
namespace I4Contacto.Angles
noncomputable section

/-- Two alternating half-circle arcs with endpoints at one and three quarters. -/
def signPhase (x : ℝ) : ℤ := if ⌊2*x+1/2⌋ % 2 = 0 then 1 else -1

def signMargin (x d : ℝ) :=
  ∀ k : ℤ, 2*d < |(2*x+1/2)-k|

lemma signUnit (x : ℝ) : |signPhase x| ≤ 1 := by unfold signPhase; split <;> norm_num

lemma signPeriod (x : ℝ) (k : ℤ) : signPhase (x+k) = signPhase x := by
  unfold signPhase
  rw [show 2*(x+k)+1/2 = (2*x+1/2)+((2*k:ℤ):ℝ) by push_cast;ring,
    Int.floor_add_intCast,Int.add_mul_emod_self_left]

theorem signStable {x y d : ℝ} (h : signMargin x d) (close : |y-x| ≤ d) :
    signPhase y = signPhase x := by
  let z := 2*x+1/2
  let j := ⌊z⌋
  have l : (j:ℝ) ≤ z := Int.floor_le _
  have u : z < (j:ℝ)+1 := Int.lt_floor_add_one _
  have lo : 2*d < z-j := by
    have e : 2*d < |z-(j:ℝ)| := h j
    rwa [abs_of_nonneg (sub_nonneg.mpr l)] at e
  have hi : 2*d < (j:ℝ)+1-z := by
    have e : 2*d < |z-((j+1:ℤ):ℝ)| := h (j+1)
    push_cast at e
    rw [abs_of_nonpos (sub_nonpos.mpr u.le)] at e
    linarith only [e]
  have q : ⌊2*y+1/2⌋ = j := by
    rw [abs_le] at close
    apply Int.floor_eq_iff.mpr
    exact ⟨by dsimp [z] at lo;linarith [close.1],by dsimp [z] at hi;linarith [close.2]⟩
  unfold signPhase
  rw [q]

theorem signNear {x θ d : ℝ} {n : ℕ} (h : signMargin x d) (u : near θ n d) :
    signPhase (x+n*θ) = signPhase x := by
  obtain ⟨k,hk⟩ := u
  have e := signStable h (show |(x+n*θ-k)-x| ≤ d by
    rw [show x+n*θ-k-x=n*θ-k by ring]
    exact hk)
  rw [show x+n*θ=(x+n*θ-k)+(k:ℝ) by ring,signPeriod,e]

def phaseScore {ι : Type} (θ v : ι → ℝ) (i : ι) (j : ℤ) := signPhase (v i+j*θ i)

theorem scorePhaseMargin {ι : Type} (θ v : ι → ℝ) (j : ℤ) {d : ℝ}
    (m : ∀ i, signMargin (v i+j*θ i) d) :
    ∀ i n, near (θ i) n d → phaseScore θ v i (j+n) = phaseScore θ v i j := by
  intro i n h
  unfold phaseScore
  push_cast
  rw [show v i+((j:ℝ)+n)*θ i = (v i+j*θ i)+n*θ i by ring]
  exact signNear (m i) h
