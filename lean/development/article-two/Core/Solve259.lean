import Core.Parts258
import Core.Class184
noncomputable section
namespace II259
open II105 II106 II256 Polynomial
variable {K : Type} [Field K] [CharZero K] {l q u : ℕ} {I J : Type} {G : I → Type}
theorem commute (hu : 0 < u) (n : ℕ) (f : Germ K) :
    expandParameters u hu.ne' (subst n f) = subst n (expandParameters u hu.ne' f) := by
  by_cases hn : n = 0
  · simp [subst,hn]
  simp only [subst,dite_eq_left hn]
  ext s r : 2
  change hassePair r s (expandParameters u hu.ne' (expandParameters n hn f)) = hassePair r s (expandParameters n hn (expandParameters u hu.ne' f))
  simp only [hasse_expandParameters,← PowerSeries.expand_mul]
  congr 2
  exact Nat.mul_comm _ _
theorem cp (hu : 0 < u) (p : Polynomial ℚ) :
    expandParameters u hu.ne' (constP K p) = constP K (expand ℚ u p) := by
  simp only [expandParameters,constP,liftP,Polynomial.map_expand,PowerSeries.map_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,II184.expPoly]
variable (t : Data l q I G) (i : J → I) (a : J → ℕ) (ha : ∀ j, 0 < a j)
theorem wt (j : J) (x : K × K) (d : ℕ) :
    weight (dilate t i a ha) j x d = expand K (a j) (weight t (i j) x d) := by
  unfold weight
  split_ifs <;> simp [dilate,liftP,Polynomial.map_expand]
theorem br (j : J) (x : K × K) (d : ℕ) :
    expandParameters (a j) (ha j).ne' (branch t (i j) x d) = branch (dilate t i a ha) j x d := by
  unfold branch
  split_ifs <;> simp only [wt,map_add,map_mul,cp (ha j),map_zero] <;> simp [expandParameters,II184.expPoly,dilate]
set_option maxHeartbeats 600000 in
theorem sol (j : J) (x : K × K) (g : G (i j)) (f : Germ K) (hf : solves t (i j) x g f) :
    solves (dilate t i a ha) j x g (expandParameters (a j) (ha j).ne' f) := by
  constructor
  · intro r s
    rw [hasse_expandParameters,PowerSeries.coeff_expand]
    simp [hf.1]
  have E := congrArg (expandParameters (a j) (ha j).ne') hf.2
  simp only [map_mul,map_sub,map_sum,cp (ha j),br t i a ha,commute (ha j),
    map_pow,map_one,expand_X,← pow_mul] at E
  exact E
end II259
