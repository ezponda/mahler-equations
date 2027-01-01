import Core.Order243
noncomputable section
namespace II244
open WittVector Matrix
open scoped Classical
variable {K : Type} [Field K] {l n : ℕ} [hp : Fact l.Prime] [CharP K l]
def red : (WittVector l K) →+* K := WittVector.constantCoeff
def sh (a d q : K) (j r s : ℕ) :=
  q^j * ((if r = s then a else 0) + (if r = s+1 then d else 0))
def lg {l : ℕ} (b q : K) (j r s : ℕ) := (q*l : K)^j * (if r = s then b else 0)
variable (M N : Matrix (Fin n) (Fin n) (WittVector l K)) (V : Matrix (Fin n) (Fin n) K)
theorem heads (inv : M * N = 1)
    (tw : ((red (l:=l) (K:=K)).mapMatrix M) * V = (_root_.frobenius K l).mapMatrix ((red (l:=l) (K:=K)).mapMatrix M))
    (S L : Matrix (Fin n) (Fin n) (WittVector l K)) (a b d q : K) (j r s : ℕ)
    (short : (red (l:=l) (K:=K)).mapMatrix S = sh a d q j r s • (1 : Matrix (Fin n) (Fin n) K))
    (long : (red (l:=l) (K:=K)).mapMatrix L = lg (l:=l) b q j r s • V) :
    (red (l:=l) (K:=K)).mapMatrix (M * S * N) = sh a d q j r s • (1 : Matrix (Fin n) (Fin n) K) ∧
    (red (l:=l) (K:=K)).mapMatrix (M * L * ((WittVector.frobenius (p:=l) (R:=K)).mapMatrix N)) =
      lg (l:=l) b q j r s • (1 : Matrix (Fin n) (Fin n) K) := by
  have E : (red (l:=l) (K:=K)).mapMatrix M * (red (l:=l) (K:=K)).mapMatrix N = 1 := by rw [← map_mul,inv,map_one]
  have F : (red (l:=l) (K:=K)).mapMatrix ((WittVector.frobenius (p:=l) (R:=K)).mapMatrix N) =
      (_root_.frobenius K l).mapMatrix ((red (l:=l) (K:=K)).mapMatrix N) := by
    ext i k
    change (WittVector.frobenius (N i k)).coeff 0 = (N i k).coeff 0 ^ l
    rw [coeff_frobenius_charP]
  constructor
  · rw [map_mul,map_mul,short,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,E]
  rw [map_mul,map_mul,long,F,Matrix.mul_smul,tw,Matrix.smul_mul,← map_mul,E,map_one]
theorem extra (T : Matrix (Fin n) (Fin n) (WittVector l K)) :
    (red (l:=l) (K:=K)).mapMatrix (M * ((l:(WittVector l K)) • T) * N) = 0 := by
  rw [Matrix.mul_smul,Matrix.smul_mul]
  ext i k
  change red ((l:(WittVector l K)) * _) = 0
  rw [map_mul,map_natCast,CharP.cast_eq_zero,zero_mul]
end II244
