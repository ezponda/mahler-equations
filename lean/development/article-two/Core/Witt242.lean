import Core.Fiber210
import Core.Generic241
noncomputable section
namespace II242
open WittVector MvPolynomial
open scoped Classical
variable {l n : ℕ} [hp : Fact l.Prime] {A : Type} [CommRing A] [CharP A l]

omit [CharP A l] in
theorem diff {T : Type} [Fintype T] (n : ℕ) (c : WittVector l A)
    (b u v : T → WittVector l A) (h : ∀ t k, k < n → (u t).coeff k = (v t).coeff k) :
    (c + ∑ t, b t * u t).coeff n - (c + ∑ t, b t * v t).coeff n =
    ∑ t, ghostComponent n (b t) * ((u t).coeff n - (v t).coeff n) := by
  have he (t) : II121.low n (u t) = II121.low n (v t) := by
    ext k
    simp only [II121.low,coeff_mk]
    split
    · exact h t k ‹_›
    · rfl
  have eq : truncate n (∑ t, b t * u t) = truncate n (∑ t, b t * v t) := by
    simp only [map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro t _
    rw [← II121.truncLow n (u t),he,II121.truncLow]
  have hl : II121.low n (∑ t, b t * u t) = II121.low n (∑ t, b t * v t) := by
    ext k
    simp only [II121.low,coeff_mk]
    split
    · simpa only [coeff_truncate] using congrArg (fun x => TruncatedWittVector.coeff ⟨k,‹_›⟩ x) eq
    · rfl
  rw [II121.add,II121.add n c (∑ t, b t * v t),hl,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub,II121.row n b u,II121.row n b v]
  simp only [he,add_sub_add_right_eq_sub,Finset.sum_sub_distrib,mul_sub]

variable {K : Type} [Field K] [CharP K l] [Algebra K A]
local notation "I" => Fin n
structure Layout (K : Type) [Field K] (n l : ℕ) [Fact l.Prime] where
  level : Fin n → ℕ
  height : Fin n → ℕ
  a : Fin n → WittVector l K
  b : Fin n → WittVector l K
  nz : ∀ i, (a i).coeff 0 ≠ 0
  c : Fin n → WittVector l K
  wire : Fin n → ℕ → Option (Fin n)
  self : ∀ i, wire i (level i) = some i
  extra : Fin n → ℕ
  coef : ∀ i, Fin (extra i) → WittVector l K
  input : ∀ i, Fin (extra i) → ℕ → Option (Fin n)
  twist : ∀ i, Fin (extra i) → Bool
variable (p : Layout K n l)
def lit (i : I) := (p.b i).coeff 0 ≠ 0
def prior (i j : I) := p.height j < p.height i ∧ (lit p i → lit p j)
def valid : Prop :=
  (∀ i k, k < p.level i → ∀ j, p.wire i k = some j → prior p i j) ∧
  (∀ i t k, k < p.level i → ∀ j, p.input i t k = some j → prior p i j) ∧
  (∀ i t, (p.coef i t).coeff 0 ≠ 0 → ∀ j, p.input i t (p.level i) = some j → prior p i j)
def vec (x : I → A) (f : ℕ → Option I) : WittVector l A :=
  WittVector.mk l fun k => ((f k).map x).getD 0
def y (x : I → A) (i : I) (t : Fin (p.extra i)) :=
  if p.twist i t then WittVector.frobenius (vec (l:=l) x (p.input i t))
  else vec x (p.input i t)
def top (x : I → A) (i : I) :=
  WittVector.map (algebraMap K A) (p.c i) +
    ∑ t, WittVector.map (algebraMap K A) (p.coef i t) * y p x i t
def selfPart (x : I → A) (i : I) (r : Bool) :=
  if r then WittVector.frobenius (vec (l:=l) x (p.wire i)) else vec x (p.wire i)
def run (x : I → A) (i : I) :=
  (top p x i + ∑ r : Bool, WittVector.map (algebraMap K A)
    (if r then p.b i else p.a i) * selfPart p x i r).coeff (p.level i)
def mask (x : I → A) (i j : I) := if prior p i j then x j else 0
theorem same (x : I → A) (i : I) (f : ℕ → Option I) (k : ℕ)
    (h : ∀ j, f k = some j → prior p i j) :
    (vec (l:=l) x f).coeff k = (vec (l:=l) (mask p x i) f).coeff k := by
  cases e : f k with
  | none => simp [vec,e]
  | some j => simp [vec,e,mask,h j e]
theorem lower (v : valid p) (x : I → A) (i : I) (s : ℕ) (hs : s ≤ p.level i) :
    (top p x i).coeff s = (top p (mask p x i) i).coeff s := by
  rw [← sub_eq_zero,top,top,diff s _ _ _ _ (by
    intro t k hk
    unfold y
    split <;> simp only [coeff_frobenius_charP,same p x i _ _ (v.2.1 i t k (hk.trans_le hs))])]
  apply Finset.sum_eq_zero
  intro t _
  rw [II121.reduced,map_coeff]
  by_cases z : (p.coef i t).coeff 0 = 0
  · simp [z,zero_pow (pow_ne_zero _ hp.out.ne_zero)]
  have h : ∀ j, p.input i t s = some j → prior p i j := by
    rcases hs.eq_or_lt with rfl|lt
    · exact v.2.2 i t z
    exact v.2.1 i t s lt
  unfold y
  split <;> simp [coeff_frobenius_charP,same p x i _ _ h]
def lead (a : I → WittVector l K) (i : I) := (a i).coeff 0 ^ (l ^ p.level i)
theorem principal (v : valid p) (x : I → A) (i : I) :
    run p x i = algebraMap K A (lead p p.a i) * x i +
      algebraMap K A (lead p p.b i) * (x i)^l + run p (mask p x i) i := by
  let z := mask p x i
  have E : truncate (p.level i + 1) (top p x i) = truncate (p.level i + 1) (top p z i) := by
    ext k
    rw [coeff_truncate,coeff_truncate]
    exact lower p v x i _ (Nat.le_of_lt_succ k.isLt)
  have changeC (u : WittVector l A) : (top p x i + u).coeff (p.level i) =
      (top p z i + u).coeff (p.level i) := by
    have e : truncate (p.level i+1) (top p x i + u) = truncate (p.level i+1) (top p z i + u) := by
      rw [map_add,map_add,E]
    simpa only [coeff_truncate] using congrArg (fun w => TruncatedWittVector.coeff
      (⟨p.level i,Nat.lt_succ_self _⟩ : Fin (p.level i+1)) w) e
  have zz : z i = 0 := by simp [z,mask,prior]
  rw [← sub_eq_iff_eq_add,run,run,changeC,diff _ _ _ _ _ (by
    intro r k hk
    unfold selfPart
    split <;> simp only [coeff_frobenius_charP,same p x i _ _ (v.1 i k hk)])]
  simp [Fintype.sum_bool,II121.reduced,selfPart,coeff_frobenius_charP,vec,p.self,
    lead,zz,show mask p x i i = 0 from zz,zero_pow hp.out.ne_zero,add_comm]
def row : II210.Row K n l where
  ht := p.height
  a := lead p p.a
  b := lead p p.b
  nz i := pow_ne_zero _ (p.nz i)
  R := run p (X (R:=K))
theorem ev (x : I → A) (i : I) :
    aeval x (run p (X (R:=K)) i) = run p x i := by
  let f := (aeval x (R:=K)).toRingHom
  have C' (w : WittVector l K) : WittVector.map f
      (WittVector.map (algebraMap K (MvPolynomial I K)) w) =
        WittVector.map (algebraMap K A) w := by ext k; simp [f]
  have V (g : ℕ → Option I) : WittVector.map f (vec (l:=l) X g) = vec x g := by
    ext k
    cases e : g k <;> simp [vec,f,e]
  have W (g : ℕ → Option I) : WittVector.map f (WittVector.frobenius (vec (l:=l) X g)) =
      WittVector.frobenius (vec x g) := by
    ext k
    rw [map_coeff,coeff_frobenius_charP,map_pow,← WittVector.map_coeff,V,coeff_frobenius_charP]
  unfold run top
  change f _ = _
  rw [← WittVector.map_coeff]
  simp only [map_add,map_sum,map_mul,C',selfPart,y,apply_ite (WittVector.map f),W,V]
theorem agrees (v : valid p) (x : I → A) : run p x = II210.value (row p) x := by
  funext i
  rw [principal p v x i,II210.value,II210.rest]
  have eq (j : I) : II210.earlier (row p) i j ↔ prior p i j := by
    simp [II210.earlier,row,lead,prior,lit,pow_ne_zero, pow_ne_zero_iff (pow_ne_zero _ hp.out.ne_zero)]
  simp only [eq]
  simp only [row,ev]
  rfl
theorem conclusion (v : valid p) [IsAlgClosed K] :
    (aeval (R:=K) (run p (X (R:=K)))).toRingHom.Finite ∧
    Function.Surjective (run p (A:=K)) ∧
    ∃ U : I → MvPolynomial I K, ∀ (B : Type) [CommRing B] [Algebra K B] [CharP B l],
      let g := fun (x : I → B) i => if lit p i then x i else run p x i
      Function.LeftInverse (fun z i => aeval z (U i)) g ∧
      Function.RightInverse (fun z i => aeval z (U i)) g := by
  rw [agrees p v, show run p (A:=K) = II210.value (row p) from funext (agrees p v)]
  refine ⟨II210.finite (row p),II210.onto (row p),?_⟩
  obtain ⟨U,hu⟩ := II210.inverse (row p)
  refine ⟨U,fun B _ _ _ => ?_⟩
  intro g
  have E : g = II210.value (II210.splitRow (row p)) := by
    funext x i
    rw [II210.split_value]
    have eq : (row p).b i = 0 ↔ ¬lit p i := by simp [lit,row,lead,pow_eq_zero_iff (pow_ne_zero _ hp.out.ne_zero)]
    unfold g
    rw [eq,agrees p v x]
    by_cases h : lit p i <;> simp [h]
  rw [E]
  exact hu B
end II242
