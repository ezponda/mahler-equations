import ArticleOne.BPeriod
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {S : Alphabet} {M b D : ℕ}

theorem free_iff (hs : Bases S) {e : S → ℕ} (norm : Normal S M e) (hm : 0 < M)
    (c : Fin M) (g : S) :
    e g ≤ ν (c.val+M) g ↔ g.val ^ e g ∣ c.val := by
  obtain ⟨N,E,_⟩ := norm g
  rw [ν, ← padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' (Nat.add_pos_right c.val hm).ne']
  exact Nat.add_modEq_right.dvd_iff (by rw [E]; exact dvd_mul_right _ _)

def translate (P : MvPolynomial S K) (w : S → ℕ) : MvPolynomial S K :=
  ∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, (C (w i : K) + X i) ^ d i

theorem translate_deg (P : MvPolynomial S K) (w : S → ℕ) :
    (translate P w).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro d hd
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hd)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  exact (Nat.mul_le_mul_left (d i) (show (C (w i : K) + X i).totalDegree ≤ 1 from
    (totalDegree_add _ _).trans (by rw [totalDegree_C,totalDegree_X]; decide))).trans (Nat.mul_one _).le

theorem translate_eval (P : MvPolynomial S K) (w v : S → ℕ) :
    eval (fun i => (v i : K)) (translate P w) =
    eval (fun i => ((w i + v i : ℕ) : K)) P := by
  rw [translate,map_sum,eval_eq _ P]
  simp only [map_mul,eval_C,map_prod,map_pow,map_add,eval_X,Nat.cast_add]

def Weight.extract (a : Weight S M b D) (w : S → ℕ) : Weight S M b D :=
  ⟨a.indexPos,a.maskPos,fun c τ => translate
    (a.A ⟨(dil w * c.val)%M,Nat.mod_lt _ a.indexPos⟩
      (fun i => ⟨(w i + (τ i).val)%b,Nat.mod_lt _ a.maskPos⟩)) w,
    fun _ _ => (translate_deg _ _).trans (a.bound _ _)⟩

theorem Weight.extract_seq (a : Weight S M b D) (hs : Bases S) (w : S → ℕ) (n : ℕ) :
    (a.extract w).seq n = a.seq (dil w*n) := by
  by_cases hn : n = 0
  · simp [hn,Weight.seq]
  rw [Weight.at_pos _ (Nat.pos_of_ne_zero hn),a.at_pos (Nat.mul_pos (dil_pos hs w)
    (Nat.pos_of_ne_zero hn))]
  unfold Weight.read extract
  simp only [translate_eval,dil_shift hs w (Nat.pos_of_ne_zero hn),
    Nat.mul_mod_mod,Nat.add_mod_mod]

def cut (Q : ℕ) (u : ℕ → K) (n : ℕ) := if Q ∣ n then 0 else u n
def liftSeq (Q : ℕ) (u : ℕ → K) (n : ℕ) := if Q ∣ n then u (n/Q) else 0

theorem split_seq (Q : ℕ) (u : ℕ → K) :
    u = cut Q u + liftSeq Q (fun n => u (Q*n)) := by
  funext n
  by_cases h : Q ∣ n
  · simp [cut,liftSeq,h,Nat.mul_div_cancel' h]
  · simp [cut,liftSeq,h]

theorem cut_period (a : Weight S M b D) (hs : Bases S) (g : S) (one : ∀ i : S, i = g)
    (k : ℕ) : HasPeriod (g.val^k*M) (cut (g.val^k) a.seq) := by
  intro n m hn hm eq
  have E := eq.of_dvd (dvd_mul_right _ _)
  have both := E.dvd_iff dvd_rfl
  by_cases dn : g.val^k ∣ n
  · simp [cut,dn,both.mp dn]
  have low : ν n g < k := lt_of_not_ge (fun h => dn
    ((padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hn.ne').mpr h))
  have ev : (ν n : S → ℕ) = ν m := by
    funext i
    rw [one i]
    exact frozen (hs.gt g) hn hm E low
  rw [cut,cut,ite_eq_right dn,ite_eq_right (mt both.mpr dn),a.at_pos hn,a.at_pos hm,
    a.residue (eq.of_dvd (dvd_mul_left _ _)),ev]

theorem lift_period {Q T : ℕ} (hq : 0 < Q) {u : ℕ → K} (h : HasPeriod T u) :
    HasPeriod (Q*T) (liftSeq Q u) := by
  intro n m hn hm eq
  have both := eq.dvd_iff (dvd_mul_right _ _)
  by_cases dn : Q ∣ n
  · have dm := both.mp dn
    rw [liftSeq,liftSeq,ite_eq_left dn,ite_eq_left dm]
    apply h _ _ (Nat.div_pos (Nat.le_of_dvd hn dn) hq) (Nat.div_pos (Nat.le_of_dvd hm dm) hq)
    apply Nat.ModEq.mul_left_cancel' hq.ne'
    rwa [Nat.mul_div_cancel' dn,Nat.mul_div_cancel' dm]
  simp [liftSeq,dn,mt both.mpr dn]

variable {I : Type} [Fintype I]

def Independent (u : I → ℕ → K) :=
  ∀ c : I → K, Periodic (fun n => ∑ i, c i * u i n) → ∀ i, c i = 0

theorem extract_independent (a : I → Weight S M b D) (hs : Bases S)
    (g : S) (one : ∀ i : S, i = g) (k : ℕ) (hm : 0 < M)
    (hi : Independent fun i => (a i).seq) :
    Independent fun i n => (a i).seq (g.val^k*n) := by
  intro c hc
  apply hi c
  obtain ⟨T,ht,h⟩ := hc
  let Q := g.val^k
  have hq : 0 < Q := pow_pos (lt_trans Nat.zero_lt_one (hs.gt g)) _
  let u := fun n => ∑ i, c i * (a i).seq n
  have H : HasPeriod (Q*T) (liftSeq Q (fun n => u (Q*n))) := lift_period hq h
  have A : HasPeriod (Q*M) (cut Q u) := by
    intro n m p q E
    have read (j : ℕ) : cut Q u j = ∑ i, c i * cut Q (a i).seq j := by
      by_cases d : Q ∣ j <;> simp [cut,d,u]
    rw [read,read]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (c i * ·) (cut_period (a i) hs g one k n m p q E)
  change Periodic u
  rw [split_seq Q u]
  refine ⟨(Q*M)*(Q*T), by positivity, ?_⟩
  intro n m p q E
  change n ≡ m [MOD Q*M*(Q*T)] at E
  exact congrArg₂ (· + ·) (A n m p q (E.of_dvd (dvd_mul_right _ _)))
    (H n m p q (E.of_dvd (dvd_mul_left _ _)))

theorem extract_one (a : Weight S M b D) (hs : Bases S) (g : S) (one : ∀ i : S, i = g)
    (k : ℕ) :
    a.seq = cut (g.val^k) a.seq + liftSeq (g.val^k) (a.extract (fun _ => k)).seq := by
  have E : dil (S := S) (fun _ => k) = g.val ^ k := by
    unfold dil
    apply Finset.prod_eq_single_of_mem g (Finset.mem_univ _)
    intro i _ ne
    exact (ne (one i)).elim
  have F : (a.extract (fun _ => k)).seq = fun n => a.seq (g.val^k*n) := by
    funext n
    rw [a.extract_seq hs,E]
  rw [F]
  exact split_seq _ _
end I6B
