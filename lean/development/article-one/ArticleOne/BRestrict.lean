import ArticleOne.BOrder
noncomputable section
namespace I6B
open ArticleI MvPolynomial
variable {S T : Alphabet} {M b D : ℕ}

def insertVars (T : Alphabet) (u : S → ℕ) (i : S) : MvPolynomial T K :=
  if h : i.val ∈ T then X ⟨i.val,h⟩ else C (u i : K)

def freeze (T : Alphabet) (u : S → ℕ) (P : MvPolynomial S K) : MvPolynomial T K :=
  ∑ d ∈ P.support, C (P.coeff d) * ∏ i ∈ d.support, insertVars T u i ^ d i

theorem freeze_degree (T : Alphabet) (u : S → ℕ) (P : MvPolynomial S K) :
    (freeze T u P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_finsetSum_le
  intro d hd
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hd)
  apply Finset.sum_le_sum
  intro i _
  apply (totalDegree_pow _ _).trans
  have H : (insertVars T u i).totalDegree ≤ 1 := by
    unfold insertVars
    split
    · rw [totalDegree_X]
    · rw [totalDegree_C]; decide
  exact (Nat.mul_le_mul_left (d i) H).trans (Nat.mul_one _).le

def joinVars {A : Type} (u : S → A) (v : T → A) (i : S) :=
  if h : i.val ∈ T then v ⟨i.val,h⟩ else u i

theorem freeze_eval (u : S → ℕ) (v : T → ℕ) (P : MvPolynomial S K) :
    eval (fun i => (v i : K)) (freeze T u P) =
      eval (fun i => ((joinVars u v i : ℕ) : K)) P := by
  rw [freeze,map_sum,eval_eq _ P]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul,eval_C,map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  unfold insertVars joinVars
  split <;> simp

def Weight.restrictTo (a : Weight S M b D) (T : Alphabet) (u : Fin M → S → ℕ)
    (w : Fin M → K) : Weight T M b D :=
  ⟨a.indexPos,a.maskPos,fun c τ => C (w c) * freeze T (u c)
    (a.A c (joinVars (fun i => ⟨u c i % b,Nat.mod_lt _ a.maskPos⟩) τ)),by
    intro c τ
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (freeze_degree _ _ _).trans (a.bound _ _)⟩

theorem Weight.restrict_read (a : Weight S M b D) (T : Alphabet) (u : Fin M → S → ℕ)
    (w : Fin M → K) (n : ℕ) (v : T → ℕ) :
    let c : Fin M := ⟨n%M,Nat.mod_lt _ a.indexPos⟩
    (a.restrictTo T u w).read n v = w c * a.read n (joinVars (u c) v) := by
  dsimp only [Weight.read,restrictTo]
  rw [map_mul,eval_C,freeze_eval]
  congr 3
  funext i
  unfold joinVars
  split <;> rfl

def Depends (a : Weight S M b D) (g : S) :=
  ∀ n m, 0 < n → 0 < m → n ≡ m [MOD M] → ν n g = ν m g → a.seq n = a.seq m

theorem one_rep (a : Weight S M b D) (hs : Bases S) {e : S → ℕ}
    (norm : Normal S M e) (g : S) (dep : Depends a g) :
    ∃ a' : Weight {g.val} M b D, a'.seq = a.seq := by
  let T : Alphabet := {g.val}
  let u := fun c : Fin M => corner e (c.val+M)
  refine ⟨a.restrictTo T u (fun _ => 1),?_⟩
  funext n
  by_cases z : n = 0
  · simp [Weight.seq,z]
  have p := Nat.pos_of_ne_zero z
  let c : Fin M := ⟨n%M,Nat.mod_lt _ a.indexPos⟩
  have E : n ≡ c.val+M [MOD M] := by simp [Nat.ModEq,c]
  let v : S → ℕ := joinVars (u c) (ν n : T → ℕ)
  have ok : Allowed e v (ν n) := by
    intro i
    unfold v joinVars
    split
    · rfl
    · change min (corner e (c.val+M) i) (e i) = _
      rw [← corner_eq hs norm p (Nat.add_pos_right _ a.indexPos) E]
      simp [corner]
  obtain ⟨m,pm,q,eq,_⟩ := realize a hs norm p v ok
  have ev : ν m g = ν n g := by
    rw [eq]
    simp [v,joinVars,T,ν]
  rw [Weight.at_pos _ p,Weight.restrict_read,one_mul,← dep m n pm p q ev,
    a.at_pos pm,a.residue q,eq]
end I6B
