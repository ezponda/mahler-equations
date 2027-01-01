import Core.Extreme267
namespace II268
open II266
variable {K E : Type} [Field K] [Field E] [Algebra K E] {q : ℕ}
def Edge (K : Type) [Field K] [Algebra K E] (q d : ℕ) (lt : ℕ → ℕ → Prop)
    (v : ℕ → ℕ → E) := ∀ h n, 0 < n → Nat.Coprime n q → ∀ S : Subalgebra K E,
      (∀ m, 0 < m → Nat.Coprime m q → lt (n*d) m → v (h+1) m ∈ S) →
      (v h n ∈ S ↔ v (h+1) (n*d) ∈ S)
theorem path {d : ℕ} (pd : 0 < d) (cd : Nat.Coprime d q)
    (lt : ℕ → ℕ → Prop) (mul : ∀ a b c, 0 < c → lt a b → lt (a*c) (b*c))
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (v : ℕ → ℕ → E) (edge : Edge K q d lt v)
    (S : Subalgebra K E) (h t n : ℕ) (pn : 0 < n) (cn : Nat.Coprime n q)
    (rest : ∀ m, 0 < m → Nat.Coprime m q → lt (n*d^t) m → v (h+t) m ∈ S) :
    v h n ∈ S ↔ v (h+t) (n*d^t) ∈ S := by
  induction t generalizing n h with
  | zero => simp
  | succ t ih =>
    rw [pow_succ',← mul_assoc,show h+(t+1) = h+1+t by omega] at rest ⊢
    refine Iff.trans (edge h n pn cn S ?_) (ih (h+1) _ (Nat.mul_pos pn pd) (cn.mul_left cd) rest)
    intro m pm cm gt
    have H := mul _ _ _ (pow_pos pd t) gt
    apply (ih (h+1) m pm cm (fun b pb cb g => rest b pb cb (trans _ _ _ H g))).mpr
    exact rest _ (Nat.mul_pos pm (pow_pos pd t)) (cm.mul_left (cd.pow_left t)) H

theorem extreme {d : ℕ} (pd : 0 < d) (cd : Nat.Coprime d q)
    (lt : ℕ → ℕ → Prop) (irr : ∀ a, ¬ lt a a)
    (mul : ∀ a b c, 0 < c → lt a b → lt (a*c) (b*c))
    (trans : ∀ a b c, lt a b → lt b c → lt a c)
    (v : ℕ → ℕ → E) (edge : Edge K q d lt v)
    (terminal : ∀ H, AlgebraicIndependent K (fun a : lab q => v H a.val))
    (j c : ℕ) (pc : 0 < c) (cc : Nat.Coprime c q)
    (order : ∀ i r H : ℕ, i < r → r ≤ H →
      lt (c^i*d^(j*H-j*i)) (c^r*d^(j*H-j*r))) :
    AlgebraicIndependent K (fun i : ℕ => v (j*i) (c^i)) := by
  apply II267.triangular (q:=q)
  intro i H le
  let L (r : ℕ) := c^r*d^(j*H-j*r)
  have pl (r) : 0 < L r := Nat.mul_pos (pow_pos pc _) (pow_pos pd _)
  have cl (r) : Nat.Coprime (L r) q := (cc.pow_left r).mul_left (cd.pow_left _)
  refine ⟨_,⟨L i,pl i,cl i⟩,terminal (j*H),?_⟩
  intro S mem
  have far (m : ℕ) (pm : 0 < m) (cm : Nat.Coprime m q) (g : lt (L i) m) : v (j*H) m ∈ S :=
    mem ⟨m,pm,cm⟩ (fun e => by have h : m = L i := congrArg Subtype.val e; subst m; exact irr _ g)
  have P (r : ℕ) (hr : r ≤ H) (hi : i ≤ r) : v (j*r) (c^r) ∈ S ↔ v (j*H) (L r) ∈ S := by
    have p := path pd cd lt mul trans v edge S (j*r) (j*H-j*r) (c^r) (pow_pos pc _) (cc.pow_left r)
    rw [Nat.add_sub_of_le (Nat.mul_le_mul_left j hr)] at p
    apply p
    intro m pm cm g
    rcases hi.eq_or_lt with e|e
    · subst r; exact far m pm cm g
    exact far m pm cm (trans _ _ _ (order i r H e hr) g)
  exact ⟨(P i le le_rfl).mp,fun r h hr => (P r hr h.le).mpr (far _ (pl r) (cl r) (order i r H h hr))⟩
end II268
