import Core.Rows154
noncomputable section
namespace II154
open II105 II106 II107 II108 II150 II151 II153 Finset Polynomial
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

def node (z : Index q G N) := z.val.1.2.val
def weight (A : ℕ → Fin (J+1) → K) (z : Index q G N) (a : Box J v w) :=
  A (jet z).1 a.1 * (taylor (node z).1 (X^a.2.1.val)).coeff (jet z).2.1 *
    (taylor (node z).2 (X^a.2.2.val)).coeff (jet z).2.2

omit [Field K] [CharZero K] in
theorem separate (z z' : Index q G N) (hk : key z = key z') (hn : node z = node z')
    (hj : jet z = jet z') : z = z' := by
  rcases z with ⟨⟨⟨i,⟨a,ha⟩⟩,g,n,d⟩,h⟩
  rcases z' with ⟨⟨⟨i',⟨a',ha'⟩⟩,g',n',d'⟩,h'⟩
  change a = a' at hn
  change d = d' at hj
  change ((⟨i,g⟩ : Σ j, G j),n) = (⟨i',g'⟩,n') at hk
  cases hk
  subst a' d'
  rfl

theorem coordInj : Function.Injective (coord (J := J) (v := v) (w := w)) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp [coord,Fin.ext_iff] at h ⊢
  exact h

omit [CharZero K] in
theorem tensor (a a' : Fin (J+1) → K) (b b' : Fin v → K) (c c' : Fin w → K) :
    (∑ z : Box J v w, (a z.1 * b z.2.1 * c z.2.2) * (a' z.1 * b' z.2.1 * c' z.2.2)) =
    (∑ i, a i * a' i) * (∑ i, b i * b' i) * (∑ i, c i * c' i) := by
  rw [mul_assoc]
  simp only [Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

omit [CharZero K] in
theorem rank (g : Grid t j u M J) (P Q : K[X]) (p : P.Monic) (q₀ : Q.Monic)
    (pv : 0 < P.natDegree) (qw : 0 < Q.natDegree) (V W : Finset K)
    (hV : ∀ v ∈ V, (X-C v)^(J+1) ∣ P) (hW : ∀ w ∈ W, (X-C w)^(J+1) ∣ Q)
    (nv : ∀ k, (node (u k)).1 ∈ V) (nw : ∀ k, (node (u k)).2 ∈ W)
    (ord : ∀ k, (jet (u k)).order ≤ J) (inj : Function.Injective u)
    (A : ℕ → Fin (J+1) → K)
    (dual : ∀ a ≤ J, ∃ c : Fin (J+1) → K, ∀ b ≤ J, (∑ i, A b i * c i) = if b = a then 1 else 0)
    (pin : Fin m → Box J P.natDegree Q.natDegree → Fin g.columns.dim)
    (ok : ∀ k a, idAt g (pin k a) = (key (u k),coord a)) :
    Function.Surjective (mat pin (fun k => weight A (u k))).mulVec := by
  let : Nonempty (Box J P.natDegree Q.natDegree) := ⟨0,⟨0,pv⟩,⟨0,qw⟩⟩
  apply onto (fun k => key (u k)) pin _
    (fun i => ((idAt g i).1,Function.invFun coord (idAt g i).2))
  · intro k z
    rw [ok]
    exact congrArg (Prod.mk (key (u k))) (Function.leftInverse_invFun coordInj z)
  have bounds (k) : (jet (u k)).1 ≤ J ∧ (jet (u k)).2.1 ≤ J ∧ (jet (u k)).2.2 ≤ J := by
    have e := ord k
    unfold Jet.order at e
    omega
  intro k
  obtain ⟨a,ha⟩ := dual _ (bounds k).1
  obtain ⟨b,hb⟩ := crt P p V J hV _ (nv k) _ (bounds k).2.1
  obtain ⟨c,hc⟩ := crt Q q₀ W J hW _ (nw k) _ (bounds k).2.2
  refine ⟨fun z => a z.1 * b z.2.1 * c z.2.2,?_⟩
  intro i h
  let B : Fin P.natDegree → K := fun r => (taylor (node (u i)).1 (X^r.val)).coeff (jet (u i)).2.1
  let D : Fin Q.natDegree → K := fun r => (taylor (node (u i)).2 (X^r.val)).coeff (jet (u i)).2.2
  apply (tensor (A (jet (u i)).1) a B b D c).trans
  unfold B D
  rw [ha _ (bounds i).1,hb _ (nv i) _ (bounds i).2.1,hc _ (nw i) _ (bounds i).2.2]
  by_cases e : i = k
  · subst i; simp
  rw [ite_eq_right e]
  split_ifs with h1 h2 h3
  · have hn := Prod.ext h2.1 h3.1
    have hj := Prod.ext h1 (Prod.ext h2.2 h3.2)
    exact (e (inj (separate _ _ h hn hj))).elim
  all_goals simp
end II154
