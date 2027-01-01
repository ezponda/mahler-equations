import Core.Step183
import Core.Lift183
import Core.Terminal183
noncomputable section
namespace II183
open II106 II108 Filter A152
open scoped Classical
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} (t : Data l q I G) (N : I → Set (K × K))
    (α : K) (F : ∀ b : Block N, G b.1 → Germ K)
    {m : ℕ} (z : Fin m → Index q G N) (level : Fin m → ℕ)

inductive Path : ℕ → Index q G N → Prop
  | start (i : Fin m) : Path (level i) (z i)
  | next {h u v} : Path h u → Child t N u v → Path (h+1) v

abbrev Ends (H : ℕ) := {u // Path t N z level H u}

theorem ancestry {H : ℕ} {u : Index q G N} (h : Path t N z level H u) :
    ∃ i, tag u = tag (z i) ∧ lab (z i) ∣ lab u ∧ level i ≤ H ∧
      (jet u).1 ≤ (jet (z i)).1 ∧ (jet u).2.1 ≤ (jet (z i)).2.1 ∧
      (jet u).2.2 ≤ (jet (z i)).2.2 := by
  induction h with
  | start i => exact ⟨i,rfl,dvd_refl _,le_rfl,le_rfl,le_rfl,le_rfl⟩
  | next _ e ih =>
    obtain ⟨i,a,b,c,d,f,g⟩ := ih
    obtain ⟨r,_,t',n,j,v,w⟩ := e
    exact ⟨i,t'.trans a,b.trans ⟨r,n⟩,Nat.le.step c,j.trans d,v.trans f,w.trans g⟩

def Lifting (Ω : Type) [NormedField Ω] [Algebra K Ω] (hq : 2 ≤ q) :=
  ∀ P : MvPolynomial (Fin m) K,
    MvPolynomial.aeval (fun i => II181.valAt N Ω α F (level i) (z i)) P = 0 →
    ∃ H, (∀ i, level i < H) ∧
      ∃ Q : MvPolynomial (Fin m ⊕ Ends t N z level H) (reg α),
        Q.totalDegree = P.totalDegree ∧
        MvPolynomial.map (sp α).toRingHom Q = MvPolynomial.rename Sum.inl P ∧
        MvPolynomial.eval₂ (II183.germ α).toRingHom
          (Sum.elim (fun i => formal N F hq (level i) (z i))
            (fun v => formal N F hq H v.val)) Q = 0

variable [CompleteSpace Ω]
set_option maxHeartbeats 1300000 in
theorem lifting (hq : 2 ≤ q) (cop : Nat.Coprime q l)
    (hz : ‖algebraMap K Ω α‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g))
    (ind : ∀ᶠ H : ℕ in atTop, AlgebraicIndependent K
      (fun u : {u : Index q G N // ∃ i, u.val.1 = (z i).val.1} => II181.valAt N Ω α F H u.val)) :
    Lifting t N α F z level Ω hq := by
  intro P hp
  obtain ⟨H,hi,gt⟩ := (ind.and (eventually_all.mpr fun i => eventually_gt_atTop (level i))).exists
  let Y := fun v : Ends t N z level H => formal N F hq H v.val
  let y := fun v : Ends t N z level H => II181.valAt N Ω α F H v.val
  have ai : AlgebraicIndependent K y := by
    have mem (v : Ends t N z level H) : ∃ i, v.val.val.1 = (z i).val.1 := by
      obtain ⟨i,e,_⟩ := ancestry t N z level v.property
      have eq := congrArg Sigma.fst e
      exact ⟨i,eq⟩
    let inc : Ends t N z level H → {u : Index q G N // ∃ i, u.val.1 = (z i).val.1} :=
      fun v => ⟨v.val,mem v⟩
    have inj : Function.Injective inc := by
      intro a b h
      have hh := congrArg Subtype.val h
      exact Subtype.ext hh
    exact hi.comp inc inj
  have recu (d h : ℕ) (e : h+d=H) (u : Index q G N) (hu : Path t N z level h u) :
      Rep α Y y (formal N F hq h u) (II181.valAt N Ω α F h u) := by
    induction d generalizing h u with
    | zero =>
      have eq : h = H := by omega
      subst h
      exact base (α:=α) (Y:=Y) (y:=y) ⟨u,hu⟩
    | succ d ih =>
      apply oneStep t N α F Y y sol hq cop hz
      exact fun v hv => ih (h+1) (by omega) v (.next hu hv)
  choose A deg hs hg using fun i => recu (H-level i) (level i) (Nat.add_sub_of_le (gt i).le)
    (z i) (.start i)
  exact ⟨H,gt,lift (sp α) (II183.germ α) _ _ y Y A deg hs hg ai P hp⟩
end II183
