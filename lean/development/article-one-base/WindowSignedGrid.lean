import WindowActualIsolation
import WindowGeometricSlots
import WindowSignedReading

/-! A signed window for the complete original polynomial on a fixed
choice of grid cells. Exterior slot choices are separated by the
actual sieve, and ray choices are restored inside the small boxes. -/
noncomputable section
namespace ArticleI.Manuscript.WindowRawArrays
open scoped Classical
open Finset ArticleI.LabelledCoefficients

variable {S : Alphabet} {I : Type} [Fintype I] {G : ℕ} {a : I → S →₀ ℕ}
variable {L ρ δ mesh C₁ : ℝ} {K₀ : ℕ}
variable {X Y : Type} {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
variable {P : WindowBoxTag S G I → Polynomial ℤ}

private theorem taggedRayCover {Y : Type} {X : Type}
    {g : X ⊕ Y → Series} {e : ∀ j, WindowFactorExpansion (g j)}
    {N : ℕ} {v : Y → S →₀ ℕ} {F A : ℕ}
    (supp : WindowTagSupports e N v F A) (m : (X ⊕ Y) →₀ ℕ) (h : ℕ)
    (cover : TaggedCoverAt S G a L δ mesh C₁ K₀) (room : (F:ℝ)*h ≤ L^(1-δ))
    (r : RayWord (e := e) (m := m) (N := N) h) :
    ∀ j : RayCopy m, copySeed (rayLabel m j) (r.val j).1 ≠ .impulse →
      ∃ k ∈ windowBoxPositions S G a δ mesh ∩ windowSmallPositions S G a δ mesh,
        (copySeed (rayLabel m j) (r.val j).1).conductor *
          copyDilation (rayLabel m j) (r.val j).1 ∣ windowBoxSize S a L δ mesh k :=
  geometricRayCover cover F h room r
    (fun j => supp.smooth _ _ (r.val j).1.property)
    (fun j => (supp.conductor _ _ (r.val j).1.property).1)
    (fun j => (supp.conductor _ _ (r.val j).1.property).2)

/-- The identities on both sides hold with the same filter and the
same polar polynomial for all offsets in the window. -/
theorem signedGridWindow (hs : PrimeSet S) (cover : TaggedCoverAt S G a L δ mesh C₁ K₀)
    (P₀ : MvPolynomial (X ⊕ Y) ℚ) (N D k₀ F A f k B NP w : ℕ)
    (regular : Finset I)
    (grid : WindowSlotGrid S (fun j => index S (a j)) (windowBoxSize (J := G) S a L δ mesh)
      regular f F B k L ρ δ)
    (residue : I → WindowResidue f) (cell : I → Fin k) (v : Y → S →₀ ℕ)
    (supp : WindowTagSupports e N v F A)
    (mixedInitial : ∀ i t, (e (.inl i)).initial t = 1)
    (valuation : ∀ i t, t ∈ (e (.inl i)).terms N →
      ∀ p : S, ((e (.inl i)).seed t).conductor.factorization p.val+NP ≤ K₀)
    (shape : ∀ j d t, t ∈ (e j).terms d ↔ (e j).smooth t ≤ d)
    (count : ∀ m ∈ P₀.support, (copies m).card ≤ D)
    (orders : ∀ m ∈ P₀.support, ∀ (p : Outer e m N) (i : copies m), (seedAt e p i).order ≤ k₀)
    (W : WindowBoxTag S G I → Polynomial K)
    (fact : ∀ j ∈ windowBoxPositions S G a δ mesh,
      (boxPolynomial (P j) (windowBoxSize S a L δ mesh j) : Series) =
        (1-PowerSeries.X^(windowBoxSize S a L δ mesh j))^(D*(k₀+1))*(W j : Series))
    (deg : ∀ j ∈ windowBoxPositions S G a δ mesh,
      D*(k₀+1)*windowBoxSize S a L δ mesh j+(W j).natDegree =
        windowBoxSize S a L δ mesh j*(P j).natDegree)
    (bigger : ∀ j ∈ windowBoxPositions S G a δ mesh, w ≤ windowBoxSize S a L δ mesh j*(P j).natDegree)
    (constant : ∀ j ∈ windowBoxPositions S G a δ mesh, (P j).coeff 0 ≠ 0)
    (boxCap : ∀ q ∈ windowBoxPositions S G a δ mesh, (P q).natDegree ≤ B)
    (nCap : (windowBoxPositions S G a δ mesh).card ≤ NP)
    (crt : ∀ (p : S) q, q ∈ windowBoxPositions S G a δ mesh →
      ∀ d ∈ (P q).support, d ≠ 0 →
      let H := windowBoxSize S a L δ mesh q
      d*(H/p.val^H.factorization p.val) ≡ 1 [MOD p.val^(NP+1)])
    (positive : ∀ j, 0 < grid.u j (residue j) (cell j))
    (unique : ∀ (i j : I) (s bi bj : ℕ), 0 < bi → 0 < bj →
      bi ≤ (∏ p : S, p.val) → bj ≤ (∏ p : S, p.val) →
        index S (a i) = bi*s → index S (a j) = bj*s → i = j)
    (room : (F:ℝ)*w ≤ L^(1-δ)) (cut : (N:ℝ) ≤ L^2) :
    let u (j : I) := grid.u j (residue j) (cell j)
    let s := taggedSlotSpec (G := G) a δ mesh u regular
    let x := ∑ j, s.target j
    let J := combinedWindowFilter (windowBoxPositions S G a δ mesh) (windowBoxSize S a L δ mesh) P
    x+w ≤ N →
    (∀ m : P₀.support, ∀
      (data : ∀ p : Outer e m.val N, CappedOuter e p (windowBoxPositions S G a δ mesh)
        (windowSmallPositions S G a δ mesh) (windowBoxSize S a L δ mesh) P),
        ∀ {n : ℕ} (h : ℤ) (t : ActualWord data n), (n:ℤ) = (x:ℤ)+h → h.natAbs ≤ w →
      (t.arithmetic a δ mesh u h).Isolated (a := a) u
        (fun j => t.occurrence a δ mesh (mixedLabel m.val j) (supp.dilationAt _ _) (supp.seedAt _ _).1) regular) →
    (∀ n < x, x-w ≤ n → PowerSeries.coeff n (filtered g P₀ J) = 0) ∧
    ∀ h ≤ w, PowerSeries.coeff (x+h) (filtered g P₀ J) =
        J.coeff 0 * PowerSeries.coeff h (MvPolynomial.aeval g
          (windowPolarPolynomial (H := windowBoxSize S a L δ mesh) (P := P) e s P₀ N)) := by
  intro u s x J enough isolate
  let positions := windowBoxPositions S G a δ mesh
  let small := windowSmallPositions S G a δ mesh
  let H := windowBoxSize (J := G) S a L δ mesh
  let : Fact (∀ j : positions, 0 < H j.val) := ⟨fun j => cover.positive _ j.property⟩
  obtain ⟨data,read⟩ := filteredCoefficientByOriginalIndices e P₀ N D k₀ positions small H P
    W fact deg shape count orders
  constructor
  · intro n hn lower
    have le : n ≤ N := by omega
    let h : ℤ := (n:ℤ)-x
    have hn' : h < 0 := by
      exact sub_neg.mpr (by exact_mod_cast hn)
    have abs : h.natAbs ≤ w := by
      have nle : (n:ℤ) ≤ x := by exact_mod_cast hn.le
      have lo : (x:ℤ) ≤ (n:ℤ)+w := by exact_mod_cast (show x ≤ n+w by omega)
      have h' : h = -((x:ℤ)-n) := by dsimp [h]; ring
      rw [h',Int.natAbs_neg,← Int.toNat_of_nonneg (sub_nonneg.mpr nle)]
      simpa only [Int.natAbs_natCast] using (Int.toNat_le.mpr (by omega) :
        ((x:ℤ)-n).toNat ≤ w)
    apply filteredLeftIdentity e P₀ N n data (read n le)
    intro m
    constructor
    intro t
    obtain ⟨_,_,_,near,_,_⟩ := isolate m (data m) h t (by dsimp [h]; ring) abs
    exact (not_lt_of_ge near) hn'
  · intro h hw
    have total : x+h ≤ N := by omega
    have tail : h ≤ N := by omega
    have sep (m : P₀.support) :
        SlotDilationSeparates (e := e) (m := m.val) (N := N) (H := H) (P := P) s := by
      apply geometricGridSeparates hs cover regular f F B k NP grid residue cell positive boxCap nCap _ crt unique
      intro i t
      have inside := t.property
      have bound := (shape _ _ _).mp inside
      have dilation : copyDilation (mixedLabel m.val i) t = (e (.inl i.1)).smooth t.val := by
        change (e (.inl i.1)).smooth t.val*(e (.inl i.1)).initial t.val = _
        exact congrArg (fun z => (e (.inl i.1)).smooth t.val*z) (mixedInitial i.1 t.val) |>.trans (mul_one _)
      exact ⟨supp.smooth _ _ inside,(supp.conductor _ _ inside).1,
        (by rw [dilation]; exact (by exact_mod_cast bound : ((e (.inl i.1)).smooth t.val:ℝ) ≤ N).trans cut),
        (supp.conductor _ _ inside).2,valuation _ _ inside⟩
    have matched (m : P₀.support) (t : ActualWord (data m) (x+h)) : Nonempty (t.Matching s) := by
      have abs : (h:ℤ).natAbs ≤ w := by simpa using hw
      have ok := isolate m (data m) (h:ℤ) t (by simp) abs
      exact matching_of_isolated a δ mesh hs cover u regular h t
        (supp.dilationAt _) (fun i => (supp.seedAt _ i).1) ok
    have rayRoom : (F:ℝ)*h ≤ L^(1-δ) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hw) (Nat.cast_nonneg F)).trans room
    refine filteredRightIdentity e s P₀ N h tail data (read _ total) shape
      (taggedSlotSpec_separate a δ mesh u regular)
      (taggedSlotSpec_avoidSmall a δ mesh u regular)
      (fun j => hw.trans (bigger _ j.property)) constant
      (fun m r j hj => ?_) sep matched
    obtain ⟨k,hk,hdiv⟩ := taggedRayCover supp m.val h cover rayRoom r j hj
    have mem := mem_inter.mp hk
    let : DecidableEq (WindowBoxTag S G I) := Classical.decEq _
    exact ⟨k,mem_inter.mpr mem,hdiv⟩

end ArticleI.Manuscript.WindowRawArrays
