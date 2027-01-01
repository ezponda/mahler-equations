import Core.Labels153
noncomputable section
namespace II154
namespace Raw
open II105 II106 II107 Polynomial
variable {K : Type} [Field K] {R : Subring K}
abbrev Fam (K : Type) := K × K → ℕ → ℕ → K
def jet (A : Polynomial R) (x : K) (r : ℕ) := (taylor x (A.map R.subtype)).coeff r
inductive Rep (R : Subring K) : Fam K → Prop
| term (A B : Polynomial R) : Rep R (fun x r s => jet A x.1 r * jet B x.2 s)
| add {f g} : Rep R f → Rep R g → Rep R (fun x r s => f x r s + g x r s)
| scale (c : R) {f} : Rep R f → Rep R (fun x r s => (c:K) * f x r s)
theorem zero : Rep R (fun _ _ _ => 0) := by
  simpa [jet] using Rep.term (0 : Polynomial R) 0
theorem sum {ι : Type} (S : Finset ι) (f : ι → Fam K) (h : ∀ i ∈ S, Rep R (f i)) :
    Rep R (fun x r s => ∑ i ∈ S, f i x r s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (R:=R))
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact .add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem jetX (A : Polynomial R) (x : K) (r : ℕ) :
    jet (X*A) x r = x * jet A x r + if 0 < r then jet A x (r-1) else 0 := by
  cases r <;> simp [jet,taylor_apply,mul_comp,add_mul,coeff_C_mul,coeff_X_mul,add_comm]
theorem v {f : Fam K} (h : Rep R f) :
    Rep R (fun x r s => x.1 * f x r s + if 0 < r then f x (r-1) s else 0) := by
  induction h with
  | term A B =>
    convert Rep.term (X*A) B using 1
    funext x r s
    rw [jetX]
    split <;> ring
  | add _ _ ih ig =>
    convert Rep.add ih ig using 1
    funext x r s
    split <;> ring
  | scale c _ ih =>
    convert Rep.scale c ih using 1
    funext x r s
    split <;> ring
theorem w {f : Fam K} (h : Rep R f) :
    Rep R (fun x r s => x.2 * f x r s + if 0 < s then f x r (s-1) else 0) := by
  induction h with
  | term A B =>
    convert Rep.term A (X*B) using 1
    funext x r s
    rw [jetX]
    split <;> ring
  | add _ _ ih ig =>
    convert Rep.add ih ig using 1
    funext x r s
    split <;> ring
  | scale c _ ih =>
    convert Rep.scale c ih using 1
    funext x r s
    split <;> ring
def mon (x : K) (a r : ℕ) := (taylor x (X^a)).coeff r
theorem rect1 (P A : Polynomial R) (p : P.Monic) (p0 : 0 < P.natDegree)
    (J : ℕ) (x : K) (hx : (X-C x)^(J+1) ∣ P.map R.subtype) (r : ℕ) (hr : r ≤ J) :
    jet A x r = ∑ a : Fin P.natDegree, mon x a.val r * ((A %ₘ P).coeff a.val : K) := by
  have hh : X^(J+1) ∣ taylor x ((P * (A /ₘ P)).map R.subtype) := by
    obtain ⟨H,hH⟩ := hx
    rw [Polynomial.map_mul,hH,taylor_apply,mul_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,
      add_sub_cancel_right]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have red : jet A x r = jet (A %ₘ P) x r := by
    conv => lhs; rw [← modByMonic_add_div A P]
    simp only [jet,Polynomial.map_add,map_add,coeff_add,X_pow_dvd_iff.mp hh r (by omega),add_zero]
  rw [red,Fin.sum_univ_eq_sum_range (fun a => mon x a r * ((A %ₘ P).coeff a : K))]
  have lt : (A %ₘ P).natDegree < P.natDegree := natDegree_modByMonic_lt A p (by intro h; simp [h] at p0)
  conv => lhs; rw [as_sum_range_C_mul_X_pow' _ lt]
  simp only [jet,mon,Polynomial.map_sum,taylor_apply,sum_comp,mul_comp,Polynomial.map_C,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,C_comp,pow_comp,X_comp,Subring.subtype_apply,mul_comm]
  simp only [Polynomial.finsetSum_coeff,coeff_mul_C]
theorem rect {f : Fam K} (h : Rep R f) (J : ℕ) (V W : Finset K)
    (P Q : Polynomial R) (p : P.Monic) (q' : Q.Monic)
    (p0 : 0 < P.natDegree) (q0 : 0 < Q.natDegree)
    (hv : ∀ v ∈ V, (X-C v)^(J+1) ∣ P.map R.subtype)
    (hw : ∀ w ∈ W, (X-C w)^(J+1) ∣ Q.map R.subtype) :
    ∃ c : Fin P.natDegree → Fin Q.natDegree → R,
      ∀ v ∈ V, ∀ w ∈ W, ∀ r ≤ J, ∀ s ≤ J,
      f (v,w) r s = ∑ a, ∑ b, mon v a.val r * mon w b.val s * (c a b : K) := by
  induction h with
  | term A B =>
    refine ⟨fun a b => (A %ₘ P).coeff a.val * (B %ₘ Q).coeff b.val,?_⟩
    intro v hv' w hw' r hr s hs
    dsimp only; rw [rect1 P A p p0 J v (hv v hv') r hr,rect1 Q B q' q0 J w (hw w hw') s hs,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Subring.coe_mul]; ring
  | add _ _ ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    refine ⟨fun u v => a u v + b u v,?_⟩
    intro v hv' w hw' r hr s hs
    simp only [ha v hv' w hw' r hr s hs,hb v hv' w hw' r hr s hs,
      Subring.coe_add,mul_add,Finset.sum_add_distrib]
  | scale c _ ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨fun u v => c * a u v,?_⟩
    intro v hv' w hw' r hr s hs
    simp only [ha v hv' w hw' r hr s hs,Subring.coe_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring

variable [CharZero K] {l q : ℕ} [hp : Fact l.Prime] {I : Type} {G : I → Type}
    {L : Type} [NormedField L] [NormedAlgebra ℚ_[l] L] (j : K →+* L)
theorem integral {p : Polynomial ℚ} (h : good l p) (n : ℕ) :
    PowerSeries.coeff n (liftP K p).toPowerSeries ∈ II119.base l j := by
  let : CharZero L := ⟨fun a b e => Nat.cast_injective (R:=K) (j.injective (by simpa using e))⟩
  rw [coeff_coe,liftP,coeff_map]
  refine ⟨⟨(p.coeff n : ℚ_[l]),Padic.norm_rat_le_one (hp.out.coprime_iff_not_dvd.mp (h n).symm)⟩,?_⟩
  change algebraMap ℚ_[l] L (p.coeff n : ℚ_[l]) = j (algebraMap ℚ K (p.coeff n))
  simp
variable (t : Data l q I G) (i : I) (g : G i)
theorem integralInput (n : ℕ) :
    PowerSeries.coeff n (input t K i g) ∈ II119.base l j := by
  let R := II119.base l j
  let D : PowerSeries R := (1-PowerSeries.X^(t.a i g))^(t.b i g)
  have ha := ((t.ok i).2.2.2.2 g).2.2.1
  have du : IsUnit D := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [D,ha.ne'])
  let H := (liftP K ((1-X^(t.a i g))^(t.b i g))).toPowerSeries
  have ed : PowerSeries.map R.subtype D = H := by
    simp [H,D,liftP]
  have eu : H⁻¹ = PowerSeries.map R.subtype (↑(du.unit⁻¹) : PowerSeries R) := by
    have e : H * PowerSeries.map R.subtype (↑(du.unit⁻¹) : PowerSeries R) = 1 := by
      rw [← ed,← map_mul,show D * (↑(du.unit⁻¹) : PowerSeries R) = 1 from du.unit.val_inv,map_one]
    have nz : PowerSeries.constantCoeff H ≠ 0 := (denom t i g).trans_ne one_ne_zero
    exact left_inv_eq_right_inv (PowerSeries.inv_mul_cancel H nz) e
  unfold input
  rw [eu,PowerSeries.coeff_mul]
  apply R.sum_mem
  intro m _
  rw [PowerSeries.coeff_map]
  exact R.mul_mem (Subtype.property _) (integral j (((t.ok i).2.2.2.2 g).1) _)

abbrev SF (K : Type) [Field K] := K × K → ℕ → ℕ → PowerSeries K
def row (F : SF K) (n : ℕ) : Fam K := fun x r s => PowerSeries.coeff n (F x r s)
omit [CharZero K] in
theorem conv (F : SF K) (n : ℕ) (h : ∀ m ≤ n, Rep R (row F m))
    (Z : PowerSeries K) (hz : ∀ m, PowerSeries.coeff m Z ∈ R) :
    Rep R (fun x r s => PowerSeries.coeff n (Z * F x r s)) := by
  simp only [PowerSeries.coeff_mul]
  refine sum _ (fun (m : ℕ × ℕ) x r s => PowerSeries.coeff m.1 Z * PowerSeries.coeff m.2 (F x r s)) ?_
  intro m hm
  have e := Finset.mem_antidiagonal.mp hm
  exact .scale ⟨_,hz m.1⟩ (h m.2 (by omega))
omit [CharZero K] in
theorem seed (Z : PowerSeries K) (n : ℕ) (hz : PowerSeries.coeff n Z ∈ R) :
    Rep R (fun _ r s => PowerSeries.coeff n (if r = 0 ∧ s = 0 then Z else 0)) := by
  convert Rep.scale ⟨_,hz⟩ (Rep.term (1 : Polynomial R) 1) using 1
  funext x r s
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [hr,hs,jet,coeff_one]
theorem branchRep (F : K × K → Germ K) (n d : ℕ) (hd : d ∈ alphabet t i)
    (h : ∀ m ≤ n, Rep (II119.base l j) (fun x r s => PowerSeries.coeff m (hassePair r s (F x)))) :
    Rep (II119.base l j) (fun x r s => PowerSeries.coeff n
      (hassePair r s (branch t i x d * F x))) := by
  let A : SF K := fun x r s => hassePair r s (F x)
  have hc (p : Polynomial ℚ) (ok : good l p) := conv A n h (liftP K p).toPowerSeries (integral j ok)
  have ne : l ≠ 1 := hp.out.ne_one
  by_cases hd1 : d = 1
  · subst d
    convert Rep.add (hc _ (t.ok i).1) (w (hc _ (t.ok i).2.2.1)) using 1
    funext x r s
    by_cases hs : 0 < s <;>
      simp [pairBranch,weight,Ne.symm ne,hs,add_mul,mul_assoc,PowerSeries.coeff_C_mul,A,add_assoc]
  by_cases hdl : d = l
  · subst d
    convert v (hc _ (t.ok i).2.1) using 1
    funext x r s
    by_cases hr : 0 < r <;>
      simp [pairBranch,weight,ne,hr,mul_assoc,PowerSeries.coeff_C_mul,A]
  have hm : d ∈ t.more i := by simpa [alphabet,hd1,hdl] using hd
  convert Rep.scale (l : II119.base l j) (hc _ ((t.ok i).2.2.2.1 d hm).2.2) using 1
  funext x r s
  simp only [pairBranch,weight,hdl,hd1,false_and,ite_false,add_zero,coe_mul,coe_C,mul_assoc,PowerSeries.coeff_C_mul,A,Subring.coe_natCast]

theorem solved (F : K × K → Germ K) (hf : ∀ x, solves t i x g (F x)) (hq : 2 ≤ q) (n : ℕ) :
    Rep (II119.base l j) (fun x r s => PowerSeries.coeff n (hassePair r s (F x))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp only [(hf _).1]
      exact zero
    have e (x : K × K) (r s : ℕ) := pairEq t i x g (F x) (hf x) r s
    simp only [e,map_add,map_sum]
    apply Rep.add (seed _ n (integralInput j t i g n))
    refine sum (alphabet t i) (fun d x r s => PowerSeries.coeff n
      (hassePair r s (branch t i x d * II106.subst (q*d) (F x)))) ?_
    intro d hd
    apply branchRep j t i (fun x => II106.subst (q*d) (F x)) n d hd
    intro m hm
    have big := letter t i hq d hd
    have nz : q*d ≠ 0 := by omega
    simp only [II106.subst,dite_eq_left nz,hasse_expandParameters,PowerSeries.coeff_expand]
    split
    · exact ih _ (lt_of_le_of_lt (Nat.div_le_div_right hm) (Nat.div_lt_self (by omega) big))
    · exact zero
end Raw
open II105 II106 II107 Polynomial
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [hp : Fact l.Prime]
    {I : Type} {G : I → Type} {L : Type} [NormedField L] [NormedAlgebra ℚ_[l] L]
theorem raw (t : Data l q I G) (i : I) (g : G i) (hq : 2 ≤ q) (_hl : Nat.Coprime q l)
    (j : K →+* L) (J : ℕ) (V W : Finset K)
    (P Q : Polynomial (II119.base l j)) (p : P.Monic) (q' : Q.Monic)
    (p0 : 0 < P.natDegree) (q0 : 0 < Q.natDegree)
    (hv : ∀ v ∈ V, (X-C v)^(J+1) ∣ P.map (II119.base l j).subtype)
    (hw : ∀ w ∈ W, (X-C w)^(J+1) ∣ Q.map (II119.base l j).subtype) :
    ∃ raw : Fin P.natDegree → Fin Q.natDegree → PowerSeries (II119.base l j),
      ∀ v ∈ V, ∀ w ∈ W, ∀ F : Germ K, solves t i (v,w) g F →
      ∀ r ≤ J, ∀ s ≤ J, ∀ n : ℕ, PowerSeries.coeff n (hassePair r s F) =
        ∑ a, ∑ b, (taylor v (X^a.val)).coeff r * (taylor w (X^b.val)).coeff s *
          ((PowerSeries.coeff n (raw a b)).val : K) := by
  choose f hf using fun x : K × K => (II107.unique t i x g hq).exists
  choose c hc using fun n => Raw.rect (Raw.solved j t i g f hf hq n) J V W P Q p q' p0 q0 hv hw
  refine ⟨fun a b => PowerSeries.mk (fun n => c n a b),?_⟩
  intro v hv' w hw' F h r hr s hs n
  rw [(II107.unique t i (v,w) g hq).unique h (hf (v,w))]
  simp only [PowerSeries.coeff_mk]
  exact hc n v hv' w hw' r hr s hs
end II154
