import Core.Defs181
import Core.Return174
noncomputable section
namespace II181
open II105 II106 II107 II108 Finset Filter
open scoped Classical NumberField
variable {K Ω : Type} [Field K] [CharZero K] [NormedField Ω] [Algebra K Ω] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}
section
variable (t : Data l q I G)
theorem pairRegular (z : Σ b : Block N, G b.1) (a : Jet)
    (x : K) (hz : ‖algebraMap K Ω x‖ < 1) :
    (inputPair t z a).2.eval x ≠ 0 := by
  unfold inputPair
  split
  · generalize a.1 = j
    let i := z.1.1
    let g := z.2
    let p := (liftP K (t.p i g), (1-Polynomial.X^(t.a i g) : Polynomial K)^(t.b i g))
    change (diff^[j] p).2.eval x ≠ 0
    induction j with
    | zero =>
      have ha := ((t.ok i).2.2.2.2 g).2.2.1
      have ne : x^(t.a i g) ≠ 1 := by
        intro he
        have lt := pow_lt_one₀ (norm_nonneg _) hz ha.ne'
        rw [← norm_pow,← map_pow,he,map_one,norm_one] at lt
        exact lt.false
      simpa [p] using pow_ne_zero (t.b i g) (sub_ne_zero.mpr (Ne.symm ne))
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      simpa [diff] using pow_ne_zero 2 ih
  · simp
end
variable (s : Finset (Good t N α H)) (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
theorem formatTower (hz : ‖algebraMap K Ω α‖ < 1) :
    format (tower s act hq hl) (α^(q^H)) := by
  choose S hs using matrixOptions (N := N) t
  let A := s.biUnion fun z => (jets z).biUnion fun a => S z.val.val.1 a.1
  let R := s.biUnion fun z => (jets z).image (inputPair t (tag z.val))
  have gp : 1 ≤ grow s := Nat.succ_pos _
  refine ⟨A,R,fixed s,(letters s).card,base s,q * grow s,
    hq.trans (Nat.le_mul_of_pos_right _ gp),fun k => ⟨cardinal s act k,?_⟩⟩
  intro i
  let u := (idx s k i).val
  obtain ⟨z,hz',ht,hj,hr,hw,_,hb⟩ := reach s act k (idx s k i) (enum_mem _ _)
  have he : u.val.1 = z.val.val.1 := by have hh := congrArg Sigma.fst ht;exact hh
  have hm : jet u ∈ jets z := mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hr),mem_range.mpr (Nat.lt_succ_of_le hw)⟩⟩
  have pos : 0 < lab u := u.property.1
  have power : (α^(q^H))^(q^k * lab u) = α^(q^(H+k)*lab u) := by rw [pow_add,← pow_mul,mul_assoc]
  refine ⟨q^k * lab u,by positivity,?_,?_,?_⟩
  · rw [mul_pow,← mul_assoc,mul_comm (base s),mul_assoc]
    exact Nat.mul_le_mul_left _ hb
  · refine ⟨inputPair t (tag u) (jet u),?_,?_,?_⟩
    · exact mem_biUnion.mpr ⟨z,hz',mem_image.mpr ⟨_,hm,by rw [ht]⟩⟩
    · apply II181.pairRegular (Ω:=Ω)
      rw [power,map_pow,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (by positivity)
    · rw [power];exact constantRow t α (H+k) u
  · intro j
    rw [power]
    obtain ⟨p,hp,e⟩ := hs _ _ α (H+k) u (idx s (k+1) j).val he rfl
    exact ⟨p,mem_biUnion.mpr ⟨z,hz',mem_biUnion.mpr ⟨jet u,hm,hp⟩⟩,e⟩

variable (F : ∀ b : Block N, G b.1 → Germ K) [Algebra.IsAlgebraic ℚ K]
theorem arithmetic43 (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
    (hz : ‖algebraMap K Ω α‖ < 1)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (height : Height43 K)
    (P : MvPolynomial (Fin ((tower s act hq hl).size 0)) K) (hn : P ≠ 0) :
    arithmetic s F act hq hl P := by
  obtain ⟨E₀,n₀,ha,hx,_⟩ := fieldFor s P
  by_cases hd : 0 < P.totalDegree
  · obtain ⟨E,n,le,costs⟩ := height _ _ _ (II181.formatTower (Ω:=Ω) s act hq hl hz) P hn hd E₀ n₀
    have mem : includesNodes s E := fun z h => ⟨le (hx z h).1,le (hx z h).2⟩
    obtain ⟨Y,b,c,hb,hY⟩ := model s F hq sol (paths t hq) E mem
    exact ⟨E,_,n,E.val.toRingHom,⟨α,le ha⟩,rfl,Y,b,c,hb,hY,fun _ => costs⟩
  · obtain ⟨Y,b,c,hb,hY⟩ := model s F hq sol (paths t hq) E₀ hx
    exact ⟨E₀,_,n₀,E₀.val.toRingHom,⟨α,ha⟩,rfl,Y,b,c,hb,hY,fun h => (hd h).elim⟩

end II181
