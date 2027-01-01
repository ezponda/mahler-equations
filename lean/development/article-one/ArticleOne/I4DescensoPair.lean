import ArticleOne.I4DescensoTyped
namespace I4Descenso
open ArticleI ArticleI.Manuscript Finset Filter Real Mesh PowerSeries
open scoped Classical
noncomputable section
variable {S : Alphabet} {I : Type} {J D budget Q : ℕ} {ρ δ m η : ℝ}
  {N K₀ F f : ℕ} [NeZero N] [NeZero f] {M : Mesh S J Q δ ρ m}
  {cat : Catalogue S budget (boxes S J)} {L : Columns S I} {r : I}

omit [NeZero N] in
theorem RegularType.castAt (R : RegularType L r N K₀ F) (s t : ℕ) (w : ℚ)
    (sp : 0 < s) (tp : 0 < t) :
    ((w * coeff (t*s) (periodic s (L.order r) (L.psi r s)):ℚ):ℂ) =
    ((w*R.c s:ℚ):ℂ) * component (periodicSeed R.g R.k.val ((chosenSeeds R.g).v R.seed)) t := by
  rw [periodic,coeff_mk,ite_eq_left (dvd_mul_left s t),Nat.mul_div_cancel _ sp,ite_eq_right tp.ne',R.order]
  simp only [component,periodicSeed,LinearMap.coe_mk,AddHom.coe_mk,coeff_mk,tp.ne',ite_false,
    map_mul,map_pow,map_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,R.value s t tp]
  ring

def pairSample (G : Nodes M cat I N K₀ F) (L : Columns S I) (r : I) (s n : ℕ) : Samples N K₀ :=
  fun a j => ((coeff n (M.filterSide cat true) *
    coeff (G.u a j*Q-n) (periodic s (L.order r) (L.psi r s)):ℚ):ℂ)

omit [NeZero f] in
theorem pairTrace (hs : PrimeSet S) (h : Parameters S.card D ρ δ m η)
    (cat : Catalogue S budget (boxes S J)) (F : ℕ) :
    ∀ᶠ Q : ℕ in atTop, ∀ (M : Mesh S J Q δ ρ m) (G : Nodes M cat I N K₀ F)
      (f : ℕ) [NeZero f] (i : (chosenSeeds f).I) (k : Fin (K₀+1)) (L : Columns S I) (r : I)
      (R : RegularType L r N K₀ F), R.g ≤ f →
      ∀ s ∈ outer M (L.f r), ∀ n : ℕ, SampleSum G i k (pairSample G L r s n)
        (if s = Q ∧ n = 0 then ((coeff 0 (M.filterSide cat true)*R.hit i k Q:ℚ):ℂ) else 0) := by
  filter_upwards [affine (I := I) (N := N) (K₀ := K₀) hs h cat F] with Q step
  intro M G f inst i k L r R le s mem n
  obtain ⟨allowed,out⟩ := mem_filter.mp mem
  have sp := (mem_filter.mp allowed).2.1
  split
  · next main =>
    obtain ⟨rfl,rfl⟩ := main
    convert directTerm G i k R le (coeff 0 (M.filterSide cat true)) using 1
    funext a j
    simp only [pairSample,Nat.sub_zero]
    exact R.castAt _ _ _ sp (by exact_mod_cast zero_lt_one.trans_le (G.large.trans (G.bounds a j).1))
  · next off =>
    by_cases zero : pairSample G L r s n = 0
    · rw [zero]; exact .zero
    have ex : ∃ a j, pairSample G L r s n a j ≠ 0 := by
      by_contra! no
      exact zero (funext fun a => funext (no a))
    obtain ⟨a,j,nonzero⟩ := ex
    unfold pairSample at nonzero
    rw [Rat.cast_ne_zero] at nonzero
    obtain ⟨nz,per⟩ := mul_ne_zero_iff.mp nonzero
    obtain ⟨dv,ne⟩ := periodicSupport per
    let t := (G.u a j*Q-n)/s
    have val : t*s = G.u a j*Q-n := Nat.div_mul_cancel dv
    have tp : 0 < t := Nat.pos_of_mul_pos_right (by rw [val]; exact Nat.pos_of_ne_zero ne)
    have psi : L.psi r s t ≠ 0 := by
      rw [periodic,coeff_mk,ite_eq_left dv] at per
      exact fun z => per (by simp only [show (G.u a j*Q-n)/s = t from rfl,tp.ne',ite_false,z,mul_zero])
    have fp : 0 < L.f r := by rw [R.eq]; exact NeZero.pos _
    obtain ⟨b,c,qb,nc,all,why⟩ := step M G (L.f r) n s fp (R.eq.le.trans R.cap)
      (L.supported r) nz allowed out ⟨a,j,t,tp,R.unit hs s t tp psi,by omega⟩
    have loss : ∃ p : ℕ, 1 < p ∧ p ∣ R.g ∧ p ∣ b := by
      rw [← R.eq]
      rcases why with ⟨z,one,_⟩|bad
      · rw [one,one_mul] at qb
        exact (off ⟨qb.symm,z⟩).elim
      exact bad
    convert SampleSum.lower (G := G) (i := i) (k := k) R.dvd ((chosenSeeds R.g).v R.seed)
      R.k b c ((coeff n (M.filterSide cat true)*R.c s:ℚ):ℂ) (fun a j => (all a j).1)
      le (Or.inr loss) using 1
    funext a j
    rw [pairSample,(all a j).2]
    exact R.castAt _ _ _ sp (Nat.sub_pos_of_lt (all a j).1)
end
end I4Descenso
