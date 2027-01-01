import Core.Ghost153
import Core.Degree153
import Core.Size153
import Core.Return151
noncomputable section
namespace II153
open Finset II105 II106 II108 II150 II151
open scoped Classical
variable {l q : ℕ} [hp : Fact l.Prime]
def sites (S A : Finset ℕ) : ℕ → Finset ℕ
  | 0 => S
  | k+1 => sites S A k ∪ (sites S A k).biUnion fun a => A.image (a * ·)

omit hp in
theorem reach (S A : Finset ℕ) (n k : ℕ) (h : n ∈ sites S A k)
    (M : ℕ) (init : ∀ a ∈ S, valid l q a ∧ a ≤ M)
    (ok : ∀ d ∈ A, valid l q d) :
    valid l q n ∧ n ≤ M*(A.sup id+1)^k ∧
      ∃ a ∈ S, n ∈ labelBox (fun d : A => d.val) a k := by
  induction k generalizing n with
  | zero =>
    have u := init n h
    refine ⟨u.1,by simpa using u.2,n,h,?_⟩
    simpa using labelBox_mem (fun d : A => d.val) n 0 (fun _ => 0) (fun _ => le_rfl)
  | succ k ih =>
    rw [sites] at h
    rcases mem_union.mp h with old|new
    · obtain ⟨v,b,a,ha,box⟩ := ih _ old
      refine ⟨v,b.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))),a,ha,?_⟩
      obtain ⟨e,_,rfl⟩ := mem_image.mp box
      exact labelBox_mem _ _ _ (fun i => (e i).val) (fun i => (e i).isLt.le)
    obtain ⟨u,hu,rest⟩ := mem_biUnion.mp new
    obtain ⟨d,hd,rfl⟩ := mem_image.mp rest
    obtain ⟨v,b,a,ha,box⟩ := ih _ hu
    have vd := ok d hd
    refine ⟨⟨Nat.mul_pos v.1 vd.1,Nat.coprime_mul_iff_left.mpr ⟨v.2,vd.2⟩⟩,?_,
      a,ha,boxNext A box hd⟩
    rw [pow_succ,← mul_assoc]
    exact Nat.mul_le_mul b ((le_sup (f:=id) hd).trans (Nat.le_succ _))

omit hp in
theorem countSites (S A : Finset ℕ) (k M : ℕ)
    (init : ∀ a ∈ S, valid l q a ∧ a ≤ M) (ok : ∀ d ∈ A, valid l q d) :
    (sites S A k).card ≤ S.card*(k+1)^A.card := by
  let box := fun a => labelBox (fun d : A => d.val) a k
  have sub : sites S A k ⊆ S.biUnion box := by
    intro n h
    exact mem_biUnion.mpr (reach S A n k h M init ok).2.2
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using (sum_le_sum (s := S) (f := fun a => (box a).card)
    (g := fun _ => (k+1)^Fintype.card A) (fun a _ => labelBox_card _ _ _))

theorem seeds (L : Finset ℕ) (M : ℕ) (h : ∀ n ∈ L, 0 < n ∧ Nat.Coprime n q ∧ n ≤ M) :
    ∃ S : Finset ℕ, S.card ≤ L.card ∧ (∀ a ∈ S, valid l q a ∧ a ≤ M) ∧
    ∀ n ∈ L, ∃ a ∈ S, ∃ i ≤ Nat.log l M, n = a*l^i := by
  have ex (n : L) := Nat.exists_eq_pow_mul_and_not_dvd (h _ n.property).1.ne' l hp.out.ne_one
  choose i a ha eq using ex
  have bounds (n : L) : a n ≤ M ∧ l^i n ≤ M := by
    have p := h _ n.property
    constructor
    · exact (Nat.le_of_dvd p.1 (by rw [eq n]; exact dvd_mul_left _ _)).trans p.2.2
    exact (Nat.le_of_dvd p.1 (by rw [eq n]; exact dvd_mul_right _ _)).trans p.2.2
  refine ⟨univ.image a,card_image_le.trans (by simp),?_,?_⟩
  · intro b hb
    obtain ⟨n,_,rfl⟩ := mem_image.mp hb
    have u := h _ n.property
    rw [eq n] at u
    exact ⟨⟨Nat.pos_of_mul_pos_left u.1,Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.coprime_mul_iff_left.mp u.2.1).2,(hp.out.coprime_iff_not_dvd.mpr (ha n)).symm⟩⟩,(bounds n).1⟩
  intro n hn
  let v : L := ⟨n,hn⟩
  exact ⟨a v,mem_image_of_mem a (mem_univ v),i v,Nat.le_log_of_pow_le hp.out.one_lt
    (bounds v).2,(eq v).trans (mul_comm _ _)⟩
variable {S A : Finset ℕ} {k : ℕ}
theorem mono (S A : Finset ℕ) : Monotone (sites S A) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [sites]
  exact subset_union_left
def depth (a : sites S A k) := Nat.find (show ∃ r, a.val ∈ sites S A r from ⟨k,a.property⟩)
def len (a : sites S A k) := k+1 - depth a
theorem depth_le (a : sites S A k) : depth a ≤ k := Nat.find_min' _ a.property
theorem len_pos (a : sites S A k) : 0 < len a := by
  have := depth_le a
  unfold len
  omega
theorem start (a : ℕ) (h : a ∈ S) (A : Finset ℕ) (k : ℕ) :
    ∃ b : sites S A k, b.val = a ∧ len b = k+1 := by
  have z : a ∈ sites S A 0 := h
  let b : sites S A k := ⟨a,mono S A (Nat.zero_le k) z⟩
  have l : depth b ≤ 0 := Nat.find_min' _ z
  exact ⟨b,rfl,by rw [len,Nat.eq_zero_of_le_zero l,Nat.sub_zero]⟩
theorem child (a : sites S A k) (p : 1 < len a) (d : ℕ) (hd : d ∈ A) :
    ∃ b : sites S A k, b.val = d*a.val ∧ len a ≤ len b + 1 := by
  have h : a.val ∈ sites S A (depth a) := Nat.find_spec (show ∃ r, a.val ∈ sites S A r from ⟨k,a.property⟩)
  have small : depth a + 1 ≤ k := by unfold len at p; omega
  have e : d*a.val ∈ sites S A (depth a + 1) := by
    rw [sites]
    exact mem_union_right _ (mem_biUnion.mpr ⟨a.val,h,mem_image.mpr ⟨d,hd,mul_comm _ _⟩⟩)
  let b : sites S A k := ⟨d*a.val,mono S A small e⟩
  have v : depth b ≤ depth a + 1 := Nat.find_min' _ e
  exact ⟨b,rfl,by unfold len; omega⟩
variable {K L : Type} [Field K] [CharZero K] [NormedField L] [NormedAlgebra ℚ_[l] L]
    {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {j : K →+* L} {m M : ℕ}

def blk (u : Index q G N) : Σ i, G i := ⟨u.val.1.1,u.val.2.1⟩
def activeBlocks (u : Fin m → Index q G N) := univ.image (blk ∘ u)

structure Parameters (l : ℕ) [Fact l.Prime] (j : K →+* L) [NormedAlgebra ℚ_[l] L]
    (G : I → Type) where
  v : (Σ i, G i) → ℕ
  w : (Σ i, G i) → ℕ
  raw : (Σ i, G i) → ℕ → ℕ → PowerSeries (II119.base l j)

structure Grid (t : Data l q I G) (j : K →+* L)
    (u : Fin m → Index q G N) (M J : ℕ) where
  par : Parameters l j G
  startSet : Finset ℕ
  small : startSet.card ≤ (univ.image (lab ∘ u)).card
  init : ∀ a ∈ startSet, valid l q a ∧ a ≤ M
  cover : ∀ i, ∃ a ∈ startSet, ∃ h ≤ Nat.log l M, lab (u i) = a*l^h
namespace Grid
variable {u : Fin m → Index q G N} {J : ℕ}
omit [CharZero K] in
theorem existsGrid (t : Data l q I G) (u : Fin m → Index q G N) (J : ℕ)
    (par : Parameters l j G) (bound : ∀ i, lab (u i) ≤ M) :
    ∃ g : Grid t j u M J, g.par = par := by
  obtain ⟨S,sm,h,c⟩ := seeds (l:=l) (q:=q) (univ.image (lab ∘ u)) M (by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact ⟨(u i).property.1,(u i).property.2,bound i⟩)
  exact ⟨⟨par,S,sm,h,fun i => c _ (mem_image_of_mem _ (mem_univ i))⟩,rfl⟩
variable (g : Grid t j u M J)
abbrev Sites (b : activeBlocks u) :=
  ↥(sites g.startSet (t.more b.val.1) (Nat.log l M))
abbrev Slot := Σ b : activeBlocks u, g.Sites b × Fin (J+1) ×
  Fin (g.par.v b.val+1) × Fin (g.par.w b.val+1)
def enum := (Fintype.equivFin g.Slot).symm
def lengths (i : Fin (Fintype.card g.Slot)) := len (g.enum i).2.1
omit hp [Field K] [CharZero K] in
theorem ok (b : activeBlocks u) (d : ℕ) (h : d ∈ t.more b.val.1) :
    valid l q d := by
  obtain ⟨a,c,_⟩ := (t.ok b.val.1).2.2.2.1 d h
  exact ⟨by omega,c⟩
omit [CharZero K] in
theorem validSite (b : activeBlocks u) (a : g.Sites b) : valid l q a.val :=
  (reach _ _ _ _ a.property M g.init (ok b)).1
def columns : Columns l j G where
  count := Fintype.card g.Slot
  block i := (g.enum i).1.val
  site i := (g.enum i).2.1.val
  order i := (g.enum i).2.2.1.val
  vpos i := (g.enum i).2.2.2.1.val
  wpos i := (g.enum i).2.2.2.2.val
  len := g.lengths
  pos i := (g.validSite _ (g.enum i).2.1).1
  raw := g.par.raw
  dim := Fintype.card (Σ i, Fin (g.lengths i))
  index := (Fintype.equivFin _).symm
omit [CharZero K] in
theorem layout (i : Fin g.columns.count) :
    valid l q (g.columns.site i) ∧ 0 < g.columns.len i ∧ ∃ k, g.columns.block i = blk (u k) := by
  obtain ⟨k,_,e⟩ := mem_image.mp (g.enum i).1.property
  exact ⟨g.validSite _ (g.enum i).2.1,len_pos _,k,e.symm⟩
omit [CharZero K] in
theorem covers (k : Fin m) : ∃ i, g.columns.block i = blk (u k) ∧
    ∃ h < g.columns.len i, lab (u k) = g.columns.site i * l^h := by
  obtain ⟨a,ha,h,le,eq⟩ := g.cover k
  let b : activeBlocks u := ⟨blk (u k),mem_image_of_mem (blk ∘ u) (mem_univ k)⟩
  obtain ⟨z,e,v⟩ := start a ha (t.more b.val.1) (Nat.log l M)
  let r : g.Slot := ⟨b,z,0,0,0⟩
  obtain ⟨a0,e0⟩ := g.enum.surjective r; refine ⟨a0,?_⟩
  simp only [columns,lengths]; rw [e0]
  exact ⟨rfl,h,by change h < len z; omega,by change lab (u k) = z.val*l^h; rw [e,eq]⟩
omit [CharZero K] in
theorem children (i : Fin g.columns.count) (p : 1 < g.columns.len i)
    (d : ℕ) (hd : d ∈ t.more (g.columns.block i).1) :
    ∃ a, g.columns.block a = g.columns.block i ∧ g.columns.site a = d * g.columns.site i ∧
      g.columns.order a = g.columns.order i ∧ g.columns.vpos a = g.columns.vpos i ∧
      g.columns.wpos a = g.columns.wpos i ∧ g.columns.len i ≤ g.columns.len a + 1 := by
  obtain ⟨z,e,v⟩ := child (g.enum i).2.1 p d hd
  let r : g.Slot := ⟨(g.enum i).1,z,(g.enum i).2.2⟩
  obtain ⟨a0,e0⟩ := g.enum.surjective r; refine ⟨a0,?_⟩
  simp only [columns,lengths]; rw [e0]
  exact ⟨rfl,e,rfl,rfl,rfl,v⟩
omit [CharZero K] in
theorem positive (hm : 0 < m) : 0 < g.columns.dim := by
  obtain ⟨i,_,h,hlt,_⟩ := g.covers ⟨0,hm⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨i,⟨h,hlt⟩⟩⟩
omit [CharZero K] in
theorem lengthBound (i : Fin g.columns.count) : g.columns.len i ≤ Nat.log l M + 1 :=
  Nat.sub_le _ _
def width (J : ℕ) (par : Parameters l j G) (b : Σ i, G i) :=
  (J+1)*((par.v b+1)*(par.w b+1))
def branches (t : Data l q I G) (b : Σ i, G i) := (t.more b.1).card

omit [CharZero K] in
theorem dimension (T : Finset (Σ i, G i)) (sub : activeBlocks u ⊆ T) :
    g.columns.dim ≤ (∑ b ∈ T, width J g.par b) * (univ.image (lab ∘ u)).card *
      (Nat.log l M + 1)^(T.sup (branches t)+1) := by
  let k := Nat.log l M + 1
  let r := (univ.image (lab ∘ u)).card
  let z := T.sup (branches t)
  have cnt (b : activeBlocks u) : Fintype.card (g.Sites b) ≤ r*k^z := by
    rw [Fintype.card_coe]
    have e := countSites _ _ (Nat.log l M) M g.init (ok (t:=t) b)
    exact e.trans (Nat.mul_le_mul g.small (Nat.pow_le_pow_right (Nat.succ_pos _)
      (le_sup (f:=branches t) (sub b.property))))
  have base : Fintype.card g.Slot ≤ (∑ b ∈ T, width J g.par b)*r*k^z := by
    rw [Fintype.card_sigma]
    calc
      _ ≤ ∑ b : activeBlocks u, width J g.par b.val * r * k^z := by
        apply sum_le_sum
        intro b _
        simp only [Fintype.card_prod,Fintype.card_fin]
        apply (Nat.mul_le_mul_right _ (cnt b)).trans
        unfold width
        exact le_of_eq (by ring)
      _ = (∑ b ∈ activeBlocks u, width J g.par b)*r*k^z := by
        rw [← sum_mul,← sum_mul]
        simp [Finset.sum_attach]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (sum_le_sum_of_subset_of_nonneg sub (by intros; omega)))
  change Fintype.card (Σ i, Fin (g.lengths i)) ≤ _ * r * k^(z+1)
  rw [Fintype.card_sigma,pow_succ,← mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right k base)
  simpa using (sum_le_sum (s:=univ) (f:=fun i => Fintype.card (Fin (g.lengths i)))
    (g:=fun _ => k) (fun i _ => by rw [Fintype.card_fin]; exact g.lengthBound i))
end Grid
variable {C Ω E : Type} [Field C] [Field Ω] [Field E] [Algebra (ZMod l) C]
    {u : Fin m → Index q G N} {J : ℕ}

structure Rows (g : Grid t j u M J) (Z : Fin m → PowerSeries K) where
  A : Matrix (Fin m) (Fin g.columns.dim) K
  support : ∀ k i, A k i ≠ 0 →
    g.columns.block (g.columns.index i).1 = blk (u k) ∧
    lab (u k) = g.columns.site (g.columns.index i).1 * l^(g.columns.index i).2.val
  onto : Function.Surjective A.mulVec
  evaluation : ∀ k, Z k = ∑ i, PowerSeries.C (A k i) *
    PowerSeries.expand (l^(g.columns.index i).2.val) (pow_ne_zero _ hp.out.ne_zero)
      (PowerSeries.map (II119.base l j).subtype (argument g.columns (g.columns.index i).1))

structure Geometry (g : Grid t j u M J) (w : World C Ω E) (δB : CostPoly) (D : ℕ) where
  sys : MapData C g.columns.dim
  delta : 2 ≤ sys.Δ
  system : II108.FiniteSystem q g.columns.dim sys.Δ (reduced C g.columns) sys.den sys.num
  scalar : Local21 t w → scalarGeneric g.columns w
  density : Local21 t w → dense (kernels g.columns w sys)
  translation : scalarGeneric g.columns w → kernels g.columns w sys ⊆ stabilizer g.columns w
  mapSize : Real.log sys.Δ ≤ cost δB (lab ∘ u) D M

def projected (T : Finset (Σ b : Block N, G b.1)) :=
  T.image (fun z => (⟨z.1.1,z.2⟩ : Σ i, G i))

def Need (t : Data l q I G) (w : World C Ω E) (j : K →+* L)
    (N : I → Set (K × K)) (F : ∀ b : Block N, G b.1 → Germ K) :=
  ∀ (T : Finset (Σ b : Block N, G b.1)) (J : ℕ),
    ∃ (par : Parameters l j G) (δB : CostPoly),
    ∀ (m D M : ℕ) (e : Fin m ↪ Window N G q T J),
    0 < m → 2 ≤ D → (∀ i, lab (e i).val ≤ M) →
    ∀ g : Grid t j (fun i => (e i).val) M J, g.par = par →
      Nonempty (Rows g (fun i => series F (e i).val)) ∧ Nonempty (Geometry g w δB D)

theorem plan {w : World C Ω E} {F : ∀ b : Block N, G b.1 → Germ K}
    (h : Need t w j N F) : Plan t w j N F := by
  intro T J
  obtain ⟨par,δB,all⟩ := h T J
  let B := projected T
  let b := ∑ x ∈ B, Grid.width J par x
  let c := B.sup (Grid.branches t) + 1
  refine ⟨boxPoly l b c,MvPolynomial.X 1 + MvPolynomial.X 2,δB,?_⟩
  intro m D M e hm hD hM
  let u := fun i => (e i).val
  have pos : 0 < M := lt_of_lt_of_le (u ⟨0,hm⟩).property.1 (hM _)
  obtain ⟨g,gp⟩ := Grid.existsGrid t u J par hM
  obtain ⟨⟨r⟩,⟨a⟩⟩ := all m D M e hm hD hM g gp
  have sub : activeBlocks u ⊆ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨tag (u i),(e i).property.1,rfl⟩
  have dim := g.dimension B sub
  rw [gp] at dim
  let k := Nat.log l M
  refine ⟨{ cols := g.columns, layout := g.layout, cover := g.covers, children := g.children
            positive := g.positive hm, sys := a.sys, delta := a.delta, d := l^k*D
            degree := hD.trans (Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos _))
            rows := r.A, support := r.support, pull := ghostPull g.columns r.A, formula := rfl
            faithful := faithful _ _ r.onto, agrees := agrees _ _ _ r.evaluation
            degreePull := degreePull _ _ k D g.lengthBound
            system := a.system, scalar := a.scalar, density := a.density, translation := a.translation
            size := ?_, testSize := ?_, mapSize := a.mapSize }⟩
  · exact (Nat.cast_le.mpr (Nat.add_le_add_right dim 1)).trans
      (boxBound l b c (lab ∘ u) pos)
  · simpa [II150.cost,k] using logPull (l:=l) (Nat.pow_log_le_self l pos.ne') hD
variable [CharP C l] [IsAlgClosed C] [Algebra K ℂ] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    [Algebra.IsAlgebraic (ZMod l) C] [IsAlgClosure ℚ_[l] L] [∀ i, Nonempty (G i)]
theorem main153 (t : Data l q I G) (w : World C Ω E) (N : I → Set (K × K))
    (j : K →+* L) (α : K) (mult : A1 C)
    (prop21 : 2 ≤ q → Nat.Coprime q l → tests C t → Local21 t w)
    (need : 2 ≤ q → Nat.Coprime q l → tests C t →
      (∀ i, ∀ x ∈ N i, ‖j x.1‖ = 1 ∧ ‖j x.2‖ < 1) →
      ∀ F : ∀ b : Block N, G b.1 → Germ K,
      (∀ b g, solves t b.1 b.2.val g (F b g)) → Need t w j N F) :
    Main t N C L j α := by
  exact II151.main151 t w N j α mult prop21 fun hq cop h nodes F sol =>
    plan (need hq cop h nodes F sol)
