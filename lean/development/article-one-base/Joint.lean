import Exact.RegularExtractor
import Exact.SignedWindow
import Exact.Interpolation
import Exact.WindowEndpoint
import Exact.PairPeriods
import Exact.Rectangles
import Article.Scale
import Exact.Transfer
import Exact.Prefix
import Exact.ScaleChoice
import Exact.Inputs
import Exact.Short
import Exact.ContactBasis
import Exact.SingletonContact
import Exact.EdgeBand

/-! The boundary between finite separation and actual power series.
Each coefficient is tested after all coincident exponents have been collected. -/
noncomputable section
namespace ArticleI
open MvPolynomial Offset
variable {ι : Type}

inductive Restricted (E : List ℤ) : ℕ → MvPolynomial (Option ι) K → Prop where
  | base (d j : ℕ) (c : K) (hj : (j:ℤ) ∈ E) : Restricted E d (C c * X none ^ j)
  | step {P d} (h : Restricted E d P) (i : ι) : Restricted E (d+1) (P * X (some i))
  | add {P Q d} (h : Restricted E d P) (k : Restricted E d Q) : Restricted E d (P+Q)

def Truncated (support : ℕ → Prop) (H M s J : ℕ) (g : ι → Series) :=
  ∀ i n, n ≤ J*H → PowerSeries.coeff n (g i) ≠ 0 →
    0 < n ∧ ∃ t, support t ∧ H ≤ t*M^s ∧ t ∣ n

theorem hitsShift {E : List ℤ} {support : ℕ → Prop} {H M s J d : ℕ}
    {f τ : ι → Series} (tr : Truncated support H M s J (fun i => f i - τ i))
    {P : MvPolynomial (Option ι) K} (hp : Restricted E d P)
    (n : ℕ) (hn : n ≤ J*H) (nz : PowerSeries.coeff n (aeval (formalInputs f τ) P) ≠ 0) :
    ∃ x ∈ E, ∃ a : ℤ, SupportedShift support H M s J d a ∧ (n:ℤ) = x+a := by
  induction hp generalizing n with
  | base d j c hj =>
    rw [map_mul,map_pow,aeval_X,aeval_C,formalInputs] at nz
    change PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ j) ≠ 0 at nz
    rw [PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow] at nz
    have e : n = j := by by_contra he; simp [he] at nz
    exact ⟨j,hj,0,⟨[],by simp,by simp,by simp⟩,by omega⟩
  | @step P d h i ih =>
    rw [map_mul,aeval_X,formalInputs,PowerSeries.coeff_mul] at nz
    obtain ⟨⟨k,l⟩,hk,prod⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    have sum : k+l = n := Finset.mem_antidiagonal.mp hk
    obtain ⟨x,hx,a,⟨ns,len,ok,ea⟩,e⟩ := ih k (by omega) (left_ne_zero_of_mul prod)
    obtain ⟨pos,st⟩ := tr i l (by omega) (right_ne_zero_of_mul prod)
    refine ⟨x,hx,l+a,⟨l::ns,by simp [len],?_,?_⟩,by omega⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|u
      · exact ⟨pos,by omega,st⟩
      · exact ok _ u
    · simp [ea]
  | @add P Q d h k ih ik =>
    rw [map_add,map_add] at nz
    by_cases hz : PowerSeries.coeff n (aeval (formalInputs f τ) P) = 0
    · rw [hz,zero_add] at nz
      exact ik n hn nz
    · exact ih n hn hz

theorem seriesGap {E : List ℤ} {support : ℕ → Prop} {H M s J d : ℕ}
    {f τ : ι → Series} (tr : Truncated support H M s J (fun i => f i - τ i))
    {P : MvPolynomial (Option ι) K} (hp : Restricted E d P)
    (gap : ∀ x y a t, x ∈ E → y ∈ E → SupportedShift support H M s J d a →
      SupportedShift support H M s J d t → x+a ≠ y+t → M^2 < (y+t-(x+a)).natAbs) :
    SeparatedThrough (aeval (formalInputs f τ) P) (J*H) (M^2) := by
  intro i j h lt hi hj
  obtain ⟨x,hx,a,ha,e⟩ := hitsShift tr hp i (by omega) hi
  obtain ⟨y,hy,t,ht,g⟩ := hitsShift tr hp j lt hj
  have := gap x y a t hx hy ha ht (by omega)
  omega

/-- The arithmetic data are chosen after E. No separation or value
nonvanishing occurs in the hypotheses on their construction. -/
structure CollisionData (f τ : ι → Series) (α : K) (v : ι → K) (R : MvPolynomial ι K)
    (H M J d : ℕ) (E : List ℤ) where
  P : MvPolynomial (Option ι) K
  allowed : Restricted E d P
  nonzero : P ≠ 0
  V : MvPolynomial ι K
  Q : K
  hq : Q ≠ 0
  collision : C Q * bind₁ (specialInputs α v) P = R * V
  w : ℕ
  k : ℕ
  major : ℝ
  D : ℝ
  nonneg : 0 ≤ major
  dpos : 0 ≤ D
  order : w+M^2 ≤ J*H
  initial : ∀ i < w, PowerSeries.coeff i (aeval (formalInputs f τ) P) = 0
  lower : 1 ≤ ‖component (aeval (formalInputs f τ) P) w‖*D
  growth : ∀ i : ℕ, ‖component (aeval (formalInputs f τ) P) i‖ ≤ major*((i:ℝ)+1)^k
  room : major*((w:ℝ)+(M^2:ℕ)+2)^k * ‖embed α‖^(M^2+1) * tailConstant (embed α) k * D < 1

structure ScaleData (p q : ℕ) (f : ι → Series) (α : K) (R : MvPolynomial ι K) where
  C : ℕ
  H : ℕ
  M : ℕ
  s : ℕ
  J : ℕ
  d : ℕ
  B : ℕ
  m : ℕ
  hm : 0 < M
  hd : 0 < d
  hh : 0 < H
  support : ℕ → Prop
  cof : ∀ t, support t → ∃ i j c : ℕ, c ≤ C ∧ t = p^i*q^j*c
  rs : Article.Density.Sample
  scale : H*M^100 ≤ B
  floor : B < (H+1)*M^100
  powers : ∀ r ∈ rs, (∃ i : ℕ, r.P = p^i) ∧ (∃ j : ℕ, r.Q = q^j)
  band : ∀ r ∈ rs, B ≤ r.P*r.Q ∧ r.P*r.Q ≤ q*B
  apart : rs.Pairwise (fun r t => 2*r.P*q*C*M^(s+100) < t.P)
  ml : 0 < m
  log : 8*M^2 ≤ 2^m
  num : rs.length = size d m
  small : 210*rs.length ≤ M
  hc : 12000*d*J ≤ M
  ad : ∀ r ∈ rs, Admissible M (r.P*r.Q) (r.A*r.Q)
  τ : ι → Series
  v : ι → K
  pre : Values τ α (embed ∘ v)
  tr : Truncated support H M s J (fun i => f i - τ i)
  construct : ∀ E : List ℤ, (∀ x ∈ E, 0 ≤ x ∧ x ≤ H) → E.Nodup →
    H+1 ≤ 16*M^2*E.length → Nonempty (CollisionData f τ α v R H M J d E)

theorem witnessFromScale {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {f : ι → Series} {α : K} {R : MvPolynomial ι K} (a : ScaleData p q f α R) :
    Nonempty (Witness f α R) := by
  obtain ⟨E,sub,nd,sz,gap⟩ := scaleGap a.support hp hq a.hm a.hd a.hh a.cof a.rs a.scale
    a.floor a.powers a.band a.apart a.ml a.log a.num a.small a.hc a.ad
  obtain ⟨c⟩ := a.construct E sub nd sz
  exact ⟨⟨a.τ,a.v,a.pre,c.P,c.nonzero,c.V,c.Q,c.hq,c.collision,c.w,a.J*a.H,a.M^2,
    c.k,c.major,c.D,c.nonneg,c.dpos,c.order,c.initial,c.lower,c.growth,
    seriesGap a.tr c.allowed gap,c.room⟩⟩

def ScaleConstruction (p q : ℕ) (α : K) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn {p,q} (f i)) →
    LinearIndependent K (cl ∘ f) →
    ∀ R : MvPolynomial I K, R ≠ 0 → Nonempty (ScaleData p q f α R)

theorem fromScale {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {α : K} (ha : InDisc α)
    (h : ScaleConstruction p q α) : IndependentAt {p,q} α := by
  apply independentOfAuxiliaries ha
  intro I _ f hf li R ne
  obtain ⟨a⟩ := h I f hf li R ne
  exact witnessFromScale hp hq a

theorem prescribedOfScale
    (h : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ α, InDisc α → ScaleConstruction p q α) :
    TwoPrimes :=
  fun p q hp hq ne α ha => specialize ha (fromScale hp.pos hq.pos ha (h p q hp hq ne α ha))

theorem pairFromScale (h : ScaleConstruction 2 3 (2/3)) : PascalPair :=
  pascalPairOf (fromScale (by decide : 0 < 2) (by decide : 0 < 3) twoThirds h)

theorem rectanglesFromScale (h : ∀ α, InDisc α → ScaleConstruction 2 3 α) :
    PascalRectangles := pascalRectanglesOf fun α ha =>
  fromScale (by decide : 0 < 2) (by decide : 0 < 3) ha (h α ha)

/- Independent obligations for the bounded-cofactor case. The angle
construction is uniform in the functions. The prefix is chosen once
before the degrees and scales. -/
structure AngleSample (p q d J s M H : ℕ) where
  B : ℕ
  m : ℕ
  rs : Article.Density.Sample
  scale : H*M^100 ≤ B
  floor : B < (H+1)*M^100
  powers : ∀ r ∈ rs, (∃ i : ℕ, r.P = p^i) ∧ (∃ j : ℕ, r.Q = q^j)
  band : ∀ r ∈ rs, B ≤ r.P*r.Q ∧ r.P*r.Q ≤ q*B
  apart : rs.Pairwise (fun r t => 2*r.P*q*1*M^(s+100) < t.P)
  ml : 0 < m
  log : 8*M^2 ≤ 2^m
  num : rs.length = size d m
  small : 210*rs.length ≤ M
  hc : 12000*d*J ≤ M
  ad : ∀ r ∈ rs, Admissible M (r.P*r.Q) (r.A*r.Q)

def CommonAngles (p q : ℕ) :=
  ∀ d J s : ℕ, 0 < d → 1 < J → ∀ N : ℕ,
    ∃ M H : ℕ, N < M ∧ 2^M ≤ H ∧ H ≤ 4^M ∧ Nonempty (AngleSample p q d J s M H)

def prefixes {S : Alphabet} {f : ι → Series} (hs : PrimeSet S)
    (a : ∀ i, PrefixData S (f i)) (H M s : ℕ) : ι → Series :=
  fun i => prefixAt hs (a i) H (M^s)

theorem truncatedPrefixes {S : Alphabet} {f : ι → Series} (hs : PrimeSet S)
    (hf : ∀ i, SolutionOn S (f i)) (a : ∀ i, PrefixData S (f i)) (H M s J : ℕ) (hm : 0 < M) :
    Truncated (Smooth S) H M s J (fun i => f i - prefixes hs a H M s i) :=
  fun i n _ ne => prefixTail hs (hf i).2.1 (a i).Q (a i).U (a i).inv H (pow_pos hm s) n ne

def ArithmeticInput (p q : ℕ) (α : K) :=
  ∀ (I : Type) [Fintype I] (f : I → Series), (∀ i, SolutionOn {p,q} (f i)) →
    LinearIndependent K (cl ∘ f) →
    ∀ R : MvPolynomial I K, R ≠ 0 → ∀ (hs : PrimeSet {p,q}) (a : ∀ i, PrefixData {p,q} (f i)),
    ∃ d J s N : ℕ, 0 < d ∧ 1 < J ∧ ∀ M H : ℕ, N < M → 2^M ≤ H → H ≤ 4^M →
    ∀ v : I → K, Values (prefixes hs a H M s) α (embed ∘ v) →
    ∀ E : List ℤ, (∀ x ∈ E, 0 ≤ x ∧ x ≤ H) → E.Nodup →
    H+1 ≤ 16*M^2*E.length →
      Nonempty (CollisionData f (prefixes hs a H M s) α v R H M J d E)

theorem buildScale {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    {α : K} (ha : InDisc α) (geo : CommonAngles p q) (arith : ArithmeticInput p q α) :
    ScaleConstruction p q α := by
  intro I _ f hf li R hr
  have hs : PrimeSet {p,q} := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  let a := fun i => Classical.choice (preparePrefix (hf i))
  obtain ⟨d,J,s,N,hd,hj,ready⟩ := arith I f hf li R hr hs a
  obtain ⟨M,H,large,lo,hi,⟨g⟩⟩ := geo d J s hd hj N
  have hm : 0 < M := by omega
  choose v hv using fun i => prefixValue hs (a i) H (M^s) ha
  have val : Values (prefixes hs a H M s) α (embed ∘ v) := hv
  refine ⟨⟨1,H,M,s,J,d,g.B,g.m,hm,hd,lt_of_lt_of_le (by positivity) lo,Smooth {p,q},?_,
    g.rs,g.scale,g.floor,g.powers,g.band,g.apart,g.ml,g.log,g.num,g.small,g.hc,g.ad,
    prefixes hs a H M s,v,val,truncatedPrefixes hs hf a H M s J hm,ready M H large lo hi v val⟩⟩
  intro t ht
  obtain ⟨i,j,e⟩ := smoothPair ne ht
  exact ⟨i,j,1,le_rfl,by rw [mul_one,e]⟩

theorem prescribedReduction
    (geo : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → CommonAngles p q)
    (arith : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ α, InDisc α → ArithmeticInput p q α) :
    TwoPrimes :=
  prescribedOfScale fun p q hp hq ne α ha =>
    buildScale hp hq ne ha (geo p q hp hq ne) (arith p q hp hq ne α ha)

theorem pascalReduction (geo : CommonAngles 2 3) (arith : ArithmeticInput 2 3 (2/3)) :
    PascalPair :=
  pairFromScale (buildScale (by decide) (by decide) (by decide) twoThirds geo arith)

def trialRow (r : Trial) : Article.Phases.Row :=
  ⟨r.P,r.Q,r.A,r.C,0,fun _ => false,r.bezout⟩

theorem commonAngles {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q) :
    CommonAngles p q := by
  intro d J s _ _ N
  let F := 16*(1000*d)*(8*(1000*d))
  obtain ⟨M,H,L,m,rs,hn,lo,hi,scale,fl,ml,log,num,sm,ok,apart⟩ :=
    commonTrialScale hp hq ne F s (N+12000*d*J)
  have length : (rs.map trialRow).length = size d m := by
    rw [List.length_map,num,size,width]
    unfold F
    ring
  refine ⟨M,H,by omega,lo,hi,⟨⟨L,m,rs.map trialRow,scale,fl,?_,?_,?_,ml,log,length,
    by simpa using sm,by omega,?_⟩⟩⟩
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,b⟩ := (ok _ ht).1
    exact ⟨b.1,b.2.1⟩
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,b⟩ := (ok _ ht).1
    exact b.2.2.2.2
  · rw [List.pairwise_map]
    simpa only [trialRow,mul_one] using apart
  · intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    exact (ok _ ht).2

theorem smoothSeparation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (d J s : ℕ) (hd : 0 < d) (hj : 1 < J) (N : ℕ) :
    ∃ (M H : ℕ) (E : List ℤ), N < M ∧ 2^M ≤ H ∧ H ≤ 4^M ∧
      (∀ x ∈ E, 0 ≤ x ∧ x ≤ H) ∧ E.Nodup ∧ H+1 ≤ 16*M^2*E.length ∧
      ∀ x y a t, x ∈ E → y ∈ E → SupportedShift (Smooth {p,q}) H M s J d a →
        SupportedShift (Smooth {p,q}) H M s J d t →
        x+a ≠ y+t → M^2 < (y+t-(x+a)).natAbs := by
  obtain ⟨M,H,hn,lo,hi,⟨g⟩⟩ := commonAngles hp hq ne d J s hd hj N
  have cof : ∀ t, Smooth {p,q} t → ∃ i j c : ℕ, c ≤ 1 ∧ t = p^i*q^j*c := by
    intro t ht
    obtain ⟨i,j,e⟩ := smoothPair ne ht
    exact ⟨i,j,1,le_rfl,by rw [mul_one,e]⟩
  obtain ⟨E,k⟩ := scaleGap _ hp.pos hq.pos (by omega : 0 < M) hd
    (lt_of_lt_of_le (by positivity) lo) cof g.rs g.scale g.floor g.powers g.band g.apart
    g.ml g.log g.num g.small g.hc g.ad
  exact ⟨M,H,E,hn,lo,hi,k⟩

theorem prescribedOfArithmetic
    (arith : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ α, InDisc α → ArithmeticInput p q α) :
    TwoPrimes :=
  prescribedReduction (fun _ _ hp hq ne => commonAngles hp hq ne) arith

theorem pascalOfArithmetic (arith : ArithmeticInput 2 3 (2/3)) : PascalPair :=
  pascalReduction (commonAngles (by decide) (by decide) (by decide)) arith

theorem offerRestricted {P : MvPolynomial (Option ι) K} {d L m : ℕ} {E : List ℤ}
    (ne : P ≠ 0) (o : Offer E L m d P) : Restricted E d P := by
  classical
  obtain ⟨l,_,F,h,rfl⟩ := o
  have lift {e : ℕ} {Q : MvPolynomial (Option ι) K} (v : SmallTerm E L e Q) : Restricted E e Q := by
    induction v with
    | start d j c hj _ => exact .base d j c hj
    | step _ i ih => exact .step ih i
  have one (i : Fin l) := lift (h i)
  suffices ∀ t : Finset (Fin l), (∑ i ∈ t, F i) ≠ 0 → Restricted E d (∑ i ∈ t, F i)
    from this _ ne
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    intro _
    by_cases hz : ∑ i ∈ t, F i = 0
    · rw [hz,add_zero];exact one i
    exact .add (one i) (ih hz)

theorem arithmeticOfInputs {p q : ℕ} {α : K} (ha : InDisc α)
    (ord : TruncatedOrder {p,q}) (short : ShortRelation {p,q} α) :
    ArithmeticInput p q α := by
  intro I _ f hf li R hr hs a
  obtain ⟨s,k,wt⟩ := familyGrowth hs hf a
  obtain ⟨B,hb,estimate⟩ := weightEstimates s
  obtain ⟨b,pos,bit⟩ := bitBudget hb (norm_nonneg _) ha.2
  obtain ⟨d,c,N,hd,make⟩ := short I f hf R hr hs a b pos
  obtain ⟨J,T,hj,find⟩ := ord I f hf li hs a d
  obtain ⟨U,compare⟩ := costDominance hb estimate ha.2 pos bit J (d*(k+1)) c
  refine ⟨d,J,5,N+T+U,hd,hj,?_⟩
  intro M H hm lo hi v values E range nd size
  obtain ⟨P,ne,offer,V,eq⟩ := make M H (by omega) lo hi v values E range nd size
  obtain ⟨w,le,nz⟩ := find M H (by omega) lo hi E range _ _ P ne offer
  obtain ⟨i,iw,zero,first,_⟩ := earliest (le_refl w) nz
  have cap : i+M^2 ≤ J*H := by omega
  have h := offerCost (f:=f) (τ:=cutList hs a H M) (wt H (M^5) (pow_pos (by omega) _)) offer
  obtain ⟨r,A,D,pa,pd,lower,grow,room⟩ := compare M H i (by omega) hi cap _ h first
  exact ⟨⟨P,offerRestricted ne offer,ne,V,1,one_ne_zero,by rw [map_one,one_mul,eq],
    i,r,A,D,pa,pd,cap,zero,lower,grow,room⟩⟩

theorem prescribedOfInputs
    (ord : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → TruncatedOrder {p,q})
    (short : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ α, InDisc α → ShortRelation {p,q} α) :
    TwoPrimes :=
  prescribedOfArithmetic fun p q hp hq ne α ha =>
    arithmeticOfInputs ha (ord p q hp hq ne) (short p q hp hq ne α ha)

theorem pascalOfInputs (ord : TruncatedOrder {2,3}) (short : ShortRelation {2,3} (2/3)) :
    PascalPair := pascalOfArithmetic (arithmeticOfInputs twoThirds ord short)

theorem independentOfContact {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ne : p ≠ q)
    (ord : OrderOfContact {p,q}) {α : K} (ha : InDisc α) : IndependentAt {p,q} α :=
  fromScale hp.pos hq.pos ha (buildScale hp hq ne ha (commonAngles hp hq ne)
    (arithmeticOfInputs ha (truncatedOfOrder hp hq ne ord) (shortRelation hp hq ne ha)))

theorem prescribedOfContact
    (ord : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → OrderOfContact {p,q}) : TwoPrimes :=
  fun p q hp hq ne _ ha => specialize ha (independentOfContact hp hq ne (ord p q hp hq ne) ha)

theorem pascalOfContact (ord : OrderOfContact {2,3}) : PascalPair ∧ PascalRectangles :=
  ⟨pascalPairOf (independentOfContact (by decide) (by decide) (by decide) ord twoThirds),
   pascalRectanglesOf fun _ ha =>
     independentOfContact (by decide) (by decide) (by decide) ord ha⟩

/-- The only remaining input to the prescribed pair branch concerns
fixed classes. The smaller alphabet consists of a single prime. -/
theorem prescribedOfFixed
    (first : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → FixedContact {p,q} p)
    (last : ∀ q : ℕ, q.Prime → FixedContact {q} q) : TwoPrimes :=
  prescribedOfContact fun p q hp hq ne => pairOrder hp hq ne (first p q hp hq ne) (last q hq)

theorem pascalOfFixed (first : FixedContact {2,3} 2) (last : FixedContact {3} 3) :
    PascalPair ∧ PascalRectangles :=
  pascalOfContact (pairOrder (by decide) (by decide) (by decide) first last)

theorem prescribedOfPair
    (first : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → FixedContact {p,q} p) :
    TwoPrimes :=
  prescribedOfFixed first (fun _ hp => singletonFixed hp)

theorem pascalOfPair (first : FixedContact {2,3} 2) : PascalPair ∧ PascalRectangles :=
  pascalOfFixed first (singletonFixed (by decide))

theorem prescribedOfSlopes
    (hs : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → slopeDecomposition p q) :
    TwoPrimes :=
  prescribedOfPair fun p q hp hq ne => fixedReduction hp hq (hs p q hp hq ne)

theorem pascalOfSlopes (hs : slopeDecomposition 2 3) : PascalPair ∧ PascalRectangles :=
  pascalOfPair (fixedReduction (by decide) (by decide) hs)

theorem prescribedOfPeriods
    (hs : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → periodDecomposition p q) :
    TwoPrimes :=
  prescribedOfPair fun p q hp hq ne => fixedFromPeriod hp hq (hs p q hp hq ne)

theorem pascalOfPeriods (hs : periodDecomposition 2 3) : PascalPair ∧ PascalRectangles :=
  pascalOfPair (fixedFromPeriod (by decide) (by decide) hs)

theorem prescribed : TwoPrimes := prescribedOfPeriods pairPeriods

theorem pascalValues : PascalPair ∧ PascalRectangles :=
  pascalOfPeriods (pairPeriods 2 3 (by decide) (by decide) (by decide))

theorem pascalPair : PascalPair := pascalValues.1
theorem pascalRectangles : PascalRectangles := pascalValues.2

theorem reciprocalSmall (S : Alphabet) (hs : PrimeSet S) (size : S.card ≤ 2)
    (b : ℕ) (hb : 2 ≤ b) : AtPoint S (1/(b:K)) :=
  smallAlphabet prescribed S hs size _ (reciprocalDisc hb)

theorem reciprocalOfWindows (ray : rayInput) (build : windowConstruction) :
    Reciprocal := reciprocalReduction prescribed ray build

theorem theoremAOfWindows (ray : rayInput) (build : windowConstruction) :
    TheoremA := ⟨prescribed,reciprocalOfWindows ray build⟩
end ArticleI
