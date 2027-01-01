import ArticleOne.I4DescensoMesh
import ArticleOne.I4DescensoWords
namespace I4Descenso
open ArticleI Finset Plan PowerSeries
open scoped Classical
noncomputable section

structure Columns (S : Alphabet) (I : Type) where
  f : I → ℕ
  order : I → ℕ
  psi : I → ℕ → ℕ → ℚ
  per : ∀ i s n, psi i s (n+f i) = psi i s n
  supported : ∀ i, (f i).primeFactors ⊆ S

variable {S : Alphabet} {I : Type} {J Q D : ℕ} {δ ρ m : ℝ}
namespace Mesh
abbrev Labels (S : Alphabet) (J D : ℕ) := Tag S J ⊕ (Fin D ⊕ Bool)
abbrev size (S : Alphabet) (J D : ℕ) := Fintype.card (Labels S J D)
abbrev boxes (S : Alphabet) (J : ℕ) := J^S.card + S.card
def enc (S : Alphabet) (J D : ℕ) := Fintype.equivFin (Labels S J D)
def tag (S : Alphabet) (J D : ℕ) : Tag S J ↪ Fin (size S J D) :=
  ⟨fun j => enc S J D (.inl j),fun _ _ h => Sum.inl.inj ((enc S J D).injective h)⟩
def copySlot (S : Alphabet) (J D : ℕ) : Fin D ↪ Fin (size S J D) :=
  ⟨fun j => enc S J D (.inr (.inl j)),fun _ _ h =>
    Sum.inl.inj (Sum.inr.inj ((enc S J D).injective h))⟩
def reserved (S : Alphabet) (J D : ℕ) (b : Bool) :=
  enc S J D (.inr (.inr b))

variable (M : Mesh S J Q δ ρ m)
def height (D : ℕ) (k : Fin (size S J D)) :=
  ((enc S J D).symm k).elim M.H (fun _ => 1)

theorem read (D : ℕ) (j : Tag S J) : M.height D (tag S J D j) = M.H j := by
  change ((enc S J D).symm (enc S J D (.inl j))).elim M.H _ = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem separate (t : Slots (size S J D)) (sub : t ⊆ univ.map (copySlot S J D)) :
    Disjoint (M.A.map (tag S J D)) t := by
  apply disjoint_left.mpr
  intro k hk ht
  obtain ⟨j,_,rfl⟩ := mem_map.mp hk
  obtain ⟨i,_,e⟩ := mem_map.mp (sub ht)
  have := (enc S J D).injective (show enc S J D (.inr (.inl i)) = enc S J D (.inl j) from e)
  contradiction

theorem fresh (t : Slots (size S J D)) (sub : t ⊆ univ.map (copySlot S J D)) (b : Bool) :
    reserved S J D b ∉ M.A.map (tag S J D) ∪ t := by
  intro h
  rcases mem_union.mp h with box|seed
  · obtain ⟨j,_,e⟩ := mem_map.mp box
    have := (enc S J D).injective (show enc S J D (.inl j) = enc S J D (.inr (.inr b)) from e)
    contradiction
  · obtain ⟨i,_,e⟩ := mem_map.mp (sub seed)
    have := Sum.inr.inj ((enc S J D).injective
      (show enc S J D (.inr (.inl i)) = enc S J D (.inr (.inr b)) from e))
    contradiction

variable (L : Columns S I) (t : Slots (size S J D))
  (sub : t ⊆ univ.map (copySlot S J D)) (v : Fin (size S J D) → I)

def raw (sub : t ⊆ univ.map (copySlot S J D)) (v : Fin (size S J D) → I) :
    Plan (size S J D) (boxes S J) D where
  boxes := M.A.map (tag S J D)
  seeds := t
  dis := M.separate t sub
  d := reserved S J D false
  h := reserved S J D true
  dh := fun e => (by decide : false ≠ true) (Sum.inr.inj (Sum.inr.inj ((enc S J D).injective e)))
  hd := M.fresh t sub false
  hh := M.fresh t sub true
  nb := by rw [card_map]; exact M.bound
  ns := (card_le_card sub).trans (by simp)
  H := M.height D
  f k := L.f (v k)
  order k := L.order (v k)
  psi k := L.psi (v k)
  periodicity := fun k _ => L.per (v k)
  owner k _ := k
  whereAt := fun _ _ _ => Or.inl rfl

def table (sub : t ⊆ univ.map (copySlot S J D)) (v : Fin (size S J D) → I) :
    (M.raw L t sub v).Labelled M.A M.H M.owner S Q δ ((Q:ℝ)^ρ) where
  tag := tag S J D
  inside := fun j h => mem_map_of_mem _ h
  height := fun j _ => M.read D j
  supported := fun k _ => L.supported (v k)
  spec := by
    intro r hp sm
    have z := M.spec r hp sm
    cases e : M.owner r <;> rw [e] at z <;> exact z

def pos (i : I) (s : ℕ) : Prop :=
  if L.f i = 0 then Q ≤ s^2 else
    match M.owner (L.f i*s) with
    | none => True
    | some j => Q ≤ M.H j ^ 2

def inputSeed (i : I) (s : ℕ) : PS :=
  if L.f i = 0 then monomial s (L.psi i s 1) else periodic s (L.order i) (L.psi i s)

def input (i : I) : PS := PowerSeries.mk fun n =>
  ∑ s ∈ allowed S n, coeff n (inputSeed L i s)

def plus (i : I) : PS := PowerSeries.mk fun n =>
  ∑ s ∈ (allowed S n).filter (M.pos L i), coeff n (inputSeed L i s)

theorem agree (sub : t ⊆ univ.map (copySlot S J D)) (v : Fin (size S J D) → I)
    (k : Fin (size S J D)) (hk : k ∈ t) :
    let a := (M.table L t sub v).bind
    a.series S k = input L (v k) ∧ a.positiveSeries S Q k = M.plus L (v k) := by
  intro a
  refine ⟨rfl,?_⟩
  have eq (n : ℕ) : a.choices S Q n true k = (allowed S n).filter (M.pos L (v k)) := by
    ext s
    simp only [choices,mem_filter,decide_eq_true_eq]
    apply and_congr_right
    intro h
    obtain ⟨sp,sm⟩ := (mem_filter.mp h).2
    have ne (j : Tag S J) : tag S J D j ≠ k := by
      obtain ⟨i,_,e⟩ := mem_map.mp (sub hk)
      intro bad
      have := (enc S J D).injective (show enc S J D (.inr (.inl i)) =
        enc S J D (.inl j) from e.trans bad.symm)
      contradiction
    simp only [a,Plan.positive,Labelled.bind,Labelled.pickBox,table,raw,hk,sp,sm,Mesh.pos]
    by_cases zero : L.f (v k) = 0
    · simp [zero]
    cases e : M.owner (L.f (v k)*s) with
    | none => simp [zero]
    | some j => simp [zero,ne j,M.read]
  unfold positiveSeries plus
  simp only [eq]
  rfl

theorem geometry {η C F : ℝ} {budget R : ℕ} (cat : Catalogue S budget R)
    (unif : Uniform Q ρ δ m η C F) (cp : 2 ≤ C) (base : Q.primeFactors ⊆ S)
    (deg : ((∏ q ∈ S, q^(R+1))*(budget+1) : ℕ) ≤ C)
    (ord : ∀ i, L.order i + 1 ≤ budget / D) (cond : ∀ i, (L.f i:ℝ) ≤ F)
    (u : ℕ) (up : 0 < u) (hu : (u:ℝ) ≤ 2*(Q:ℝ)^ρ)
    (sub : t ⊆ univ.map (copySlot S J D)) (v : Fin (size S J D) → I) :
    (M.table L t sub v).bind.Geometry cat Q u (widthAt η Q) (cutAt ρ Q) ρ C := by
  have q : 0 < Q := by exact_mod_cast (show (0:ℝ) < Q by linarith [unif.large])
  have high (j) (hj : j ∈ M.A.map (tag S J D)) : widthAt η Q < M.height D j := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    rw [M.read]
    exact unif.high _ (M.high i hi)
  refine (M.table L t sub v).geometry cat q up base
    (hu.trans (mul_le_mul_of_nonneg_right cp (by positivity))) unif.offset unif.gap unif.margin deg
    ?_ ?_ high ?_ unif.root unif.below (fun k _ => unif.size _ (cond (v k))) unif.spare
    (fun k _ => unif.outside _ (cond (v k))) (fun k _ => unif.reserve _ _ hu (cond (v k)))
  · change ∑ k ∈ t, (L.order (v k)+1) ≤ budget
    calc
      _ ≤ ∑ _k ∈ t, budget / D := sum_le_sum fun k _ => ord (v k)
      _ = t.card * (budget / D) := by simp
      _ ≤ D * (budget / D) := Nat.mul_le_mul_right _ (M.raw L t sub v).ns
      _ ≤ budget := Nat.mul_div_le _ _
  · intro j hj
    change j ∈ M.A.map (tag S J D) at hj
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
    change (M.height D (tag S J D i)).primeFactors ⊆ S
    rw [M.read]
    exact M.supported i hi
  · intro j hj small
    exact unif.small _ _ small ((Nat.cast_le.mpr
      (cat.good _ (Nat.zero_lt_of_lt (high _ hj))).2.1).trans deg)
end Mesh
end
end I4Descenso
