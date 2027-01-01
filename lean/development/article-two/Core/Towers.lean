import Core.Rank
noncomputable section
namespace II108
open II105 II106 II107 Finset
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {l q : ℕ} [Fact l.Prime]
    {I : Type} {G : I → Type} {t : Data l q I G} {N : I → Set (K × K)}
    {α : K} {H : ℕ}

def children (k : ℕ) (z : Good t N α H) : Finset (Good t N α H) :=
  (row t N α (H+k) z.val).2.support.attach.image fun u =>
    ⟨u.val,by
      have eq : u.val.val.1 = z.val.val.1 := by
        by_contra he
        exact Finsupp.mem_support_iff.mp u.property (rowOff t α _ _ _ he)
      rw [eq]; exact z.property⟩

theorem child (k : ℕ) (z u : Good t N α H) :
    u ∈ children k z ↔ (row t N α (H+k) z.val).2 u.val ≠ 0 := by
  rw [children,mem_image]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact Finsupp.mem_support_iff.mp x.property
  · intro hn
    exact ⟨⟨u.val,Finsupp.mem_support_iff.mpr hn⟩,mem_attach _ _,rfl⟩

def levels (s : Finset (Good t N α H)) : ℕ → Finset (Good t N α H)
  | 0 => s
  | k+1 => (levels s k).biUnion (children k)

def enum {A : Type} (s : Finset A) : Fin s.card ↪ A :=
  s.equivFin.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
theorem enum_mem {A : Type} (s : Finset A) (i) : enum s i ∈ s := (s.equivFin.symm i).property
theorem enum_hit {A : Type} {s : Finset A} {a : A} (ha : a ∈ s) : ∃ i, enum s i = a :=
  ⟨s.equivFin ⟨a,ha⟩,congrArg Subtype.val (s.equivFin.symm_apply_apply ⟨a,ha⟩)⟩

variable (s : Finset (Good t N α H))
abbrev idx (k : ℕ) := enum (levels s k)
theorem cover (k) (i) (u : Index q G N)
    (hu : (row t N α (H+k) (idx s k i).val).2 u ≠ 0) :
    ∃ j, (idx s (k+1) j).val = u := by
  have he : u.val.1 = (idx s k i).val.val.1 := by
    by_contra hn
    exact hu (rowOff t α _ _ _ hn)
  let v : Good t N α H := ⟨u,by rw [he];exact (idx s k i).property⟩
  have hv : v ∈ levels s (k+1) := mem_biUnion.mpr
    ⟨idx s k i,enum_mem _ _,(child k _ v).mpr hu⟩
  obtain ⟨j,hj⟩ := enum_hit hv
  exact ⟨j,congrArg (fun w : Good t N α H => w.val) hj⟩

def tower (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l) :
    Tower K (Good t N α H) where
  size k := (levels s k).card
  index := idx s
  constants k i := (row t N α (H+k) (idx s k i).val).1
  matrix k := Matrix.of fun i j => (row t N α (H+k) (idx s k i).val).2 (idx s (k+1) j).val
  rank_eq k := fullRank t act hq hl k _ _ _ _ (cover s k)

variable (act : active t N) (hq : 2 ≤ q) (hl : Nat.Coprime q l)
theorem initial : Set.range ((tower s act hq hl).index 0) = ↑s := by
  ext a
  exact ⟨by rintro ⟨i,rfl⟩;exact enum_mem s i,fun h => enum_hit h⟩

variable [Algebra K ℂ]
theorem step (F : ∀ b : Block N, G b.1 → Germ K)
    (sol : ∀ b g, solves t b.1 b.2.val g (F b g)) (hz : ‖algebraMap K ℂ α‖ < 1) :
    (tower s act hq hl).Step (fun k u => valAt N α F k u.val) H := by
  intro k i
  let R := row t N α (H+k) (idx s k i).val
  let V := valAt (q := q) N α F (H+k+1)
  let e := fun j => (idx s (k+1) j).val
  have ei : Function.Injective e := fun _ _ he => (idx s (k+1)).injective (Subtype.ext he)
  change valAt N α F (H+k) (idx s k i).val =
    algebraMap K ℂ R.1 + ∑ j, algebraMap K ℂ (R.2 (e j)) * valAt N α F (H+(k+1)) (e j)
  rw [rowIdentity t N α F sol hq hl hz]
  change rowValue R V = _
  unfold rowValue Finsupp.sum
  congr 1
  let f := fun u => algebraMap K ℂ (R.2 u) * V u
  change (∑ u ∈ R.2.support, f u) = ∑ j, f (e j)
  rw [← Finset.sum_image ei.injOn]
  apply Finset.sum_subset
  · intro u hu
    obtain ⟨j,hj⟩ := cover s k i u (Finsupp.mem_support_iff.mp hu)
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  · intro u _ hu
    simp [f,Finsupp.notMem_support_iff.mp hu]
