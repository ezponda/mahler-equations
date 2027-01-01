import Core.Labels153
import Core.Euler154
import Core.CRT154
noncomputable section
namespace II154
open II105 II106 II107 II108 II150 II151 II153 Finset
open scoped Classical
variable {K L : Type} [Field K] [CharZero K] [NormedField L]
    {l q m M J v w : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}

abbrev Box (J v w : ℕ) := Fin (J+1) × Fin v × Fin w
def key (z : Index q G N) := (blk z,lab z)
def coord (z : Box J v w) := (z.1.val,z.2.1.val,z.2.2.val)
def idAt (g : Grid t j u M J) (i : Fin g.columns.dim) :=
  let p := (g.columns.index i).1
  ((g.columns.block p,g.columns.site p * l^(g.columns.index i).2.val),
    (g.columns.order p,g.columns.vpos p,g.columns.wpos p))
omit [CharZero K] in
theorem hit (g : Grid t j u M J) (V : ∀ b, g.par.v b+1 = v) (W : ∀ b, g.par.w b+1 = w)
    (k : Fin m) (z : Box J v w) :
    ∃ i, idAt g i = (key (u k),coord z) := by
  obtain ⟨a,ha,h,le,eq⟩ := g.cover k
  let b : activeBlocks u := ⟨blk (u k),mem_image_of_mem (blk ∘ u) (mem_univ k)⟩
  obtain ⟨p,e,d⟩ := start a ha (t.more b.val.1) (Nat.log l M)
  let r : g.Slot := ⟨b,p,z.1,⟨z.2.1.val,by rw [V]; exact z.2.1.isLt⟩,
    ⟨z.2.2.val,by rw [W]; exact z.2.2.isLt⟩⟩
  obtain ⟨i,hi⟩ := g.enum.surjective r
  have length : h < g.columns.len i := by
    simp only [Grid.columns,Grid.lengths]
    rw [hi]
    change h < len p
    omega
  obtain ⟨x,hx⟩ := g.columns.index.surjective ⟨i,⟨h,length⟩⟩
  refine ⟨x,?_⟩
  unfold idAt
  rw [hx]
  simp only [Grid.columns,key,coord]
  rw [hi]
  simp [r,b,e,eq]

def mat {D B : Type} [Fintype B] (pin : Fin m → B → D) (A : Fin m → B → K) :
    Matrix (Fin m) D K := Matrix.of fun k i => ∑ z, if pin k z = i then A k z else 0
omit [CharZero K] in
theorem contract {D B R : Type} [Fintype D] [Fintype B] [CommRing R]
    (map : K →+* R) (pin : Fin m → B → D) (A : Fin m → B → K) (y : D → R) (k : Fin m) :
    ∑ i, map (mat pin A k i) * y i = ∑ z, map (A k z) * y (pin k z) := by
  simp only [mat,Matrix.of_apply,map_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single (pin k z)]
  · simp
  · intro i _ ne
    simp [Ne.symm ne]
  · simp
omit [CharZero K] in
theorem onto {D B R : Type} [Fintype D] [Fintype B] (key : Fin m → R) (pin : Fin m → B → D)
    (A : Fin m → B → K) (address : D → R × B) (ok : ∀ k z, address (pin k z) = (key k,z))
    (dual : ∀ k, ∃ d : B → K, ∀ i, key i = key k → (∑ z, A i z * d z) = if i = k then 1 else 0) :
    Function.Surjective (mat pin A).mulVec := by
  choose d hd using dual
  intro y
  let x (k : Fin m) (a : D) := if (address a).1 = key k then d k (address a).2 else 0
  refine ⟨fun a => ∑ k, x k a * y k,?_⟩
  funext i
  simp only [Matrix.mulVec,dotProduct,mul_sum,← mul_assoc]
  rw [sum_comm,sum_eq_single i]
  · have e := contract (RingHom.id K) pin A (x i) i
    simp only [RingHom.id_apply] at e
    rw [← sum_mul,e]
    simp [x,ok,hd i i rfl]
  · intro k _ hki
    have e := contract (RingHom.id K) pin A (x k) i
    simp only [RingHom.id_apply] at e
    rw [← sum_mul,e]
    by_cases h : key i = key k
    · simp [x,ok,h,hd k i h,hki.symm]
    · simp [x,ok,h]
  · simp
