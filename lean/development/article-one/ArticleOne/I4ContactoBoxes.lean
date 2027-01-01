import ArticleOne.I4ContactoAvailable
open Finset
open scoped Classical
namespace I4Contacto.Effective
noncomputable section
variable {ι : Type} [Fintype ι]

def value (D : ι → ℕ) (v : ι → ℤ) := ∑ i, v i*(D i:ℤ)

def box (D : ι → ℕ) (lo hi : ι → ℤ) :=
  (Fintype.piFinset fun i => Icc (lo i) (hi i)).image (value D)

def small (D N : ι → ℕ) := box D 0 (fun i => N i)
def wide (D N : ι → ℕ) := box D (fun i => -(N i:ℤ)) (fun i => 2*(N i:ℤ))

lemma boxMem {D : ι → ℕ} {l h : ι → ℤ} {z : ℤ} :
    z ∈ box D l h ↔ ∃ v, (∀ i, l i ≤ v i ∧ v i ≤ h i) ∧ value D v = z := by
  simp only [box,mem_image,Fintype.mem_piFinset,mem_Icc]

lemma triple {D N : ι → ℕ} {z t u : ℤ}
    (a : z ∈ small D N) (b : t ∈ small D N) (c : u ∈ small D N) :
    z-t+u ∈ wide D N := by
  obtain ⟨x,hx,rfl⟩ := boxMem.mp a
  obtain ⟨y,hy,rfl⟩ := boxMem.mp b
  obtain ⟨w,hw,rfl⟩ := boxMem.mp c
  apply boxMem.mpr
  refine ⟨fun i => x i-y i+w i,fun i => ?_,?_⟩
  · specialize hx i; specialize hy i; specialize hw i
    simp only [Pi.zero_apply] at *
    omega
  simp only [value,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]

lemma tripleCost (D N : ι → ℕ) :
    (wide D N).card ≤ 3^Fintype.card ι*(small D N).card := by
  let shift (b : ι → Fin 3) (i : ι) := ((b i:ℤ)-1)*N i
  let V := (univ : Finset (ι → Fin 3)) ×ˢ small D N
  have sub : wide D N ⊆ V.image (fun p => value D (shift p.1)+p.2) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := boxMem.mp hz
    have one (i : ι) : ∃ b : Fin 3, 0 ≤ v i-((b:ℤ)-1)*N i ∧ v i-((b:ℤ)-1)*N i ≤ N i := by
      specialize hv i
      by_cases h : v i < 0
      · exact ⟨0,by norm_num;omega⟩
      by_cases l : v i ≤ N i
      · exact ⟨1,by norm_num;omega⟩
      exact ⟨2,by norm_num;omega⟩
    choose b hb using one
    refine mem_image.mpr ⟨(b,value D (fun i => v i-shift b i)),mem_product.mpr
      ⟨mem_univ _,boxMem.mpr ⟨_,hb,rfl⟩⟩,?_⟩
    simp only [value,sub_mul,sum_sub_distrib,add_sub_cancel]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simp [V,Fintype.card_fun]
