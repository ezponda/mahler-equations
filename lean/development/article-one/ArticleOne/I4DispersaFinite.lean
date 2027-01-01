import ArticleOne.I4DispersaGood
import ArticleOne.I4DispersaCount
import ArticleOne.I4DispersaLift
noncomputable section
namespace I4Dispersa
open Finset
open Matrix
variable {R k J : Type} [CommRing R] [Field k] [Fintype J]

abbrev Contribution := ℕ × Multiset ℕ
def exponent (x : Contribution) := x.1 + x.2.sum

theorem finiteContact {N H c d g : ℕ} (A : Matrix (Fin (N+1)) J R)
    (red : R →+* k) (onto : Function.Surjective red)
    (emb : R →+* ℂ) (faith : Function.Injective emb)
    (hg : 1 ≤ g) (hc : g*(d+1) ≤ c)
    (expansion : ∀ v : J → k, v ≠ 0 →
      ∃ (G B : Finset Contribution) (w : Contribution → k),
      B.card < G.card ∧
      (∀ x ∈ G, x.2.Nodup ∧ x.1 ≤ H ∧ x.2.toFinset.card ≤ d ∧
        Good H c x.2.toFinset ∧ exponent x ≤ N ∧ w x ≠ 0) ∧
      (∀ x ∈ G, ∀ y ∈ G, ∀ a ∈ x.2.toFinset ∪ y.2.toFinset,
        ∀ b ∈ x.2.toFinset ∪ y.2.toFinset, b < a → a ≤ g*(a-b)) ∧
      ∀ i : Fin (N+1), ((A.map red) *ᵥ v) i =
        ∑ x ∈ G ∪ B, if exponent x = i.val then w x else 0)
    (v : J → ℂ) (hv : v ≠ 0) : ∃ i, ((A.map emb) *ᵥ v) i ≠ 0 := by
  refine liftContact A red onto emb faith ?_ v hv
  intro u hu
  obtain ⟨G,B,w,lt,gd,sep,eq⟩ := expansion u hu
  have inj : Set.InjOn exponent G := by
    intro x hx y hy he
    obtain ⟨dx,tx,sx,gx,_⟩ := gd x hx
    obtain ⟨dy,ty,sy,gy,_⟩ := gd y hy
    have sx' : x.2.toFinset.val = x.2 := Multiset.dedup_eq_self.mpr dx
    have sy' : y.2.toFinset.val = y.2 := Multiset.dedup_eq_self.mpr dy
    have ee : x.1 + ∑ a ∈ x.2.toFinset, a = y.1 + ∑ a ∈ y.2.toFinset, a := by
      simpa [Finset.sum,Multiset.dedup_eq_self.mpr dx,Multiset.dedup_eq_self.mpr dy,exponent] using he
    obtain ⟨sets,shifts⟩ := uniqueGood sx sy tx ty hg hc gx gy (sep x hx y hy) ee
    exact Prod.ext shifts (sx'.symm.trans ((congrArg Finset.val sets).trans sy'))
  obtain ⟨n,hn,ne⟩ := survives G B exponent w N lt inj
    (fun x hx => (gd x hx).2.2.2.2.1) (fun x hx => (gd x hx).2.2.2.2.2)
  refine ⟨⟨n,Nat.lt_succ_of_le hn⟩,?_⟩
  rw [eq]
  exact ne
end I4Dispersa
