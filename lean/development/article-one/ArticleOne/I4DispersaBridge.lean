import ArticleOne.I4DispersaPool
noncomputable section
namespace I4Dispersa
open Finset
open scoped Classical
open Matrix
variable {k ι R J : Type} [Field k] [CommRing R] [Fintype J] {N M H c d g : ℕ}

structure Pieces (v : Fin N → ι → k) (M H c d g : ℕ) where
  S : Finset Label
  D : ∀ l, Data ι k l
  nonempty : S.Nonempty
  fact : ∀ l ∈ S, (l.2.factorial : k) ≠ 0
  nz : ∀ l ∈ S, ∃ V, form (D l).a (D l).c V ≠ 0
  ok : Contribution → Prop
  bad : Label → Multiset ℕ → Fin N → Prop
  w : ℕ
  b : ℕ
  margin : ∀ l ∈ S, 2*w*l.2 < b
  cover : ∀ l ∈ S, ∀ m ∈ kept (D l).a (D l).c v, ¬ ok (l.1,m) →
    ∃ n : Fin N, n.val ∈ m ∧ bad l (m.erase n.val) n
  ratio : ∀ l ∈ S, ∀ r ∈ (kept (D l).a (D l).c v).biUnion deletions,
    ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 →
    b * (univ.filter fun n => L (v n) ≠ 0 ∧ bad l r n).card ≤
      w * (univ.filter fun n => L (v n) ≠ 0).card
  bounds : ∀ x ∈ S.biUnion (block v D), ok x → x.2.Nodup ∧ x.1 ≤ H ∧
    x.2.toFinset.card ≤ d ∧ Good H c x.2.toFinset ∧ exponent x ≤ M
  sep : ∀ x ∈ S.biUnion (block v D), ok x → ∀ y ∈ S.biUnion (block v D), ok y →
    ∀ a ∈ x.2.toFinset ∪ y.2.toFinset, ∀ b ∈ x.2.toFinset ∪ y.2.toFinset,
      b < a → a ≤ g*(a-b)

theorem productContact (A : Matrix (Fin (M+1)) J R)
    (red : R →+* k) (onto : Function.Surjective red)
    (emb : R →+* ℂ) (faith : Function.Injective emb)
    (hg : 1 ≤ g) (hc : g*(d+1) ≤ c) (v : Fin N → ι → k)
    (span : ∀ L : (ι → k) →ₗ[k] k, L ≠ 0 → ∃ n, L (v n) ≠ 0)
    (pieces : ∀ u : J → k, u ≠ 0 → ∃ P : Pieces v M H c d g, ∀ i : Fin (M+1),
      ((A.map red) *ᵥ u) i = (pool v P.D P.S).coeff i.val)
    (z : J → ℂ) (hz : z ≠ 0) : ∃ i, ((A.map emb) *ᵥ z) i ≠ 0 := by
  refine finiteContact (H := H) A red onto emb faith hg hc ?_ z hz
  intro u hu
  obtain ⟨P,eq⟩ := pieces u hu
  let T := P.S.biUnion (block v P.D)
  refine ⟨T.filter P.ok,T.filter (fun x => ¬ P.ok x),mass v P.D,?_,?_,?_,?_⟩
  · apply poolMajority v P.D P.S P.nonempty P.ok
    intro l hl
    obtain ⟨V,hV⟩ := P.nz l hl
    exact majority _ _ _ (P.fact l hl) span V hV (fun m => P.ok (l.1,m))
      (P.bad l) P.w P.b (P.margin l hl) (P.cover l hl) (P.ratio l hl)
  · intro x hx
    obtain ⟨ht,ok⟩ := mem_filter.mp hx
    obtain ⟨a,b,c,d,e⟩ := P.bounds x ht ok
    obtain ⟨l,_,hl⟩ := mem_biUnion.mp ht
    exact ⟨a,b,c,d,e,(key_block v P.D l x hl).2⟩
  · intro x hx y hy
    exact P.sep x (mem_filter.mp hx).1 (mem_filter.mp hx).2 y
      (mem_filter.mp hy).1 (mem_filter.mp hy).2
  · intro i
    rw [eq,poolCoeff v P.D P.S P.fact,filter_union_filter_not_eq]
end I4Dispersa
