import Core.Return168
import Core.Count168
noncomputable section
namespace II169
open II150 II151 II153 II164 MvPolynomial
variable {K L : Type} [Field K] [NormedField L]
    {l : ℕ} [hp : Fact l.Prime] [NormedAlgebra ℚ_[l] L]
    {j : K →+* L} {I : Type} {G : I → Type}
    {Ω : Type} [Field Ω] (s : Columns l j G)

abbrev GW (s : Columns l j G) (Ω : Type) [Field Ω] := ∀ i, TruncatedWittVector l (s.len i) Ω

def enc (x : Fin s.dim → Ω) : GW s Ω := fun i => WittVector.truncate (s.len i) (vec s x i)
def dec (x : GW s Ω) : Fin s.dim → Ω := II107.coord x ∘ s.index

theorem dec_enc (x : Fin s.dim → Ω) : dec s (enc s x) = x := by
  funext a
  simp only [dec,Function.comp_apply,II107.coord,enc,WittVector.coeff_truncate,vec,WittVector.coeff_mk,
    dite_eq_left (s.index a).2.isLt]
  exact congrArg x (s.index.symm_apply_apply a)

theorem enc_dec (x : GW s Ω) : enc s (dec s x) = x := by
  funext i
  apply TruncatedWittVector.ext
  intro a
  simp only [enc,WittVector.coeff_truncate,vec,WittVector.coeff_mk,dite_eq_left a.isLt,
    dec,Function.comp_apply,Equiv.apply_symm_apply]
  rfl

theorem dec_add (x y : GW s Ω) : dec s (x+y) = plus s (dec s x) (dec s y) := by
  conv => lhs; rw [← enc_dec s x,← enc_dec s y]
  funext a
  change TruncatedWittVector.coeff (s.index a).2
    (WittVector.truncate _ (vec s (dec s x) (s.index a).1) +
     WittVector.truncate _ (vec s (dec s y) (s.index a).1)) = _
  rw [← map_add,WittVector.coeff_truncate]; rfl

theorem enc_add (x y : Fin s.dim → Ω) : enc s (plus s x y) = enc s x + enc s y := by
  have H := dec_add s (enc s x) (enc s y)
  rw [dec_enc,dec_enc] at H
  rw [← H,enc_dec]

theorem dec_zero : dec s (0 : GW s Ω) = 0 := by
  funext a
  exact TruncatedWittVector.coeff_zero l _ Ω (s.index a).2

theorem enc_zero : enc s (0 : Fin s.dim → Ω) = 0 := by
  rw [← dec_zero s,enc_dec]

def first : GW s Ω →+ (Fin s.count → Ω) :=
  AddMonoidHom.mk' (fun x i => (vec s (dec s x) i).coeff 0) (by
    intro x y
    funext i
    rw [dec_add,Pi.add_apply]
    by_cases h : 0 < s.len i
    · have eq (z : Fin s.dim → Ω) : (vec s z i).coeff 0 = z (s.index.symm ⟨i,⟨0,h⟩⟩) := by
        simp [vec,h]
      rw [eq,plus,Equiv.apply_symm_apply,WittVector.add_coeff_zero]
    · simp [vec,h])

theorem subgroupDense [IsAlgClosed Ω] [CharP Ω l] (pos : ∀ i, 0 < s.len i)
    (H : AddSubgroup (GW s Ω))
    (dense : ∀ P : MvPolynomial (Fin s.count) Ω,
      (∀ x ∈ H, eval (first s x) P = 0) → P = 0) :
    II150.dense (dec s '' (H : Set (GW s Ω))) := by
  refine layers s pos (dec s '' (H : Set (GW s Ω))) ⟨0,H.zero_mem,dec_zero s⟩ ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ⟨x+y,H.add_mem hx hy,dec_add s x y⟩
  · exact fun P h => dense P fun x hx => h _ ⟨x,hx,rfl⟩

open II105 II106 II108 II154 II155 II156 II157 II159 II161 II162
variable [CharZero K] {q m M J : ℕ} {N : I → Set (K × K)}
    {t : Data l q I G} {u : Fin m → Index q G N}
    {T : Tags N G} {d : Pair l j T J} {C : Type} [Field C] [Algebra (ZMod l) C]
    (g : Grid t j u M J) (a : Model t d) (gp : g.par = a.par)
    (r : LocalRows C g.columns.dim) (rep : Represents g a gp r)
    (w : Setup C q) [CharP C l]

def F (x : GW g.columns (O C)) := enc g.columns (advance g.columns r w (dec g.columns x))

def hom (rep : Represents g a gp r) (w : Setup C q) :
    GW g.columns (O C) →+ GW g.columns (O C) :=
  AddMonoidHom.mk' (F g r w) (by
    intro x y
    rw [F,dec_add,advance_add g a gp r rep w,enc_add];rfl)

theorem firstDense [IsAlgClosed C] [CharP (O C) l]
    (loc : Local21 t w.world) (cop : Nat.Coprime q l) (tests : II106.tests C t) :
    ∀ P : MvPolynomial (Fin g.columns.count) (O C),
      (∀ n, ∀ x ∈ II168.level (hom g a gp r rep w) n, eval (first g.columns x) P = 0) →
      P = 0 := by
  intro P van
  apply II166.firstLevel g a gp r rep w loc cop P
  rintro y ⟨n,_,hy⟩
  obtain ⟨z,hz,e⟩ := II164.liftKernel _ _ _ rfl (liftBottom g a gp r rep w cop tests) n y hy
  have sem : Function.Semiconj (enc g.columns) (advance g.columns r w) (hom g a gp r rep w) := by
    intro x
    change _ = enc g.columns (advance g.columns r w (dec g.columns (enc g.columns x)))
    rw [dec_enc]
  have H := van n (enc g.columns z) (by
    change (hom g a gp r rep w)^[n] (enc g.columns z) = 0
    rw [← sem.iterate_right n z,e,enc_zero])
  have eq : first g.columns (enc g.columns z) = project g z := by
    funext i
    change (vec g.columns (dec g.columns (enc g.columns z)) i).coeff 0 = _
    rw [dec_enc]
    simp [project,vec,(g.layout i).2.1]
  rwa [eq,hz] at H

end II169
