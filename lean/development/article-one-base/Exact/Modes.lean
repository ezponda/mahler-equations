import Exact.Spectral

/-! Finite character sums and moving vectors, without any topology on
the group or the representation. A bound on the number of terms is used
for induction and need not be optimal. -/
noncomputable section
namespace ArticleI
variable {G V W : Type} [CommGroup G] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

inductive Modes (G V : Type) [CommGroup G] [AddCommGroup V] [Module K V] :
    ℕ → (G → V) → Prop where
  | empty : Modes G V 0 (fun _ => 0)
  | step {n : ℕ} {f : G → V} (h : Modes G V n f) (χ : G →* K) (v : V) :
    Modes G V (n+1) (fun g => χ g • v + f g)

def Fourier (f : G → V) := ∃ n, Modes G V n f

theorem singleMode (χ : G →* K) (v : V) : Fourier (fun g => χ g • v) := by
  exact ⟨1,by simpa only [add_zero] using Modes.step .empty χ v⟩

theorem fixedMode (v : V) : Fourier (fun _ : G => v) := by
  simpa using singleMode (1 : G →* K) v

theorem mappedModes {f : G → V} (h : Fourier f) (l : V →ₗ[K] W) :
    Fourier (fun g => l (f g)) := by
  obtain ⟨_,u⟩ := h
  induction u with
  | empty => simpa using (fixedMode (G:=G) (0:W))
  | step _ χ v ih =>
    obtain ⟨n,k⟩ := ih
    exact ⟨n+1,by simpa only [map_add,map_smul] using Modes.step k χ (l v)⟩

theorem addModes {f u : G → V} (h : Fourier f) (k : Fourier u) :
    Fourier (fun g => f g + u g) := by
  obtain ⟨_,a⟩ := h
  induction a with
  | empty => simpa using k
  | step _ χ v ih =>
    obtain ⟨n,b⟩ := ih
    exact ⟨n+1,by simpa only [add_assoc] using Modes.step b χ v⟩

theorem subModes {f u : G → V} (h : Fourier f) (k : Fourier u) :
    Fourier (fun g => f g - u g) := by
  simpa only [LinearMap.neg_apply,LinearMap.id_apply,sub_eq_add_neg] using
    addModes h (mappedModes k (-LinearMap.id))

theorem multiplyMode {f : G → V} (h : Fourier f) (χ : G →* K) :
    Fourier (fun g => χ g • f g) := by
  obtain ⟨_,u⟩ := h
  induction u with
  | empty => simpa using (fixedMode (G:=G) (0:V))
  | step _ ψ v ih =>
    obtain ⟨n,k⟩ := ih
    exact ⟨n+1,by simpa only [smul_add,smul_smul,MonoidHom.mul_apply] using Modes.step k (χ*ψ) v⟩

theorem scaleModes {a : G → K} {f : G → V} (h : Fourier a) (k : Fourier f) :
    Fourier (fun g => a g • f g) := by
  obtain ⟨_,u⟩ := h
  induction u with
  | empty => simpa using (fixedMode (G:=G) (0:V))
  | step _ χ v ih =>
    have t := multiplyMode (mappedModes k (LinearMap.lsmul K V v)) χ
    simp only [add_smul,smul_eq_mul,mul_smul]
    exact addModes t ih

theorem shiftModes {n : ℕ} {f : G → V} (h : Modes G V n f) (t : G) (a : K) :
    Modes G V n (fun g => f (g*t) - a • f g) := by
  induction h with
  | empty => simpa using (Modes.empty (G:=G) (V:=V))
  | @step n f h χ v ih =>
    convert Modes.step ih χ ((χ t-a) • v) using 1
    funext g
    simp only [map_mul,smul_add,smul_sub,smul_smul,sub_smul]
    rw [mul_comm a (χ g)]
    abel

def Escapes (ρ : G →* Module.End K V) :=
  ∀ (U : Submodule K V) [FiniteDimensional K U] (v : V), (∀ g, ρ g v ∈ U) → v = 0

def EscapesOn (ρ : G →* Module.End K V) (S : Submodule K V) :=
  ∀ (U : Submodule K V) [FiniteDimensional K U] (v : V), v ∈ S → (∀ g, ρ g v ∈ U) → v = 0

theorem shiftBack (ρ : G →* Module.End K V) (U : Submodule K V) (g t : G) (x : V)
    (h : ρ (g*t) x ∈ U) : ρ g x ∈ U.map (ρ t⁻¹) := by
  refine ⟨_,h,?_⟩
  rw [← Module.End.mul_apply,← map_mul,mul_left_comm,inv_mul_cancel,mul_one]

theorem modeEscape (ρ : G →* Module.End K V) {S : Submodule K V} (esc : EscapesOn ρ S) {n : ℕ} {f : G → V}
    (h : Modes G V n f) (inside : ∀ g, f g ∈ S) (U : Submodule K V) [FiniteDimensional K U]
    (stay : ∀ g, ρ g (f g) ∈ U) : ∀ g, f g = 0 := by
  induction n generalizing f U with
  | zero => cases h; exact fun _ => rfl
  | succ n ih =>
    cases h with
    | @step _ f e χ v =>
      let y := fun g => χ g • v + f g
      have shift (t g : G) : y (g*t) - χ t • y g = f (g*t) - χ t • f g := by
        simp only [y,map_mul,smul_add,smul_smul,mul_comm (χ g) (χ t)]
        abel
      have eq (t g : G) : y (g*t) = χ t • y g := by
        apply sub_eq_zero.mp
        rw [shift]
        apply ih (shiftModes e t (χ t)) _ (U.map (ρ t⁻¹) ⊔ U) _ g
        · intro u
          rw [← shift]
          exact S.sub_mem (inside _) (S.smul_mem _ (inside _))
        intro u
        rw [← shift,map_sub,map_smul]
        exact Submodule.sub_mem _ (Submodule.mem_sup_left (shiftBack ρ U u t _ (stay _)))
          (Submodule.mem_sup_right (U.smul_mem _ (stay _)))
      have z : y 1 = 0 := by
        apply esc U _ (inside 1)
        intro g
        have a := eq g 1
        rw [one_mul] at a
        have b : ρ g (y g) ∈ U := stay g
        rw [a,map_smul] at b
        have nz : χ g ≠ 0 := (isUnit_iff_ne_zero.mp ((Group.isUnit g).map χ))
        simpa only [inv_smul_smul₀ nz] using U.smul_mem (χ g)⁻¹ b
      intro g
      have a := eq g 1
      rw [one_mul,z,smul_zero] at a
      exact a
end ArticleI
