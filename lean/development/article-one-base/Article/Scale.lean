import Article.Separation

/-! The common scale in §8.5. The cutoff is rounded upwards, the
polynomial degree downwards. All eligible multiples are retained. -/
namespace Offset
open Article.Phases Article.Density

def neighbours (G : Nat) :=
  ((List.range G).map fun i : Nat => (i:Int)+1) ++ ((List.range G).map fun i : Nat => -((i:Int)+1))

theorem neighbourRange (G : Nat) (h : Int) :
    h ∈ neighbours G ↔ h.natAbs ≤ G ∧ h ≠ 0 := by
  simp only [neighbours,List.mem_append,List.mem_map,List.mem_range]
  constructor
  · rintro (⟨i,hi,he⟩|⟨i,hi,he⟩) <;> omega
  · intro hh
    by_cases hz : 0 < h
    · exact Or.inl ⟨h.natAbs-1,by omega,by omega⟩
    · exact Or.inr ⟨h.natAbs-1,by omega,by omega⟩

def cutoff (H M s : Nat) := (H-1)/M^s+1

theorem cutoffIff {H M s n : Nat} (hh : 0 < H) (hm : 0 < M) :
    cutoff H M s ≤ n ↔ H ≤ n*M^s := by
  change (H-1)/M^s < n ↔ _
  rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hm)]
  omega

def SupportedShift (support : Nat → Prop) (H M s J d : Nat) (a : Int) :=
  ∃ ns : List Nat, ns.length ≤ d ∧
    (∀ n ∈ ns, 0 < n ∧ n ≤ J*H ∧ ∃ t, support t ∧ H ≤ t*M^s ∧ t ∣ n) ∧ a = ns.sum

theorem toShifts {p q C H M s J d : Nat} {a : Int} {support : Nat → Prop}
    (hh : 0 < H) (hm : 0 < M)
    (cof : ∀ t, support t → ∃ i j c : Nat, c ≤ C ∧ t = p^i*q^j*c)
    (ha : SupportedShift support H M s J d a) :
    Shifts p q C (cutoff H M s) (J*H) d a := by
  obtain ⟨ns,hl,ok,e⟩ := ha
  refine ⟨ns,hl,?_,e⟩
  intro n hn
  obtain ⟨_,lt,t,hs,sz,dv⟩ := ok n hn
  obtain ⟨i,j,c,hc,rfl⟩ := cof _ hs
  exact ⟨lt,i,j,c,hc,(cutoffIff hh hm).mpr sz,dv⟩

theorem crossSmall {q C H M s B : Nat} {r t : Row} (hm : 0 < M) (hh : 0 < H)
    (scale : B < (H+1)*M^100) (height : t.P*t.Q ≤ q*B)
    (apart : 2*r.P*q*C*M^(s+100) < t.P) :
    r.P*t.Q*C < cutoff H M s := by
  apply Nat.lt_of_not_ge
  intro h
  have lower := (cutoffIff hh hm).mp h
  have upper : B ≤ 2*H*M^100 := Nat.le_trans (Nat.le_of_lt scale)
    (Nat.mul_le_mul_right _ (by omega))
  have a := Nat.mul_le_mul_left (r.P*C*M^s) (Nat.le_trans height (Nat.mul_le_mul_left q upper))
  have g := Nat.mul_le_mul_left t.P lower
  have u := Nat.mul_lt_mul_of_pos_right apart hh
  rw [Nat.pow_add] at u
  rw [show t.P*(r.P*t.Q*C*M^s) = r.P*C*M^s*(t.P*t.Q) by ac_rfl] at g
  rw [show r.P*C*M^s*(q*(2*H*M^100))=2*r.P*q*C*(M^s*M^100)*H by ac_rfl] at a
  omega

theorem scaleGap {p q C H M s J d B m : Nat} (support : Nat → Prop)
    (pp : 0 < p) (qq : 0 < q) (hm : 0 < M) (hd : 0 < d) (hh : 0 < H)
    (cof : ∀ t, support t → ∃ i j c : Nat, c ≤ C ∧ t = p^i*q^j*c)
    (rs : Sample) (scale : H*M^100 ≤ B) (floor : B < (H+1)*M^100)
    (powers : ∀ r ∈ rs, (∃ i : Nat, r.P = p^i) ∧ (∃ j : Nat, r.Q = q^j))
    (band : ∀ r ∈ rs, B ≤ r.P*r.Q ∧ r.P*r.Q ≤ q*B)
    (apart : rs.Pairwise (fun r t => 2*r.P*q*C*M^(s+100) < t.P))
    (ml : 0 < m) (log : 8*M^2 ≤ 2^m) (num : rs.length = size d m)
    (small : 210*rs.length ≤ M) (hc : 12000*d*J ≤ M)
    (ad : ∀ r ∈ rs, Admissible M (r.P*r.Q) (r.A*r.Q)) :
    ∃ E : List Int, (∀ x ∈ E, 0 ≤ x ∧ x ≤ H) ∧ E.Nodup ∧ H+1 ≤ 16*M^2*E.length ∧
      ∀ x y a t, x ∈ E → y ∈ E → SupportedShift support H M s J d a →
        SupportedShift support H M s J d t → x+a ≠ y+t → M^2 < (y+t-(x+a)).natAbs := by
  let base := rs.map (fun r => withMultiplier r 0)
  have length : base.length = rs.length := List.length_map _
  have pos : 0 < B := Nat.lt_of_lt_of_le (Nat.mul_pos hh (Nat.pow_pos hm)) scale
  have sp : Spaced p q C (cutoff H M s) (M^44) base := by
    constructor
    · intro r hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      exact ⟨(powers _ hu).1,(powers _ hu).2,by simp [withMultiplier]⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp_of_mem (fun {r t} _ ht h =>
        crossSmall (r := r) (t := t) hm hh floor (band t ht).2 h) apart
  have bg : ∀ r ∈ base, B ≤ r.P*r.Q := by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact (band _ hu).1
  have test : ∀ r ∈ base, Admissible M (r.P*r.Q) (r.A*r.Q) := by
    intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    exact ad u hu
  let xs := (List.range (H+1)).map (fun i : Nat => (i:Int))
  have dist : xs.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun h eq => h (by omega)) List.nodup_range
  have len : (neighbours (M^2)).length = 2*M^2 := by simp [neighbours,Nat.two_mul]
  have lt : M^100*(J*H) ≤ J*B := by
    rw [show M^100*(J*H)=J*(H*M^100) by ac_rfl]
    exact Nat.mul_le_mul_left _ scale
  obtain ⟨E,sub,ne,le,gap⟩ := finiteGap pp qq hm hd base xs _ dist len (neighbourRange _)
    pos bg ml log (length.trans num) (by rw [length];exact small) hc lt sp test
  refine ⟨E,?_,ne,by simpa only [xs,List.length_map,List.length_range] using le,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (sub hx)
    have := List.mem_range.mp hi
    omega
  · intro x y a t hx hy ha ht
    exact gap x y a t hx hy (toShifts hh hm cof ha) (toShifts hh hm cof ht)
end Offset
