import ArticleOne.BChain
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {S : Alphabet} {M b D l : ℕ} {e : S → ℕ}

theorem factor_dvd (t : List S) (g : S) (mem : g ∈ t) :
    g.val^(l*(D+1)) ∣ factor D l t :=
  List.dvd_prod (List.mem_map_of_mem mem)

theorem recurrence (a : Weight S M b D) (hs : Bases S) (bl : b ∣ l)
    (step : ∀ g : S, ∃ N, M = g.val ^ e g * N ∧ g.val.Coprime N ∧ g.val ^ l ≡ 1 [MOD N])
    (t : List S) (all : ∀ g : S, g ∈ t) (nd : t.Nodup) :
    HasPeriod (factor D l t * M) (chain D l a.seq t) := by
  intro n m hn hm r
  have dv (g : S) : g.val^(e g+l*(D+1)) ∣ factor D l t * M := by
    obtain ⟨N,eq,_⟩ := step g
    rw [add_comm,pow_add,eq]
    exact mul_dvd_mul (factor_dvd t g (all g)) (dvd_mul_right _ _)
  by_cases high : ∃ g : S, g.val^(e g+l*(D+1)) ∣ n
  · obtain ⟨g,d⟩ := high
    obtain ⟨N,eq,co,p⟩ := step g
    have H := chain_kill hs a.seq g (e g+l*(D+1))
      (fun _ => delta_zero a hs g eq co p bl) t (all g) nd
    rw [H n hn d,H m hm ((r.dvd_iff (dv g)).mp d)]
  apply chain_same a hs t hn hm r
  funext g
  apply frozen (hs.gt g) hn hm (r.of_dvd (dv g))
  apply lt_of_not_ge
  intro bad
  exact high ⟨g,(padicValNat_dvd_iff_le_of_ne_one (hs.gt g).ne' hn.ne').mpr bad⟩

theorem simultaneous_period (hs : Bases S) (hm : 0 < M) (hb : 0 < b)
    (norm : Normal S M e) (D : ℕ) :
    ∃ l : ℕ, 0 < l ∧ b ∣ l ∧ ∃ t : List S, t.Nodup ∧ (∀ g : S, g ∈ t) ∧
      0 < factor D l t * M ∧ ∀ a : Weight S M b D,
        HasPeriod (factor D l t * M) (chain D l a.seq t) := by
  obtain ⟨l,hl,bl,h⟩ := common_step hm hb norm
  let t := (Finset.univ : Finset S).toList
  have all : ∀ g : S, g ∈ t := by simp [t]
  have nd : t.Nodup := Finset.nodup_toList _
  refine ⟨l,hl,bl,t,nd,all,Nat.mul_pos ?_ hm,fun a => recurrence a hs bl h t all nd⟩
  apply List.prod_pos
  intro x hx
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
  exact pow_pos (Nat.zero_lt_of_lt (hs.gt g)) _
end I6B
