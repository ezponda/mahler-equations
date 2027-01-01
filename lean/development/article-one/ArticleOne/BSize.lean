import ArticleOne.BGrowth
noncomputable section
namespace I6B
open ArticleI
open scoped Classical
variable {k N J L R d H : ℕ → ℕ} {S : Alphabet} {α : K} {I : Type}

theorem log_size (h : Exponential N) : Modest fun n => Nat.log 2 (N n) :=
  Modest.mono h.manage fun _ => Nat.le_succ _

theorem modulus_size (hs : Bases S) (M : ℕ) (r : Exponential R) :
    Exponential fun n => modulus S M (R n) := by
  apply ((((r.add (Exponential.const 1)).pow S.card).mul (Exponential.const M))).mono
  intro n
  apply Nat.mul_le_mul_right
  unfold dil
  have E (i : S) : i.val^cap (R n) i ≤ R n+1 := by
    have := hs.gt i
    by_cases z : R n = 0
    · simp [cap,z]
    exact (Nat.pow_log_le_self _ z).trans (Nat.le_succ _)
  simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => E i)

theorem height_size (M b D C : ℕ) (r : Exponential R) (l : Exponential L) (p : Modest k) :
    Manage fun n => commonHeight M b D C (R n) (L n) (k n) := by
  have t := ((log_size r).add (Modest.const (Nat.log 2 M))).add (Modest.const (b*(D+1)))
  have h := p.fact.mul (((Modest.const C).mul (t.pow D)).exp.manage.pow p)
  exact h.add ((p.add (Modest.const 1)).exp.manage.mul
    (h.mul ((Modest.const C).mul (((log_size l).add (Modest.const 1)).pow D)).exp.manage))

theorem test_size (Λ : Lattice α) (F M b D C U : ℕ) (P : MvPolynomial I K)
    (n' : Exponential N) (j : Exponential J) (r : Exponential R)
    (l : Exponential L) (p : Modest k) :
    Exponential fun n => testHeight Λ F (N n) (J n) M b D C (R n) (L n) (k n) P U := by
  have h := height_size M b D C r l p
  have row := ((l.add (Exponential.const 1)).manage.mul h).add
    (p.exp.manage.mul (h.mul (Manage.const 2)))
  have cost := (h.mul (Manage.const 2)).add row
  have w := (Manage.const P.support.card).mul ((Manage.const U).mul (cost.fixed P.totalDegree))
  have small : Exponential fun n => J n/F := j.mono fun _ => Nat.div_le_self _ _
  exact (((((Exponential.const (32+bits Λ.cost+2*F*Λ.e)).add n').add
    (small.add (Exponential.const 1))).add ((Exponential.const P.totalDegree).mul l)).add
      (Modest.exp w)).pow 6

theorem cutoff_size (S : Alphabet) (b D Z : ℕ) (h : Exponential H) (p : Modest k)
    (q : Modest d) (l : Exponential L) (n' : Exponential N) :
    Modest fun n => 4*bits (orderCap S (H n) (k n) (d n) b D (L n)+N n+Z) := by
  have a := ((p.add q).add (Modest.const (b*(D+1)))).add
    (log_size ((Exponential.const 2).mul l))
  have o := (h.add (Exponential.const 1)).manage.mul
    ((Manage.const 2).pow (a.eval (Elim.contactPoly S)))
  exact (Modest.const 4).mul ((o.add n'.manage).add (Manage.const Z))
end I6B
