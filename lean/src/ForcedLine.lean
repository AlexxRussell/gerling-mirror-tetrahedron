module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The length test in a four-map branch of the mirror problem.
The selection of forced transfers using both spatial marginals is a geometric input.
-/
@[expose] public section
namespace Mirror.Forced

theorem competing (J : ℝ) : J*(1-J) - (1+J)*(2-J) = -2 := by ring

theorem span {J r c p q : ℝ}
    (hr : 0 ≤ r) (hc : c ≤ r)
    (hp : |p| ≤ r*((1-c)-|1-J|)) (hq : |q| ≤ c-r*J) :
    c+2*|p|+|q| ≤ r*(2-J)+2*r*(1-c) := by
  linarith only [hc,hp,hq,mul_nonneg hr (abs_nonneg (1-J))]

theorem select_width {D J v : ℝ} (hj : 2-J ≤ D) (hv : 0 ≤ v) :
    0 ≤ D*((J-1)*v)+(D-1)*((2-J)*v) := by
  linarith only [mul_nonneg (sub_nonneg.mpr hj) hv]

def Slope (D x y : ℝ) := 0 ≤ D*x+(D-1)*y

theorem jump {D x y : ℝ} (hd : 1 ≤ D) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Slope D x y :=
  add_nonneg (mul_nonneg (by linarith) hx) (mul_nonneg (by linarith) hy)

theorem chain {D x y z w : ℝ} (a : Slope D x y) (b : Slope D z w) :
    Slope D (x+z) (y+w) := by
  unfold Slope at *
  linarith only [a,b]

theorem n_width {D x y b v : ℝ} (hd : 1 ≤ D) (hb : 0 ≤ b)
    (q : Slope D x y) (limit : b*x+(1+b)*y ≤ 2*v) :
    y ≤ 2*D*v/(D+b) := by
  unfold Slope at q
  rw [le_div_iff₀ (show 0 < D+b by linarith)]
  linarith only [mul_nonneg hb q, mul_le_mul_of_nonneg_left limit
    (show 0 ≤ D by linarith)]

theorem h_width {D x y k v : ℝ} (hd : 1 ≤ D) (hk : k ≤ 0)
    (q : Slope D x y) (limit : -k*x+(1-k)*y ≤ 2*v) :
    y ≤ 2*D*v/(D-k) := by
  unfold Slope at q
  rw [le_div_iff₀ (show 0 < D-k by linarith)]
  linarith only [mul_nonneg (neg_nonneg.mpr hk) q, mul_le_mul_of_nonneg_left limit
    (show 0 ≤ D by linarith)]

theorem h_width_pos {x y k v R : ℝ} (hk : 0 < k) (hu : k < 1)
    (hx : x ≤ 2*R) (limit : -k*x+(1-k)*y ≤ 2*v) :
    y ≤ 2*(v+k*R)/(1-k) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-k)]
  linarith only [mul_le_mul_of_nonneg_left hx hk.le,limit]

theorem union_width {c l r a b : ℝ} (hc : 0 ≤ c) (hl : l ≤ r) (ha : a ≤ b)
    (covered : ∀ t, -c ≤ t → t ≤ c → (l ≤ t ∧ t ≤ r) ∨ (a ≤ t ∧ t ≤ b)) :
    2*c ≤ r-l+(b-a) := by
  rcases covered (-c) le_rfl (by linarith) with ⟨x,y⟩|⟨x,y⟩ <;>
    rcases covered c (by linarith) le_rfl with ⟨z,w⟩|⟨z,w⟩
  · linarith
  · by_cases h : a ≤ r
    · linarith
    · rcases covered ((a+r)/2) (by linarith) (by linarith) with ⟨_,f⟩|⟨f,_⟩ <;> linarith
  · by_cases h : l ≤ b
    · linarith
    · rcases covered ((l+b)/2) (by linarith) (by linarith) with ⟨_,f⟩|⟨f,_⟩ <;> linarith
  · linarith

theorem necessary {c l r a b L H : ℝ} (hc : 0 ≤ c) (hl : l ≤ r) (ha : a ≤ b)
    (covered : ∀ t, -c ≤ t → t ≤ c → (l ≤ t ∧ t ≤ r) ∨ (a ≤ t ∧ t ≤ b))
    (hn : r-l ≤ 2*L) (hh : b-a ≤ 2*H) : c ≤ L+H := by
  linarith only [hn,hh,union_width hc hl ha covered]

end Mirror.Forced
end
