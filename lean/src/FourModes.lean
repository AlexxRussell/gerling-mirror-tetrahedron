module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
Four sufficient modes for the H, P, N case of the mirror problem.
The Fourier balance supplied by the limiting partition is a hypothesis.
-/
@[expose] public section
namespace Mirror.Modes
open Real

noncomputable def F (x : ℝ) := sin x - x*cos x

theorem two {x : ℝ} (h : F x = 0) :
    F (2*x) = 2*x^3*(cos x)^2 := by
  have he : sin x = x*cos x := sub_eq_zero.mp h
  unfold F
  rw [show 2*x=x+x by ring, sin_add,cos_add,he]
  ring

theorem three {x : ℝ} (h : F x = 0) :
    F (3*x) = 8*x^3*(cos x)^3 := by
  have he : sin x = x*cos x := sub_eq_zero.mp h
  unfold F
  rw [show 3*x=x+x+x by ring]
  simp only [sin_add,cos_add,he]
  ring

set_option maxHeartbeats 850000 in
theorem five {x : ℝ} (h : F x = 0) :
    F (5*x) = 8*x^3*(cos x)^5*(5-3*x^2) := by
  have he : sin x = x*cos x := sub_eq_zero.mp h
  unfold F
  rw [show 5*x=(x+x)+(x+x)+x by ring]
  simp only [sin_add,cos_add,he]
  ring

def hit (k u : ℝ) : Prop := ∃ z : ℤ, k*u = (z : ℝ)

theorem hit23 {u : ℝ} (a : hit 2 u) (b : hit 3 u) : hit 1 u := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨j-i, ?_⟩
  rw [Int.cast_sub]
  linarith

theorem hit25 {u : ℝ} (a : hit 2 u) (b : hit 5 u) : hit 1 u := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨j-i-i, ?_⟩
  rw [Int.cast_sub,Int.cast_sub]
  linarith

theorem hit35 {u : ℝ} (a : hit 3 u) (b : hit 5 u) : hit 1 u := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨i+i-j, ?_⟩
  rw [Int.cast_sub,Int.cast_add]
  linarith

def balance (x u v k : ℝ) : Prop := F (k*x) = 0 ∨ hit k u ∨ hit k v

theorem four_modes {x u v : ℝ} (hx : 3/2 < x) (hu : ¬hit 1 u)
    (b1 : balance x u v 1) (b2 : balance x u v 2)
    (b3 : balance x u v 3) (b5 : balance x u v 5) :
    hit 1 v := by
  by_contra hv
  have h1 : F x = 0 := by simpa using b1.resolve_right (not_or.mpr ⟨hu,hv⟩)
  have hcos : cos x ≠ 0 := by
    intro h
    have e : sin x = x*cos x := sub_eq_zero.mp h1
    have t := sin_sq_add_cos_sq x
    rw [e,h] at t
    ring_nf at t
    exact zero_ne_one t
  have hpos : 0 < x := by linarith
  have h5 : 5-3*x^2 ≠ 0 := by
    have hh := pow_le_pow_left₀ (by norm_num) hx.le 2
    linarith
  have h2 : hit 2 u ∨ hit 2 v := b2.resolve_left (by rw [two h1]; exact mul_ne_zero (by positivity) (pow_ne_zero _ hcos))
  have h3 : hit 3 u ∨ hit 3 v := b3.resolve_left (by rw [three h1]; exact mul_ne_zero (by positivity) (pow_ne_zero _ hcos))
  have h5' : hit 5 u ∨ hit 5 v := b5.resolve_left (by rw [five h1]; exact mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero _ hcos)) h5)
  rcases h2 with a|a <;> rcases h3 with b|b <;> rcases h5' with c|c
  · exact hu (hit23 a b)
  · exact hu (hit23 a b)
  · exact hu (hit25 a c)
  · exact hv (hit35 b c)
  · exact hu (hit35 b c)
  · exact hv (hit25 a c)
  · exact hv (hit23 a b)
  · exact hv (hit23 a b)

theorem nonzero_hit {u : ℝ} (hp : 0 < u) (h : hit 1 u) : 1 ≤ u := by
  obtain ⟨n,hn⟩ := h
  rw [one_mul] at hn
  rw [hn] at hp ⊢
  have hz : (0:ℤ) < n := by exact_mod_cast hp
  have hh : (1:ℤ) ≤ n := hz
  exact_mod_cast hh

theorem high_flip {D d h : ℝ} (hD : 0 < D) (hD' : D ≤ 2)
    (hd : 0 < d) (hd' : d < D) (hh : 0 < h)
    (b1 : balance (π/D) (d/D) (h/D) 1)
    (b2 : balance (π/D) (d/D) (h/D) 2)
    (b3 : balance (π/D) (d/D) (h/D) 3)
    (b5 : balance (π/D) (d/D) (h/D) 5) :
    D ≤ h := by
  have hx : 3/2 < π/D := (lt_div_iff₀ hD).mpr (by linarith [Real.pi_gt_three])
  have hu : ¬ hit 1 (d/D) := by
    intro h
    exact (not_le.mpr ((div_lt_one hD).mpr hd')) (nonzero_hit (by positivity) h)
  exact (one_le_div hD).mp (nonzero_hit (div_pos hh hD) (four_modes hx hu b1 b2 b3 b5))

theorem side_strip {r a d : ℝ} (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ 1)
    (bottom : (1-a)*r ≤ d)
    (sides : a*(r*(1-d))+d ≤ r*(1-d)-r*d) : False := by
  have hu := mul_le_mul_of_nonneg_right bottom (sub_nonneg.mpr hd')
  linarith only [hu,sides,mul_pos hr hd,sq_nonneg d]

end Mirror.Modes
end
