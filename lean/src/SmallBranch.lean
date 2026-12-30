module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
Scalar steps for the small-shift obstruction in the four-map family.
Here S = s/d and E = e/d. The two upper cuts supply the inequalities.
-/
@[expose] public section
namespace Mirror.Small

theorem upper_cut_sum {E S p q y : ℝ} (h : 0 ≤ E)
    (h1 : 2*E ≤ q*(E-S)+p*(E+1)) (h2 : 2 ≤ q*(1+S)+y*(1+E)) :
    2 ≤ q+p+y := by
  by_contra! hh
  have hlt := mul_lt_mul_of_pos_right hh (show 0 < E+1 by linarith)
  linarith only [h1,h2,hlt]

theorem corrected_sum : (2:ℝ) - (1/(1.05)+0.518+1/(1.928)) = 27701/2530500 := by
  norm_num

theorem exclude_mid {b j E S p : ℝ}
    (hb : 0.05 < b) (hj : 0.928 < j) (he : 0 ≤ E) (hp : p ≤ 0.518)
    (h1 : 2*E ≤ 1/(1+b)*(E-S)+p*(E+1))
    (h2 : 2 ≤ 1/(1+b)*(1+S)+1/(1+j)*(1+E)) : False := by
  have h := upper_cut_sum he h1 h2
  have u : 1 / (1+b) ≤ 1 / 1.05 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have v : 1 / (1+j) ≤ 1 / 1.928 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [h,u,v,hp,corrected_sum]

theorem ratio1 {S E p q : ℝ} (hs : 0 ≤ S) (he : S ≤ E)
    (hp : p ≤ 0.518) (hq : q ≤ 0.527) (h : 2*E ≤ q*(E-S)+p*(E+1)) :
    E ≤ 0.543-0.55*S := by
  linarith only [hs,h,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ E+1 by linarith)]

theorem ratio2 {S E p q : ℝ} (hs : 0 ≤ S) (he : S ≤ E)
    (hp : p ≤ 0.518) (hq : q ≤ 0.502) (h : 2*E ≤ q*(E-S)+p*(E+1)) :
    E ≤ 0.529-0.512*S := by
  linarith only [hs,h,mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr he),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ E+1 by linarith)]

theorem slope1 {S E j q : ℝ} (hs : 0 ≤ S) (hs' : S ≤ 0.1) (he : 0 ≤ E)
    (hq : q ≤ 0.527) (hu : E ≤ 0.543-0.55*S)
    (h : 0 < j → 2 ≤ q*(1+S)+1/(1+j)*(1+E)) : j < 0.048 := by
  by_contra! hj
  have hq' := mul_le_mul_of_nonneg_right hq (show 0 ≤ 1+S by linarith)
  have u : 1/(1+j) ≤ 1/1.048 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [h (by linarith),hq',hu,hs,hs',mul_le_mul_of_nonneg_right u
    (show 0 ≤ 1+E by linarith)]

theorem slope2 {S E j q : ℝ} (hs : 0 ≤ S) (hs' : S ≤ 0.1) (he : 0 ≤ E)
    (hq : q ≤ 0.502) (hu : E ≤ 0.529-0.512*S)
    (h : 0 < j → 2 ≤ q*(1+S)+1/(1+j)*(1+E)) : j < 0.021 := by
  by_contra! hj
  have hq' := mul_le_mul_of_nonneg_right hq (show 0 ≤ 1+S by linarith)
  have u : 1/(1+j) ≤ 1/1.021 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [h (by linarith),hq',hu,hs,hs',mul_le_mul_of_nonneg_right u
    (show 0 ≤ 1+E by linarith)]

theorem gap_at_third {e j : ℝ} (he : 0 < e) (he' : e ≤ 0.529*0.06)
    (hj : j < 0.025) :
    1/3+2*(1/3+e)/(1-j) < 1.09 := by
  have h : 0 < 1-j := by linarith
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ h]
  linarith

end Mirror.Small
end
