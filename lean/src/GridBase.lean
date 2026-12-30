module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
The ANNP test consists of finitely sampled horizontal sections.
All variables in the maps are actual coordinates after undoing the mirror.
-/
@[expose] public section
namespace Mirror.Grid

noncomputable def R (t : ℝ) := (9/10)*(1-t)
noncomputable def s (d : ℝ) := d^2/100
noncomputable def e (d : ℝ) := d/2+2*s d
noncomputable def a (d : ℝ) := 1-10*d/9
noncomputable def K (d : ℝ) := (1+a d)/(1-d)
noncomputable def mesh (n : ℕ) : ℝ := 1/(32*n)

def Inside (t x y : ℝ) :=
  -R t ≤ x ∧ x ≤ R t ∧ -t ≤ y ∧ y ≤ t
def Legal (t x y : ℝ) := 0 < t ∧ t < 1 ∧ Inside t x y
def A (t x y : ℝ) := Inside t x (-2*x-y-2*R t)
def Mr (d t x y : ℝ) := Legal (t+s d) (x+2*y+(9/10)*s d) (-y)
def Nr (d t x y : ℝ) := Legal (t+e d) (-y) (-x+9/10-e d+t/10)
def Nf (d t x y : ℝ) := Legal (t-e d) (-y+9/10-e d+(t-e d)/10) (-x)
def Pf (d t x y : ℝ) := Legal (t+d)
  (-a d*x-(1+a d)*y+a d*K d*t) (-(1-a d)*x+a d*y+(1-a d)*K d*t)
def Pr (d t x y : ℝ) := Legal (t-d)
  (-a d*x-(1+a d)*y+K d*(t-d)) (-(1-a d)*x+a d*y)

def Node (n : ℕ) (L x : ℝ) : Prop :=
  ∃ i : ℤ, -(n : ℤ) ≤ i ∧ i ≤ (n : ℤ) ∧ (n : ℝ)*x = L*(i : ℝ)
def Point (n : ℕ) (t x y : ℝ) := Node n (R t) x ∧ Node n t y

structure Params (d : ℝ) : Prop where
  pos : 0 < d
  size : d ≤ 1/32
  ds : 0 < s d
  us : s d ≤ d/100
  se : s d < e d
  ue : e d ≤ 52/100*d
  la : 96/100 ≤ a d
  ua : a d ≤ 1-d
  ka : 0 < K d
  ku : K d ≤ 21/10
  eq : K d*(1-d) = 1+a d

theorem params {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/32) : Params d := by
  have hd' : 0 < 1-d := by linarith
  have hs : 0 < s d := by unfold s; positivity
  have hsu : s d ≤ d/100 := by unfold s; nlinarith
  have ha : 96/100 ≤ a d := by unfold a; linarith
  have ha' : a d ≤ 1-d := by unfold a; linarith
  have hk : K d*(1-d) = 1+a d := div_mul_cancel₀ _ hd'.ne'
  refine ⟨hd,hu,hs,hsu,?_,?_,ha,ha',?_,?_,hk⟩
  · unfold e; linarith
  · unfold e; linarith
  · unfold K; exact div_pos (by linarith) hd'
  · unfold K; exact (div_le_iff₀ hd').mpr (by linarith)

theorem grid_size {n : ℕ} (hn : 0 < n) :
    Params (mesh n) ∧ (n : ℝ)*mesh n=1/32 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h : (0:ℝ) < n := by linarith
  have eq : (n : ℝ)*mesh n=1/32 := by
    unfold mesh
    rw [← mul_div_assoc]
    exact (div_eq_iff (by positivity)).mpr (by ring)
  refine ⟨params (by unfold mesh; positivity) ?_,eq⟩
  have hp : 0 < mesh n := by unfold mesh; positivity
  linarith [mul_le_mul_of_nonneg_right hn1 hp.le]

theorem node_bounds {n : ℕ} (hn : 0 < n) {L x : ℝ}
    (hL : 0 ≤ L) (h : Node n L x) : -L ≤ x ∧ x ≤ L := by
  obtain ⟨i,hi,hj,eq⟩ := h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi' : -(n : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hj' : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hj
  constructor
  · apply le_of_mul_le_mul_left _ hn'
    linarith only [mul_le_mul_of_nonneg_left hi' hL,eq]
  · apply le_of_mul_le_mul_left _ hn'
    linarith only [mul_le_mul_of_nonneg_left hj' hL,eq]

theorem node_margin {n : ℕ} (hn : 0 < n) {L x : ℝ}
    (hL : 27/32 ≤ L) (h : Node n L x) :
    (x = -L ∨ -L+27*mesh n ≤ x) ∧ (x = L ∨ x ≤ L-27*mesh n) := by
  obtain ⟨i,hi,hj,eq⟩ := h
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 ≤ L := by linarith
  have hd := (grid_size hn).2
  constructor
  · rcases eq_or_lt_of_le hi with he | hl
    · left
      apply mul_left_cancel₀ hn'.ne'
      rw [← he,Int.cast_neg,Int.cast_natCast] at eq
      linarith only [eq]
    · right
      have hi' : -(n : ℝ)+1 ≤ (i : ℝ) := by
        exact_mod_cast (show -(n : ℤ)+1 ≤ i from hl)
      apply le_of_mul_le_mul_left _ hn'
      linarith only [eq,hd,hL,mul_le_mul_of_nonneg_left hi' hp]
  · rcases eq_or_lt_of_le hj with he | hl
    · left
      apply mul_left_cancel₀ hn'.ne'
      rw [he,Int.cast_natCast] at eq
      linarith only [eq]
    · right
      have hj' : (i : ℝ)+1 ≤ (n : ℝ) := by
        exact_mod_cast (show i+1 ≤ (n : ℤ) from hl)
      apply le_of_mul_le_mul_left _ hn'
      linarith only [eq,hd,hL,mul_le_mul_of_nonneg_left hj' hp]

end Mirror.Grid
end
