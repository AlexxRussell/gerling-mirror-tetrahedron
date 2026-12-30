module

public import GridHigh

@[expose] public section
namespace Mirror.Grid

def Pass (n : ℕ) (d : ℝ) : Prop :=
  (∀ x y, Point n 0 x y → Pf d 0 x y ∧ (Mr d 0 x y ∨ Nr d 0 x y)) ∧
  (∀ x y, Point n 1 x y → A 1 x y) ∧
  (∀ x y, Point n d x y → A d x y ∨ Mr d d x y ∨ Nr d d x y) ∧
  (∀ x y, Point n (e d) x y → A (e d) x y ∨ Pf d (e d) x y) ∧
  (∀ x y, Point n (s d) x y → A (s d) x y ∨ Pf d (s d) x y) ∧
  (∀ x y, Point n (1-d) x y → A (1-d) x y ∨ Nf d (1-d) x y) ∧
  (∀ x y, Point n (1-e d) x y → A (1-e d) x y ∨ Pr d (1-e d) x y) ∧
  (∀ x y, Point n (1-s d) x y → A (1-s d) x y ∨ Pr d (1-s d) x y)

/-- Closed, unpruned reverse cover at height d, including the fourth map at height zero. -/
def Covered (d x y : ℝ) : Prop :=
  A d x y ∨ Inside (d+s d) (x+2*y+(9/10)*s d) (-y) ∨
    Inside (d+e d) (-y) (-x+9/10-e d+d/10) ∨
    Inside (d-d) (-a d*x-(1+a d)*y+K d*(d-d)) (-(1-a d)*x+a d*y)

theorem inverse_P (a k t x y : ℝ) :
    let u := -a*x-(1+a)*y+a*k*t;
    let v := -(1-a)*x+a*y+(1-a)*k*t;
    -a*u-(1+a)*v+k*t=x ∧ -(1-a)*u+a*v=y := by
  dsimp
  constructor <;> ring

theorem forward_P (a k t x y : ℝ) :
    let u := -a*x-(1+a)*y+k*t;
    let v := -(1-a)*x+a*y;
    -a*u-(1+a)*v+a*k*t=x ∧ -(1-a)*u+a*v+(1-a)*k*t=y := by
  dsimp
  constructor <;> ring

theorem allowed {d : ℝ} (p : Params d) :
    0 < s d ∧ s d ≤ e d ∧ e d < 1-d ∧ d < 1/3 ∧
    1-d/(9/10) ≤ a d ∧ a d ≤ 1-d ∧ (1+a d/2+d)*s d ≤ d/10 ∧
    0 ≤ 2*R 1 ∧ 2*R (1-s d) ≥ 2*(9/10)*s d ∧
    (1+a d)*(2*R 1) ≤ 2*(9/10)*d := by
  have hd := p.pos
  have hs := p.size
  refine ⟨p.ds,p.se.le,by linarith [p.ue],by linarith,?_,p.ua,?_,?_,?_,?_⟩
  · unfold a; linarith
  · have h : 1+a d/2+d ≤ 2 := by linarith [p.ua]
    linarith only [mul_le_mul_of_nonneg_right h p.ds.le,p.us,hd]
  · norm_num [R]
  · unfold R; linarith
  · unfold R; linarith

theorem all_tests {n : ℕ} (hn : 0 < n) : Pass n (mesh n) := by
  have p := (grid_size hn).1
  have hs := p.ds
  have he := p.se
  have hu := p.ue
  have hd := p.pos
  refine ⟨fun _ _ => bottom hn,fun _ _ => top hn,fun _ _ => low_reverse hn,
    fun _ _ => low_forward hn (hs.trans he) (by linarith),
    fun _ _ => low_forward hn hs (by linarith),fun _ _ => high_forward hn,
    fun x y h => high_reverse hn (by linarith) (by linarith) h,
    fun x y h => high_reverse hn (by linarith) (by linarith) h⟩

theorem hole {d : ℝ} (p : Params d) :
    Inside d (-R d+3*d/2) (-d) ∧ ¬Covered d (-R d+3*d/2) (-d) := by
  have hd := p.pos
  have hu := p.size
  have se := p.ue
  constructor
  · unfold Inside R
    exact ⟨by linarith,by linarith,le_rfl,by linarith⟩
  · intro h
    rcases h with ha|hm|hn|hp
    · have h1 := ha.2.2.1
      linarith
    · have h1 := hm.1
      unfold R at h1
      linarith
    · have h1 := hn.2.2.2
      unfold R at h1
      linarith
    · have h1 := hp.2.2.1
      unfold a R at h1
      linarith only [h1,mul_pos hd hd]

theorem counterexample (n : ℕ) (hn : 0 < n) :
    ∃ d, Params d ∧ Pass n d ∧ ∃ x y, Inside d x y ∧ ¬Covered d x y :=
  ⟨mesh n,(grid_size hn).1,all_tests hn,_,_,hole (grid_size hn).1⟩

end Mirror.Grid
end
