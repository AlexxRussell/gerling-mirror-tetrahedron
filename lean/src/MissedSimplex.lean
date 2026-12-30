module

public import GridBase

/-!
Explicit three-dimensional gap for the grid witnesses.
The positivity of the four affine barycentric numerators cuts out a tetrahedron.
-/
@[expose] public section
namespace Mirror.Grid
noncomputable section

def Gap (d t u z : ℝ) : Prop :=
  0 < t ∧ t < d ∧ t / 3 < z ∧ z < t ∧ t+z < 2*u ∧ u < 2*z

def Reverse (d t x y : ℝ) : Prop :=
  A t x y ∨ Mr d t x y ∨ Nr d t x y ∨ Pr d t x y

theorem coordinates {d t u z : ℝ} :
    Gap d t u z ↔ 0 < d-t ∧ 0 < 3*(t-z)/2 ∧ 0 < 2*z-u ∧ 0 < u-(t+z)/2 := by
  unfold Gap
  constructor <;> intro h <;> obtain ⟨h1,h2,h3,h⟩ := h
  · obtain ⟨h4,h5,h6⟩ := h
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem affine (a b c : ℝ) :
    let t := a+b+c
    let u := 2*a/3+b+2*c
    let z := a/3+b+c
    3*(t-z)/2 = a ∧ 2*z-u = b ∧ u-(t+z)/2 = c := by
  dsimp
  refine ⟨?_,?_,?_⟩ <;> ring

theorem missed {d t u z e s l : ℝ} (hd : d ≤ 3/10) (he : e ≤ d)
    (hl : 0 ≤ l) (g : Gap d t u z) :
    let x := -R t+u
    let y := -z
    Inside t x y ∧ ¬ A t x y ∧
    x+2*y+(9/10)*s < -R (t+s) ∧
    t+e < -x+9/10-e+l*t ∧ t-d < 0 := by
  dsimp
  obtain ⟨ht,htd,hz,hzt,hu,hu'⟩ := g
  have hl' := mul_nonneg hl ht.le
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Inside R
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · intro ha
    linarith only [ha.2.2.1,hu]
  · unfold R
    linarith
  · unfold R
    linarith
  · linarith

theorem reverse_gap {d t u z : ℝ} (hd : Params d) (g : Gap d t u z) :
    Inside t (-R t+u) (-z) ∧ ¬ Reverse d t (-R t+u) (-z) := by
  obtain ⟨i,a,m,n,p⟩ := missed (s := s d) (e := e d) (l := 1/10)
    (by linarith [hd.size]) (by linarith [hd.ue,hd.pos]) (by norm_num) g
  refine ⟨i,?_⟩
  rintro (ha|hm|hn|hp)
  · exact a ha
  · exact (not_le.mpr m) hm.2.2.1
  · exact (not_le.mpr (show t+e d < -(-R t + u)+9/10-e d+t/10 by linarith only [n]))
      hn.2.2.2.2.2
  · exact (not_lt.mpr p.le) hp.1

theorem mesh_gap {n : ℕ} (hn : 0 < n) {t u z : ℝ} (g : Gap (mesh n) t u z) :
    Inside t (-R t+u) (-z) ∧ ¬ Reverse (mesh n) t (-R t+u) (-z) :=
  reverse_gap (grid_size hn).1 g

theorem pilot_gap {t u z : ℝ} (g : Gap (1640/32768) t u z) :
    let x := -R t+u
    let y := -z
    Inside t x y ∧ ¬ A t x y ∧
    x+2*y+(9/10)*(1/32768) < -R (t+1/32768) ∧
    t+821/32768 < -x+9/10-821/32768+(1/64)*t ∧ t-1640/32768 < 0 :=
  missed (by norm_num) (by norm_num) (by norm_num) g

theorem normalized_volume (d : ℝ) :
    (d*(d-d/3)/2)*d/3 = d^3/9 := by ring

end
end Mirror.Grid
end
