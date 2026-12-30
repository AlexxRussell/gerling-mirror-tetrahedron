module

public import GridLow

@[expose] public section
namespace Mirror.Grid

theorem top_reverse {d t x : ℝ} (p : Params d)
    (ht : 1-d ≤ t) (ht' : t ≤ 1)
    (l : -R t ≤ x) (u : x ≤ R t) :
    Pr d t x t := by
  have hd := p.pos
  have hs := p.size
  have ha : 0 ≤ a d := by linarith [p.la]
  have hb : 0 ≤ 1-a d := by linarith [p.ua]
  have hr : 0 ≤ R t := by unfold R; linarith
  have hkt : K d*(1-t) ≤ 9/10 := by
    have h := mul_le_mul p.ku (show 1-t ≤ 1/32 by linarith)
      (sub_nonneg.mpr ht') (by norm_num)
    linarith
  have h0 := mul_nonneg p.ka.le (sub_nonneg.mpr ht')
  have link : -(1+a d)*t+K d*(t-d) = -d*(K d*(1-t)) := by
    have z := congrArg (fun v : ℝ => v*t) p.eq
    linarith only [z]
  have hl : -R (t-d) ≤ -a d*x-(1+a d)*t+K d*(t-d) := by
    have h1 := mul_le_mul_of_nonneg_left u ha
    have h2 := mul_nonneg hb hr
    have h3 := mul_le_mul_of_nonneg_left hkt hd.le
    unfold R at *
    linarith only [h1,h2,h3,link]
  have hu : -a d*x-(1+a d)*t+K d*(t-d) ≤ R (t-d) := by
    have h1 := mul_le_mul_of_nonneg_left l ha
    have h2 := mul_nonneg hb hr
    have h3 := mul_nonneg hd.le h0
    unfold R at *
    linarith only [h1,h2,h3,link,hd]
  have hz : -(t-d) ≤ -(1-a d)*x+a d*t := by
    have h1 := mul_le_mul_of_nonneg_left u hb
    have h2 := mul_le_mul_of_nonneg_left (show R t ≤ 1/10 by unfold R; linarith) hb
    have h3 := mul_le_mul p.la (show 9/10 ≤ t by linarith) (by norm_num) ha
    linarith [p.la]
  have hw : -(1-a d)*x+a d*t ≤ t-d := by
    have h1 := mul_le_mul_of_nonneg_left l hb
    have h2 := mul_le_mul_of_nonneg_left (show 18/19 ≤ t by linarith) hd.le
    unfold R a at *
    linarith only [h1,h2]
  exact ⟨by linarith,by linarith,hl,hu,hz,hw⟩

theorem top_forward {d x : ℝ} (p : Params d)
    (l : -R (1-d) ≤ x) (u : x ≤ R (1-d)) : Nf d (1-d) x (1-d) := by
  have hd := p.pos
  have hs := p.size
  have he := p.ue
  have he' := p.ds.trans p.se
  unfold Nf Legal Inside R
  unfold R at l u
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem high {n : ℕ} (hn : 0 < n) {x y t : ℝ} (ht : 1-mesh n ≤ t) (ht' : t ≤ 1)
    (pt : Point n t x y) : A t x y ∨ (y=t ∧ -R t ≤ x ∧ x ≤ R t) := by
  have p := (grid_size hn).1
  have hu := p.size
  have hp := p.pos
  have hi := bounds hn (by linarith) ht' pt
  rcases (node_margin hn (show 27/32 ≤ t by linarith) pt.2).2 with h|h
  · exact Or.inr ⟨h,hi.1,hi.2.1⟩
  · left
    apply stationary hi
    have hx := hi.2.1
    unfold R at *
    linarith

theorem high_reverse {n : ℕ} (hn : 0 < n) {x y t : ℝ} (ht : 1-mesh n ≤ t) (ht' : t ≤ 1)
    (pt : Point n t x y) : A t x y ∨ Pr (mesh n) t x y := by
  rcases high hn ht ht' pt with h|⟨h,l,u⟩
  · exact Or.inl h
  · subst y
    exact Or.inr (top_reverse (grid_size hn).1 ht ht' l u)

theorem high_forward {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (pt : Point n (1-mesh n) x y) :
    A (1-mesh n) x y ∨ Nf (mesh n) (1-mesh n) x y := by
  have p := (grid_size hn).1
  rcases high hn le_rfl (by linarith [p.pos]) pt with h|⟨h,l,u⟩
  · exact Or.inl h
  · subst y
    exact Or.inr (top_forward p l u)

theorem top {n : ℕ} (hn : 0 < n) {x y : ℝ} (pt : Point n 1 x y) : A 1 x y := by
  have hi := bounds hn (by norm_num) le_rfl pt
  apply stationary hi
  obtain ⟨l,u,m,q⟩ := hi
  unfold R at *
  linarith

end Mirror.Grid
end
