module

public import GridBase

@[expose] public section
namespace Mirror.Grid

theorem bounds {n : ℕ} (hn : 0 < n) {t x y : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (pt : Point n t x y) : Inside t x y := by
  obtain ⟨h1,h2⟩ := node_bounds hn (show 0 ≤ R t by unfold R; linarith) pt.1
  exact ⟨h1,h2,node_bounds hn ht pt.2⟩

theorem stationary {t x y : ℝ} (pt : Inside t x y)
    (h : 2*(x+R t) ≤ t-y) : A t x y := by
  obtain ⟨l,u,m,q⟩ := pt
  exact ⟨l,u,by linarith,by linarith⟩

theorem bottom_up {d x y : ℝ} (p : Params d) (pt : Inside 0 x y) :
    Pf d 0 x y := by
  obtain ⟨l,u,m,q⟩ := pt
  have hy : y = 0 := by linarith
  subst y
  have hp : 0 ≤ a d := by linarith [p.la]
  have hd := p.pos
  have hu := p.size
  have ha : 0 ≤ 1-a d := by linarith [p.ua]
  have b1 := mul_le_mul_of_nonneg_left l hp
  have b2 := mul_le_mul_of_nonneg_left u hp
  have b3 := mul_le_mul_of_nonneg_left l ha
  have b4 := mul_le_mul_of_nonneg_left u ha
  unfold Pf Legal Inside
  unfold a R at *
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

set_option maxHeartbeats 1500000 in
theorem small_up {d t x y : ℝ} (p : Params d) (ht : 0 ≤ t) (htd : t ≤ d)
    (pt : Inside t x y) (edge : -R t+27*d ≤ x) :
    Pf d t x y := by
  obtain ⟨_,u,m,q⟩ := pt
  have hd := p.pos
  have hu := p.size
  have ha := p.la
  have hA := p.ua
  have hK := p.ku
  have hp : 0 ≤ a d := by linarith
  have hn : 0 ≤ 1-a d := by linarith
  have hb : 0 ≤ 1+a d := by linarith
  have hR : 0 ≤ R t := by unfold R; linarith
  have hkt : K d*t ≤ 21/10*d := by
    exact mul_le_mul p.ku htd ht (by norm_num)
  have hk0 := mul_nonneg p.ka.le ht
  have ht1 := mul_le_mul_of_nonneg_left htd hd.le
  have lower : -R (t+d) ≤ -a d*x-(1+a d)*y+a d*K d*t := by
    have link : (1+a d)*t-a d*K d*t = (K d*t)*(d/9) := by
      have z := congrArg (fun v : ℝ => v*t) p.eq
      unfold a at *
      linarith only [z]
    have r : R t-a d*R t=d*(1-t) := by unfold R a; ring
    have x1 := mul_le_mul_of_nonneg_left u hp
    have y1 := mul_le_mul_of_nonneg_left q hb
    have h5 := mul_le_mul_of_nonneg_right hkt hd.le
    have h6 := mul_le_mul_of_nonneg_left hu hd.le
    unfold R at *
    linarith only [link,r,x1,y1,h5,h6,hd,ht1]
  have upper : -a d*x-(1+a d)*y+a d*K d*t ≤ R (t+d) := by
    have x1 := mul_le_mul_of_nonneg_left edge hp
    have x2 := mul_le_mul_of_nonneg_right ha hd.le
    have x3 := mul_le_mul_of_nonneg_right (show a d ≤ 1 by linarith) hR
    have y1 := mul_le_mul_of_nonneg_left m hb
    have y2 := mul_le_mul (show 1+a d ≤ 2 by linarith) htd ht (by norm_num)
    have y3 := mul_le_mul (show a d ≤ 1 by linarith) hkt hk0 (by norm_num)
    unfold R at *
    linarith only [x1,x2,x3,y1,y2,y3,hd]
  have vl : - (t+d) ≤ -(1-a d)*x+a d*y+(1-a d)*K d*t := by
    have r : (1-a d)*R t=d*(1-t) := by unfold R a; ring
    linarith only [r,mul_le_mul_of_nonneg_left u hn,mul_le_mul_of_nonneg_left m hp,
      mul_nonneg hn hk0,mul_nonneg hn ht,mul_nonneg hd.le ht]
  have vu : -(1-a d)*x+a d*y+(1-a d)*K d*t ≤ t+d := by
    have r : (1-a d)*R t=d*(1-t) := by unfold R a; ring
    linarith only [r,mul_le_mul_of_nonneg_left edge hn,mul_le_mul_of_nonneg_left q hp,
      mul_le_mul_of_nonneg_left hkt hn,mul_nonneg hn ht,mul_nonneg hd.le ht,
      mul_nonneg hn hd.le]
  exact ⟨by linarith,by linarith,lower,upper,vl,vu⟩

theorem small_down {d t x y : ℝ} (p : Params d) (ht : 0 ≤ t) (htd : t ≤ d)
    (pt : Inside t x y) (hl : -R t+2*t ≤ x) (hu : x ≤ R t-27*d) :
    Mr d t x y := by
  obtain ⟨_,_,m,q⟩ := pt
  have ds := p.ds
  have us := p.us
  have hd := p.pos
  have hs := p.size
  unfold Mr Legal Inside
  unfold R at *
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem right_down {d t y : ℝ} (p : Params d) (ht : 0 ≤ t) (htd : t ≤ d)
    (m : -t ≤ y) (q : y ≤ t) : Nr d t (R t) y := by
  have h := p.ds
  have lo := p.se
  have hi := p.ue
  have hs := p.size
  unfold Nr Legal Inside R
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem low_forward {n : ℕ} (hn : 0 < n) {t x y : ℝ} (ht : 0 < t)
    (htd : t ≤ mesh n) (pt : Point n t x y) :
    A t x y ∨ Pf (mesh n) t x y := by
  have p := (grid_size hn).1
  have hu := p.size
  have hi := bounds hn ht.le (by linarith) pt
  rcases (node_margin hn (show 27/32 ≤ R t by unfold R; linarith) pt.1).1 with h|h
  · exact Or.inl (stationary hi (by linarith [hi.2.2.2]))
  · exact Or.inr (small_up p ht.le htd hi h)

theorem low_reverse {n : ℕ} (hn : 0 < n) {x y : ℝ} (pt : Point n (mesh n) x y) :
    A (mesh n) x y ∨ Mr (mesh n) (mesh n) x y ∨ Nr (mesh n) (mesh n) x y := by
  have p := (grid_size hn).1
  have hu := p.size
  have hi := bounds hn p.pos.le (by linarith) pt
  obtain ⟨l,u⟩ := node_margin hn (show 27/32 ≤ R (mesh n) by unfold R; linarith) pt.1
  rcases l with h|h
  · exact Or.inl (stationary hi (by linarith [hi.2.2.2]))
  rcases u with h'|h'
  · rw [h']
    exact Or.inr (Or.inr (right_down p p.pos.le le_rfl hi.2.2.1 hi.2.2.2))
  · exact Or.inr (Or.inl (small_down p p.pos.le le_rfl hi (by linarith [p.pos]) h'))

theorem bottom {n : ℕ} (hn : 0 < n) {x y : ℝ} (pt : Point n 0 x y) :
    Pf (mesh n) 0 x y ∧ (Mr (mesh n) 0 x y ∨ Nr (mesh n) 0 x y) := by
  have p := (grid_size hn).1
  have hi := bounds hn le_rfl (by norm_num) pt
  refine ⟨bottom_up p hi,?_⟩
  rcases (node_margin hn (show 27/32 ≤ R 0 by norm_num [R]) pt.1).2 with h|h
  · rw [h]
    exact Or.inr (right_down p le_rfl p.pos.le hi.2.2.1 hi.2.2.2)
  · exact Or.inl (small_down p le_rfl p.pos.le hi (by linarith [hi.1]) h)

end Mirror.Grid
end
