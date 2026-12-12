import ChartMove
namespace AmbientTriangle.Side
noncomputable section
set_option maxHeartbeats 2000000
def go0 (u v : ℝ) : ℝ := (1/2) + (max (min ((1/2)*(u - (0))) ((u - (0)) + (-1)*(v - (1/2)))) (min ((u - (0))) ((u - (0)) + (v - (1/2)))))
theorem go0PL : PL (fun w=>go0 w.2.1 w.2.2.1) :=
  (PL.c (1/2)).add (PL.hi (PL.lo (((PL.x.sub (PL.c (0))).scale (1/2))) (PL.add ((PL.x.sub (PL.c (0)))) (((PL.y.sub (PL.c (1/2))).scale (-1))))) (PL.lo ((PL.x.sub (PL.c (0)))) (PL.add ((PL.x.sub (PL.c (0)))) ((PL.y.sub (PL.c (1/2)))))))
def go1 (u v : ℝ) : ℝ := (1/2) + (max (min ((-1)*(u - (0)) + (v - (1/2))) ((-1)*(u - (0)) + (3)*(v - (1/2)))) (max (min ((-1)*(u - (0)) + (v - (1/2))) ((v - (1/2)))) (max (min ((v - (1/2))) ((u - (0)) + (v - (1/2)))) (min ((u - (0)) + (v - (1/2))) ((u - (0)) + (3)*(v - (1/2)))))))
theorem go1PL : PL (fun w=>go1 w.2.1 w.2.2.1) :=
  (PL.c (1/2)).add (PL.hi (PL.lo (PL.add (((PL.x.sub (PL.c (0))).scale (-1))) ((PL.y.sub (PL.c (1/2))))) (PL.add (((PL.x.sub (PL.c (0))).scale (-1))) (((PL.y.sub (PL.c (1/2))).scale (3))))) (PL.hi (PL.lo (PL.add (((PL.x.sub (PL.c (0))).scale (-1))) ((PL.y.sub (PL.c (1/2))))) ((PL.y.sub (PL.c (1/2))))) (PL.hi (PL.lo ((PL.y.sub (PL.c (1/2)))) (PL.add ((PL.x.sub (PL.c (0)))) ((PL.y.sub (PL.c (1/2)))))) (PL.lo (PL.add ((PL.x.sub (PL.c (0)))) ((PL.y.sub (PL.c (1/2))))) (PL.add ((PL.x.sub (PL.c (0)))) (((PL.y.sub (PL.c (1/2))).scale (3))))))))
theorem go0Piece (u v : ℝ) (h : 0 ≤ (1/2)*(u - (0)) + (-1)*(v - (1/2)) ∧ 0 ≤ (-1/2)*(u - (0)) + (-1)*(v - (1/2))) :
    (go0 u v,go1 u v) = ((1/2) + ((1/2)*(u - (0))), (1/2) + ((v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [go0,go1] <;> grind
theorem go1Piece (u v : ℝ) (h : 0 ≤ (1/2)*(u - (0)) + (v - (1/2)) ∧ 0 ≤ (-1/2)*(v - (1/2))) :
    (go0 u v,go1 u v) = ((1/2) + ((u - (0)) + (v - (1/2))), (1/2) + ((u - (0)) + (3)*(v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [go0,go1] <;> grind
theorem go2Piece (u v : ℝ) (h : 0 ≤ (1/2)*(v - (1/2)) ∧ 0 ≤ (1/2)*(u - (0))) :
    (go0 u v,go1 u v) = ((1/2) + ((u - (0))), (1/2) + ((u - (0)) + (v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [go0,go1] <;> grind
theorem go3Piece (u v : ℝ) (h : 0 ≤ (-1/2)*(u - (0)) ∧ 0 ≤ (1/2)*(v - (1/2))) :
    (go0 u v,go1 u v) = ((1/2) + ((u - (0))), (1/2) + ((-1)*(u - (0)) + (v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [go0,go1] <;> grind
theorem go4Piece (u v : ℝ) (h : 0 ≤ (-1/2)*(v - (1/2)) ∧ 0 ≤ (-1/2)*(u - (0)) + (v - (1/2))) :
    (go0 u v,go1 u v) = ((1/2) + ((u - (0)) + (-1)*(v - (1/2))), (1/2) + ((-1)*(u - (0)) + (3)*(v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [go0,go1] <;> grind
theorem covergo (u v : ℝ) : (0 ≤ (1/2)*(u - (0)) + (-1)*(v - (1/2)) ∧ 0 ≤ (-1/2)*(u - (0)) + (-1)*(v - (1/2))) ∨ (0 ≤ (1/2)*(u - (0)) + (v - (1/2)) ∧ 0 ≤ (-1/2)*(v - (1/2))) ∨ (0 ≤ (1/2)*(v - (1/2)) ∧ 0 ≤ (1/2)*(u - (0))) ∨ (0 ≤ (-1/2)*(u - (0)) ∧ 0 ≤ (1/2)*(v - (1/2))) ∨ (0 ≤ (-1/2)*(v - (1/2)) ∧ 0 ≤ (-1/2)*(u - (0)) + (v - (1/2))) := by
  grind
def back0 (u v : ℝ) : ℝ := (0) + (max (min ((u - (1/2))) ((3/2)*(u - (1/2)) + (1/2)*(v - (1/2)))) (min ((3/2)*(u - (1/2)) + (-1/2)*(v - (1/2))) ((2)*(u - (1/2)))))
theorem back0PL : PL (fun w=>back0 w.2.1 w.2.2.1) :=
  (PL.c (0)).add (PL.hi (PL.lo ((PL.x.sub (PL.c (1/2)))) (PL.add (((PL.x.sub (PL.c (1/2))).scale (3/2))) (((PL.y.sub (PL.c (1/2))).scale (1/2))))) (PL.lo (PL.add (((PL.x.sub (PL.c (1/2))).scale (3/2))) (((PL.y.sub (PL.c (1/2))).scale (-1/2)))) (((PL.x.sub (PL.c (1/2))).scale (2)))))
def back1 (u v : ℝ) : ℝ := (1/2) + (max (min ((-1)*(u - (1/2)) + (v - (1/2))) (min ((-1/2)*(u - (1/2)) + (1/2)*(v - (1/2))) (min ((v - (1/2))) ((1/2)*(u - (1/2)) + (1/2)*(v - (1/2)))))) (max (min ((-1)*(u - (1/2)) + (v - (1/2))) (min ((v - (1/2))) ((u - (1/2)) + (v - (1/2))))) (min ((-1/2)*(u - (1/2)) + (1/2)*(v - (1/2))) (min ((v - (1/2))) (min ((1/2)*(u - (1/2)) + (1/2)*(v - (1/2))) ((u - (1/2)) + (v - (1/2))))))))
theorem back1PL : PL (fun w=>back1 w.2.1 w.2.2.1) :=
  (PL.c (1/2)).add (PL.hi (PL.lo (PL.add (((PL.x.sub (PL.c (1/2))).scale (-1))) ((PL.y.sub (PL.c (1/2))))) (PL.lo (PL.add (((PL.x.sub (PL.c (1/2))).scale (-1/2))) (((PL.y.sub (PL.c (1/2))).scale (1/2)))) (PL.lo ((PL.y.sub (PL.c (1/2)))) (PL.add (((PL.x.sub (PL.c (1/2))).scale (1/2))) (((PL.y.sub (PL.c (1/2))).scale (1/2))))))) (PL.hi (PL.lo (PL.add (((PL.x.sub (PL.c (1/2))).scale (-1))) ((PL.y.sub (PL.c (1/2))))) (PL.lo ((PL.y.sub (PL.c (1/2)))) (PL.add ((PL.x.sub (PL.c (1/2)))) ((PL.y.sub (PL.c (1/2))))))) (PL.lo (PL.add (((PL.x.sub (PL.c (1/2))).scale (-1/2))) (((PL.y.sub (PL.c (1/2))).scale (1/2)))) (PL.lo ((PL.y.sub (PL.c (1/2)))) (PL.lo (PL.add (((PL.x.sub (PL.c (1/2))).scale (1/2))) (((PL.y.sub (PL.c (1/2))).scale (1/2)))) (PL.add ((PL.x.sub (PL.c (1/2)))) ((PL.y.sub (PL.c (1/2))))))))))
theorem back0Piece (u v : ℝ) (h : 0 ≤ (1/2)*(u - (1/2)) + (-1/2)*(v - (1/2)) ∧ 0 ≤ (-1/2)*(u - (1/2)) + (-1/2)*(v - (1/2))) :
    (back0 u v,back1 u v) = ((0) + ((2)*(u - (1/2))), (1/2) + ((v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [back0,back1] <;> grind
theorem back1Piece (u v : ℝ) (h : 0 ≤ (1/2)*(u - (1/2)) + (1/2)*(v - (1/2)) ∧ 0 ≤ (1/2)*(u - (1/2)) + (-1/2)*(v - (1/2))) :
    (back0 u v,back1 u v) = ((0) + ((3/2)*(u - (1/2)) + (-1/2)*(v - (1/2))), (1/2) + ((-1/2)*(u - (1/2)) + (1/2)*(v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [back0,back1] <;> grind
theorem back2Piece (u v : ℝ) (h : 0 ≤ (-1/2)*(u - (1/2)) + (1/2)*(v - (1/2)) ∧ 0 ≤ (1/2)*(u - (1/2))) :
    (back0 u v,back1 u v) = ((0) + ((u - (1/2))), (1/2) + ((-1)*(u - (1/2)) + (v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [back0,back1] <;> grind
theorem back3Piece (u v : ℝ) (h : 0 ≤ (-1/2)*(u - (1/2)) ∧ 0 ≤ (1/2)*(u - (1/2)) + (1/2)*(v - (1/2))) :
    (back0 u v,back1 u v) = ((0) + ((u - (1/2))), (1/2) + ((u - (1/2)) + (v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [back0,back1] <;> grind
theorem back4Piece (u v : ℝ) (h : 0 ≤ (-1/2)*(u - (1/2)) + (-1/2)*(v - (1/2)) ∧ 0 ≤ (-1/2)*(u - (1/2)) + (1/2)*(v - (1/2))) :
    (back0 u v,back1 u v) = ((0) + ((3/2)*(u - (1/2)) + (1/2)*(v - (1/2))), (1/2) + ((1/2)*(u - (1/2)) + (1/2)*(v - (1/2)))) := by
  obtain ⟨hL,hR⟩ := h
  apply Prod.ext <;> dsimp [back0,back1] <;> grind
theorem coverback (u v : ℝ) : (0 ≤ (1/2)*(u - (1/2)) + (-1/2)*(v - (1/2)) ∧ 0 ≤ (-1/2)*(u - (1/2)) + (-1/2)*(v - (1/2))) ∨ (0 ≤ (1/2)*(u - (1/2)) + (1/2)*(v - (1/2)) ∧ 0 ≤ (1/2)*(u - (1/2)) + (-1/2)*(v - (1/2))) ∨ (0 ≤ (-1/2)*(u - (1/2)) + (1/2)*(v - (1/2)) ∧ 0 ≤ (1/2)*(u - (1/2))) ∨ (0 ≤ (-1/2)*(u - (1/2)) ∧ 0 ≤ (1/2)*(u - (1/2)) + (1/2)*(v - (1/2))) ∨ (0 ≤ (-1/2)*(u - (1/2)) + (-1/2)*(v - (1/2)) ∧ 0 ≤ (-1/2)*(u - (1/2)) + (1/2)*(v - (1/2))) := by
  grind
theorem goInv (u v : ℝ) : (back0 (go0 u v) (go1 u v),back1 (go0 u v) (go1 u v))=(u,v) := by
  rcases covergo u v with h|h|h|h|h
  · have a := go0Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [back0Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have a := go1Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [back1Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have a := go2Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [back2Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have a := go3Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [back3Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have a := go4Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [back4Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
theorem backInv (u v : ℝ) : (go0 (back0 u v) (back1 u v),go1 (back0 u v) (back1 u v))=(u,v) := by
  rcases coverback u v with h|h|h|h|h
  · have a := back0Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [go0Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have a := back1Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [go1Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have a := back2Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [go2Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have a := back3Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [go3Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have a := back4Piece u v h
    obtain ⟨ha,hb⟩ := Prod.mk.inj a
    rw [ha,hb]
    rw [go4Piece _ _ (by obtain ⟨hL,hR⟩ := h; constructor <;> linarith)]
    apply Prod.ext <;> dsimp <;> ring
def chart : Chart where
  map := { toFun := fun p=>(go0 p.1 p.2.1,go1 p.1 p.2.1,p.2.2), invFun := fun p=>(back0 p.1 p.2.1,back1 p.1 p.2.1,p.2.2),
           left_inv := fun p=>by obtain ⟨x,y,z⟩ := p; obtain ⟨a,b⟩ := Prod.mk.inj (goInv x y); exact Prod.ext a (Prod.ext b rfl)
           right_inv := fun p=>by obtain ⟨x,y,z⟩ := p; obtain ⟨a,b⟩ := Prod.mk.inj (backInv x y); exact Prod.ext a (Prod.ext b rfl)
           continuous_toFun := (go0PL.cont.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id)).prodMk ((go1PL.cont.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id)).prodMk (continuous_snd.comp continuous_snd))
           continuous_invFun := (back0PL.cont.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id)).prodMk ((back1PL.cont.comp ((continuous_const (y := (0:ℝ))).prodMk continuous_id)).prodMk (continuous_snd.comp continuous_snd)) }
  forward := ⟨PL.time,go0PL,go1PL,PL.z⟩
  backward := ⟨PL.time,back0PL,back1PL,PL.z⟩
theorem baseSpec (u v : ℝ) : (|back0 u v|≤1 ∧ back1 u v=0) ↔ (v=0 ∧ 0≤u ∧ u≤1) := by
  rcases coverback u v with h|h|h|h|h
  · obtain ⟨a,b⟩ := Prod.mk.inj (back0Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back1Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back2Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back3Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back4Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
theorem roofSpec (u v : ℝ) : (|back0 u v|≤1 ∧ back1 u v=1-|back0 u v|) ↔ ((u=0 ∨ u=1 ∨ v=1) ∧ 0≤u ∧ u≤1 ∧ 0≤v ∧ v≤1) := by
  rcases coverback u v with h|h|h|h|h
  · obtain ⟨a,b⟩ := Prod.mk.inj (back0Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back1Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back2Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back3Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back4Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
theorem diskSpec (u v : ℝ) : (|back0 u v|≤1 ∧ 0≤back1 u v ∧ back1 u v≤1-|back0 u v|) ↔ (0≤u ∧ u≤1 ∧ 0≤v ∧ v≤1) := by
  rcases coverback u v with h|h|h|h|h
  · obtain ⟨a,b⟩ := Prod.mk.inj (back0Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back1Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back2Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back3Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
  · obtain ⟨a,b⟩ := Prod.mk.inj (back4Piece u v h)
    rw [a,b]; obtain ⟨hL,hR⟩ := h; rw [abs_eq_max_neg]; grind
theorem tipA : |back0 (0:ℝ) (0:ℝ)|=1 := by norm_num [back0]
theorem tipB : |back0 (1:ℝ) (0:ℝ)|=1 := by norm_num [back0]
end
end AmbientTriangle.Side
