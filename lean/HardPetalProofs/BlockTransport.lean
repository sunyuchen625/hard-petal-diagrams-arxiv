import BlockSymmetry
/-! Moving an exchange past a change of cuts, including the output word. -/
namespace HardPetal.Block
open HardPetal.Chords HardPetal.Omega
variable {a b c d x y z N : Nat} {p q u v : Word}

theorem Frame.swap_alt (h : Frame N a b c d) : sw a b c d = sw c d a b := by
  funext i
  have j := h.ac
  have k := h.ad
  have l := h.bc
  have s := h.bd
  unfold sw
  grind

theorem Frame.swap_flip (h : Frame N a b c d) : sw a b c d = sw d c b a := by
  funext i
  have j := h.ac
  have k := h.ad
  have l := h.bc
  have s := h.bd
  unfold sw
  grind

theorem sw_map (h : Frame N a b c d) (f : Nat → Nat)
    (inj : ∀ i, i<N → (f x = f i ↔ x=i)) :
    f (sw a b c d x) = sw (f a) (f b) (f c) (f d) (f x) := by
  simp only [sw,inj _ h.ha,inj _ h.hb,inj _ h.hc,inj _ h.hd]
  split <;> first | rfl | split <;> first | rfl | split <;> first | rfl | split <;> rfl

theorem rotated (hp : IsPetalWord p) :
    rotHeight p = p.map (inc p.length) := by
  unfold rotHeight; apply List.map_congr_left
  intro x hx; exact (modular (hp.mem_lt hx)).symm

theorem rotate_data (hp : IsPetalWord p) (h : Frame p.length a b c d)
    (t : test p a b c d) :
    let f := inc p.length
    Frame (rotHeight p).length (f a) (f b) (f c) (f d) ∧
    test (rotHeight p) (f a) (f b) (f c) (f d) ∧
    rotHeight (p.map (sw a b c d)) = (rotHeight p).map (sw (f a) (f b) (f c) (f d)) := by
  dsimp only
  refine ⟨by rw [rotHeight_length]; exact h.turn,?_,?_⟩
  · rw [rotated hp]; unfold test at *
    apply t.map
    intro x hx y hy k
    simp only [colors,Prod.mk.injEq] at k ⊢
    exact ⟨mark_turn h.ha h.hd (hp.mem_lt hx) (hp.mem_lt hy) k.1,
      mark_turn h.hb h.hc (hp.mem_lt hx) (hp.mem_lt hy) k.2⟩
  · rw [rotated hp,rotHeight,List.length_map,List.map_map,List.map_map]
    apply List.map_congr_left
    intro x hx
    have he := hp.mem_lt hx
    have he' : sw a b c d x < p.length := by
      unfold sw; repeat' split
      all_goals first | exact h.ha | exact h.hb | exact h.hc | exact h.hd | exact he
    exact (modular he').symm.trans (sw_map h _ fun i hi => inc_inj he hi)

theorem circleX.turn (hp : IsPetalWord p) (h : circleX p q) :
    circleX (rotHeight p) (rotHeight q) := by
  obtain ⟨_,_,_,_,fr,t,rfl⟩ := h
  exact ⟨_,_,_,_,rotate_data hp fr t⟩

theorem circleX.flip (hp : IsPetalWord p) (h : circleX p q) :
    circleX (symWord p) (symWord q) := by
  obtain ⟨a,b,c,d,fr,t,rfl⟩ := h
  let f := fun x => p.length-1-x
  refine ⟨f d,f c,f b,f a,by rw [symWord_length]; exact fr.flip,?_,?_⟩
  · unfold test at *
    apply possible.flip hp t
    intro x hx y hy k
    simp only [colors,Prod.mk.injEq] at k ⊢
    exact ⟨mark_flip fr.ha fr.hd (hp.mem_lt hx) (hp.mem_lt hy) k.1,
      mark_flip fr.hb fr.hc (hp.mem_lt hx) (hp.mem_lt hy) k.2⟩
  · simp only [symWord,List.length_map,← List.map_reverse,List.map_map]
    apply List.map_congr_left
    intro x hx
    have e := hp.mem_lt (List.mem_reverse.mp hx)
    have g := sw_map (x:=x) fr f (fun i hi => by simp only [f]; omega)
    unfold f at g
    rw [← fr.flip.swap_flip] at g
    exact g

theorem circleX.cut (h : circleX p q) (hc : CyclicEq p u) :
    ∃ v, CyclicEq q v ∧ circleX u v := by
  obtain ⟨a,b,c,d,fr,t,rfl⟩ := h
  exact ⟨_,map_cut _ hc,a,b,c,d,by rw [← cyclicEq_length hc]; exact fr,
    possible.cut t hc,rfl⟩

theorem recut_transport (hp : IsPetalWord p) (h : circleX p q) (r : Recut p u) :
    ∃ v, Recut q v ∧ circleX u v := by
  induction r with
  | refl => exact ⟨q,.refl _,h⟩
  | cut _ c ih =>
    obtain ⟨w,hw,k⟩ := ih
    obtain ⟨v,hv,g⟩ := k.cut c
    exact ⟨_,hw.cut hv,g⟩
  | turn r ih =>
    obtain ⟨w,hw,k⟩ := ih
    exact ⟨_,hw.turn,k.turn (r.petal hp)⟩
  | flip r ih =>
    obtain ⟨w,hw,k⟩ := ih
    exact ⟨_,hw.flip,k.flip (r.petal hp)⟩

end HardPetal.Block
#print axioms HardPetal.Block.recut_transport
