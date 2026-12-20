import WarpStretch

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

/-- The inward face of the rectangular return lies at z=1. A
strand passing outside it reaches z=0. Read y from left to right
and x upwards, so a downward overpass gives the positive letter. -/
def gap (a b : ℝ) := rail 0 1 a b ∪ rail 2 1 a b

def fromLane (s : Bool) : ℝ := if s then 2 else 0

def tile (t : ℝ) (s : Bool) :=
  bar (fromLane s) (fromLane (!s)) t 1 ∪
    arc (fromLane (!s),t-1,1) (fromLane s,t+1,1)

abbrev Schedule := List (ℝ × Bool)

def route (r : ℝ) : ℝ → Schedule → Set V
  | a, [] => gap a r
  | a, (t,s)::l => gap a (t-1) ∪ tile t s ∪ route r (t+1) l

def Spaced (r : ℝ) : ℝ → Schedule → Prop
  | a, [] => a<r
  | a, (t,_)::l => a<t-1 ∧ Spaced r (t+1) l

variable {a b c d : ℝ} {l k : Schedule}

theorem stretch_gap (p : a<b) (q : c<d) : Stretch a b c d (gap a b) (gap c d) := by
  let P : Graph := fun x y => ∃ r : ℝ, 0≤r ∧ r≤1 ∧ x=blend r a b ∧ y=blend r c d
  have h (x z : ℝ) : Wires .Y (graph P) (rail x z a b) (rail x z c d) :=
    Wires.Y (fun r i j => ⟨r,i,j,rfl,rfl⟩)
  refine ⟨P,⟨⟨0,le_rfl,zero_le_one,by simp [blend]⟩,⟨1,zero_le_one,le_rfl,
    by simp [blend]⟩,?_,?_⟩,(h ..).join (h ..),h⟩
  · rintro _ _ ⟨r,i,j,rfl,rfl⟩
    exact ⟨lo p.le i,hi p.le j⟩
  · rintro _ _ _ _ ⟨_,_,_,rfl,rfl⟩ ⟨_,_,_,rfl,rfl⟩
    exact Gate.top_order p q

theorem stretch_tile (a b : ℝ) (s : Bool) :
    Stretch (a-1) (a+1) (b-1) (b+1) (tile a s) (tile b s) := by
  let P : Graph := fun x y => a-1≤x ∧ x≤a+1 ∧ y=x-a+b
  have a₁ : Rising P (a-1) (a+1) (b-1) (b+1) := by
    constructor
    · unfold P; grind
    · unfold P; grind
    · exact fun _ _ h => ⟨h.1,h.2.1⟩
    · unfold P; grind
  have ord {u v : ℝ} (l : -1≤u) (k : u≤v) (h : v≤1) (x y z w : ℝ) :
      Wires .Y (graph P) (arc (x,a+u,z) (y,a+v,w)) (arc (x,b+u,z) (y,b+v,w)) := by
    apply Wires.Y
    intro r f g
    have t : a+u≤a+v := by linarith
    exact ⟨by linarith [lo t f],by linarith [hi t g],by unfold blend;ring⟩
  refine ⟨_,a₁,?_,?_⟩
  · unfold tile bar
    simp only [sub_eq_add_neg]
    repeat' apply Wires.join
    all_goals apply ord <;> norm_num
  · intro x z
    simp only [rail,sub_eq_add_neg]
    apply ord <;> norm_num

theorem stretch_route (h : Spaced b a l) (g : Spaced d c k)
    (w : l.map Prod.snd=k.map Prod.snd) :
    Stretch a b c d (route b a l) (route d c k) := by
  induction l generalizing a c k with
  | nil =>
    cases k
    · exact stretch_gap h g
    · simp at w
  | cons v l ih =>
    obtain ⟨t,s⟩ := v
    cases k with
    | nil => simp at w
    | cons u k =>
      obtain ⟨p,r⟩ := u
      simp only [List.map_cons,List.cons.injEq] at w
      obtain ⟨rfl,e⟩ := w
      rw [Spaced] at h g
      rw [route,route]
      exact ((stretch_gap h.1 g.1).join (stretch_tile t p s)).join (ih h.2 g.2 e)

theorem advance (a' : ℝ) (h : Spaced b a l) (f : a'≤a) :
    Spaced b a' l ∧ gap a' a ∪ route b a l=route b a' l := by
  have aux (t : ℝ) (u : a<t) : gap a' a ∪ gap a t=gap a' t := by
    unfold gap
    rw [divide 0 1 f u.le,divide 2 1 f u.le]
    ac_rfl
  cases l with
  | nil =>
    rw [Spaced] at h
    exact ⟨f.trans_lt h,aux _ h⟩
  | cons v l =>
    obtain ⟨t,s⟩ := v
    rw [Spaced] at h
    rw [Spaced,route,route,←union_assoc,←union_assoc,aux _ h.1]
    exact ⟨⟨f.trans_lt h.1,h.2⟩,rfl⟩

end
end HardPetal.Warp
