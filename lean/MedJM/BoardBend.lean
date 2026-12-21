import BoardExchange

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

variable {a b u v r s x y z t : ℝ}

def atStep (a b t : ℝ) := blend (t/3) a b
def peak (t : ℝ) := min (min t (3-t)) 1

theorem uniq_blend (ne : a≠b) (e : blend t a b=blend r a b) : t=r := by
  have g : (t-r)*(b-a)=0 := by unfold blend at e;linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_right (sub_ne_zero.mpr ne.symm))

theorem uniq_step (ne : a≠b) (e : atStep a b t=atStep a b r) : t=r := by
  have := uniq_blend ne e
  linarith

@[simp] theorem step_zero (a b : ℝ) : atStep a b 0=a := by simp [atStep,blend]
@[simp] theorem step_end (a b : ℝ) : atStep a b 3=b := by unfold atStep blend; ring

theorem step_span (l : 0≤t) (g : t≤3) (a b : ℝ) : span a b (atStep a b t) :=
  between (by linarith : 0≤t/3) (by linarith) _ _

theorem step_join (a b i j t : ℝ) :
    blend t (atStep a b i) (atStep a b j)=atStep a b (blend t i j) := by
  unfold atStep blend;ring

def arc3 (x a b z w : ℝ) :=
  arc (x,a,z) (x,atStep a b 1,w) ∪
  arc (x,atStep a b 1,w) (x,atStep a b 2,w) ∪
  arc (x,b,z) (x,atStep a b 2,w)

def tent (x a b : ℝ) := arc3 x a b 0 1

def squeeze (a b z y : ℝ) := blend (z/3) y (a+b-y)
def shrink (x a b : ℝ) (u z y v : ℝ) :=
  (z=0 ∨ u≠x) ∧ y=v ∨ u=x ∧ 0≤z ∧ z≤1 ∧ v=squeeze a b z y

theorem shrink_safe (x a b : ℝ) : Safe (shrink x a b) := by
  have step (z : ℝ) (k : z≤1) : StrictMono (squeeze a b z) := by
    intro i j e
    unfold squeeze blend
    nlinarith [mul_pos (show 0<3-2*z by linarith) (sub_pos.mpr e)]
  rintro u z y v t w (⟨e,rfl⟩|⟨rfl,l,k,rfl⟩) (⟨f,rfl⟩|⟨h,g,j,rfl⟩)
  · exact ⟨id,id⟩
  · obtain rfl := e.resolve_right (not_not.mpr h)
    simp [squeeze,blend]
  · obtain rfl := f.resolve_right (not_not.mpr rfl)
    simp [squeeze,blend]
  exact ⟨fun h => (step _ k).monotone h, fun h => step _ k h⟩

theorem bend (x a b : ℝ) {A : Set V} (p : Poly A)
    (free : ∀ y z, (x,y,z)∈A → z=0) : Iso (A∪cap x a b) (A∪tent x a b) := by
  refine Wires.iso (d:=.Y) (.join (p.fixed ?_) (.join (.join (.Y ?_) (.Y ?_)) (.Y ?_)))
    (shrink_safe x a b)
  · intro u z y h
    refine .inl ⟨?_,rfl⟩
    by_cases e : u=x
    · subst u; exact .inl (free _ _ h)
    exact .inr e
  all_goals
    intro r l k
    simp only [stay]
    refine .inr ⟨rfl,?_,?_,?_⟩ <;> first | unfold squeeze atStep blend;ring | simp [blend,l,k]

end
end HardPetal.Board
