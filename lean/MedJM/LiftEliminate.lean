import LiftBounds

/-! Finite elimination with a distinguished strict row.
An obstruction to solving a system would be a nonnegative combination
with all four coefficients zero and a violated constant inequality. -/
namespace HardPetal.Vertical
noncomputable section

def reduce (a : Form) (l : List Weights) : List Weights :=
  (l.filter fun w => a w=0) ++ (l.filter fun w => 0<a w).flatMap
    (fun u => (l.filter fun w => a w<0).map (join a u))

def Kernel (zero : List Form) (w : Weights) := Positive w ∧ ∀ g∈zero, g w=0

theorem reduced {l : List Weights} {z : List Form} (a : Form) (h : ∀ w∈l, Kernel z w) :
    ∀ w∈reduce a l, Kernel (a::z) w := by
  intro w hw
  simp only [reduce,List.mem_append,List.mem_filter,decide_eq_true_eq,List.mem_flatMap,
    List.mem_map] at hw
  rcases hw with ⟨m,eq⟩|⟨u,⟨mu,gu⟩,v,⟨mv,gv⟩,rfl⟩
  · exact ⟨(h w m).1, List.forall_mem_cons.mpr ⟨eq,(h w m).2⟩⟩
  · constructor
    · intro i
      exact add_nonneg (mul_nonneg (neg_nonneg.mpr gv.le) ((h u mu).1 i))
        (mul_nonneg gu.le ((h v mv).1 i))
    · intro g hg
      rw [join_apply]
      rcases List.mem_cons.mp hg with rfl|m
      · ring
      · simp [(h u mu).2 g m,(h v mv).2 g m]

def combine (b : Form) : List Form → List ℝ → Form
  | a::s,t::v => t • a + combine b s v
  | _,_ => b

theorem solve (b : Form) (c z : List Form) (l : List Weights)
    (h : ∀ w∈l, Kernel z w)
    (test : ∀ w, Kernel z w → (∀ g∈c, g w=0) → Good w (b w)) :
    ∃ v, v.length=c.length ∧ ∀ w∈l, Good w (combine b c v w) := by
  induction c generalizing z l with
  | nil => exact ⟨[],rfl,fun w m => test w (h w m) (by simp)⟩
  | cons a c ih =>
    obtain ⟨v,len,good⟩ := ih (a::z) (reduce a l) (reduced a h) (by
      rintro w ⟨p,e⟩ t
      obtain ⟨k,r⟩ := List.forall_mem_cons.mp e
      exact test w ⟨p,r⟩ (List.forall_mem_cons.mpr ⟨k,t⟩))
    obtain ⟨x,hx⟩ := pivot a (combine b c v) l (fun w m => (h w m).1) (by
      intro w mw ew
      exact good w (List.mem_append_left _ (List.mem_filter.mpr ⟨mw,decide_eq_true ew⟩))) (by
      intro u mu v mv gu gv
      exact good _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨u,List.mem_filter.mpr ⟨mu,decide_eq_true gu⟩,List.mem_map.mpr
          ⟨v,List.mem_filter.mpr ⟨mv,decide_eq_true gv⟩,rfl⟩⟩)))
    exact ⟨x::v,congrArg Nat.succ len,hx⟩

theorem four (x y z d b : Form) (l : List Weights)
    (pos : ∀ w∈l, Positive w)
    (test : ∀ w, Positive w → x w=0 → y w=0 → z w=0 → d w=0 → Good w (b w)) :
    ∃ a c e f : ℝ, ∀ w∈l, Good w (a*x w + (c*y w + (e*z w + (f*d w + b w)))) := by
  obtain ⟨v,len,h⟩ := solve b [x,y,z,d] [] l (fun w m => ⟨pos w m,by simp⟩) (by
    intro w p h
    exact test w p.1 (h x (by simp)) (h y (by simp)) (h z (by simp)) (h d (by simp)))
  rcases v with _|⟨a,_|⟨c,_|⟨e,_|⟨f,_|q⟩⟩⟩⟩ <;> simp at len
  exact ⟨a,c,e,f,h⟩

end
end HardPetal.Vertical
