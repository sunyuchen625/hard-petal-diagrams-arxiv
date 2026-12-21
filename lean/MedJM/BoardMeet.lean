import BoardTour

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open ReturnGrid (Step Polygon EdgeIndex Param idx joinRel)
variable {n i j : ℕ} {x y : Labels} {a b t : ℝ}

theorem Row.next_eq (r : Row (2*n+1) x) (l : i<2*n+1) (m : j<2*n+1) :
    x (i+1)=x j → ReturnGrid.next n i=(j:ℤ) := by
  intro e
  rw [←r.closed (i+1) l] at e
  rw [step_eq l,r.uniq (Nat.mod_lt _ (by omega)) m e]

def bounds (x y : Labels) (i : ℕ) (a b c : ℝ) : Step → Prop
  | .up => a=x i ∧ b=y i
  | .acrossY => a=x i ∧ c=1
  | .down => a=x i ∧ b=y (i+1)
  | .acrossX => b=y (i+1) ∧ c=0

theorem on_bounds {p : V} {s : Step} (u : p∈edgesAt x y i s) :
    bounds x y i p.1 p.2.1 p.2.2 s := by
  cases s <;> simp only [edgesAt,post,stop,interp] at u <;>
    obtain ⟨_,_,_,rfl⟩ := u <;> simp [bounds]

set_option maxHeartbeats 1200000 in
theorem contacts (r : Row (2*n+1) x) (s : Row (2*n+1) y) (h : 1≤n)
    (i j : EdgeIndex n) (p : V) (e : p∈edgesAt x y i.1 i.2)
    (f : p∈edgesAt x y j.1 j.2) :
    i=j ∨
    ReturnGrid.following n (idx i).1 i.2=idx j ∧ p=stop x y i.1 i.2 ∨
    ReturnGrid.following n (idx j).1 j.2=idx i ∧ p=stop x y j.1 j.2 := by
  obtain ⟨⟨a,l⟩,u⟩ := i
  obtain ⟨⟨b,k⟩,v⟩ := j
  obtain ⟨c,d,z⟩ := p
  have w := on_bounds e
  have g := on_bounds f
  have x₀ := r.uniq l k
  have y₀ := s.of_succ l k
  have y₁ := s.next_eq l k
  have y₂ := s.next_eq k l
  have z₁ : y (a+1)=y b → x (a+1)=x b := by
    intro t
    have := y₁ t;rw [step_eq l,Int.natCast_inj] at this
    rw [←r.closed (a+1) l,this]
  have z₂ : y (b+1)=y a → x (b+1)=x a := by
    intro t
    have := y₂ t;rw [step_eq k,Int.natCast_inj] at this
    rw [←r.closed (b+1) k,this]
  have i := s.consec h l
  have j := s.consec h k
  clear e f
  cases u <;> cases v <;>
    simp only [bounds,idx,stop,ReturnGrid.following,Prod.mk.injEq,Fin.mk.injEq] at w g ⊢ <;>
    (as_aux_lemma => grind)

end
end HardPetal.Board
