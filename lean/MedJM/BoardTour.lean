import BoardSound

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open ReturnGrid (Step Polygon EdgeIndex Param idx joinRel)
variable {n i j : ℕ} {x y : Labels} {a b t : ℝ}

def post (x y : Labels) (i : ℕ) : Step → V
  | .up => (x i,y i,0)
  | .acrossY => (x i,y i,1)
  | .down => (x i,y (i+1),1)
  | .acrossX => (x i,y (i+1),0)

def stop (x y : Labels) (i : ℕ) : Step → V
  | .up => (x i,y i,1)
  | .acrossY => (x i,y (i+1),1)
  | .down => (x i,y (i+1),0)
  | .acrossX => (x (i+1),y (i+1),0)

def edgesAt (x y : Labels) (i : ℕ) (s : Step) := arc (post x y i s) (stop x y i s)
def walk (x y : Labels) (v : Param n) :=
  Path.segment (post x y v.1.1.val v.1.2) (stop x y v.1.1.val v.1.2) v.2

theorem step_eq (l : i<2*n+1) : ReturnGrid.next n i=(((i+1)%(2*n+1):ℕ):ℤ) :=
  Warp.Linear.next_index rfl l

theorem attach (r : Row (2*n+1) x) (s : Row (2*n+1) y) {a b : EdgeIndex n}
    (e : ReturnGrid.following n (idx a).1 (idx a).2=idx b) :
    stop x y a.1.val a.2=post x y b.1.val b.2 := by
  obtain ⟨⟨i,l⟩,v⟩ := a
  obtain ⟨⟨j,m⟩,w⟩ := b
  cases v <;> simp only [idx,ReturnGrid.following,step_eq l,Prod.mk.injEq,Int.natCast_inj] at e
  all_goals
    obtain ⟨rfl,rfl⟩ := e
    simp only [post,stop,r.closed _ l,s.closed _ l]

theorem linked (r : Row (2*n+1) x) (s : Row (2*n+1) y) (a b : Param n) (h : joinRel n a b) :
    walk x y a=walk x y b := by
  obtain ⟨e,l,k⟩ := h
  simp [walk,l,k,attach r s e]

def trace (r : Row (2*n+1) x) (s : Row (2*n+1) y) : Polygon n → V :=
  Quot.lift (walk x y) (linked r s)

theorem on_trip (x y : Labels) (a : Param n) :
    walk x y a∈edgesAt x y a.1.1.val a.1.2 := by
  rw [edgesAt,arc,←Path.range_segment];exact ⟨_,rfl⟩

theorem Row.consec (r : Row (2*n+1) x) (h : 1≤n) (l : i<2*n+1) :
    x i≠x (i+1) := by
  intro e
  rw [←r.closed (i+1) l] at e
  have u := r.uniq l (Nat.mod_lt _ (by omega)) e
  rcases (show i+1≤2*n+1 from l).eq_or_lt with p|p
  · rw [p,Nat.mod_self] at u;omega
  rw [Nat.mod_eq_of_lt p] at u;omega

theorem segment_inj (r : Row (2*n+1) x) (s : Row (2*n+1) y) (h : 1≤n)
    (a : EdgeIndex n) :
    Function.Injective (Path.segment (post x y a.1.val a.2) (stop x y a.1.val a.2)) := by
  apply Path.segment_injective_of_ne
  obtain ⟨⟨i,l⟩,w⟩ := a
  cases w <;> simp [post,stop,r.consec h l,s.consec h l]

end
end HardPetal.Board
