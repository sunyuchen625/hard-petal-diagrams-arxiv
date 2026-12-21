import DrawingOrder

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

abbrev Node := ℤ × ℤ × ℤ
abbrev Edge := Node × Node
abbrev Lines := List Edge

noncomputable def here (p : Node) : V := (p.1/2,p.2.1/2,p.2.2/2)

noncomputable def line (e : Edge) := arc (here e.1) (here e.2)
noncomputable def shape (l : Lines) := ⋃ e∈l.toFinset, line e

theorem shape_mem {v : V} {l : Lines} :
    v∈shape l ↔ ∃ e∈l,v∈line e := by simp [shape]

theorem cons (e : Edge) (l : Lines) : shape (e::l)=line e∪shape l := by
  ext p; simp [shape_mem]

theorem tail (e : Edge) : shape [e]=line e := by ext; simp [shape_mem]

theorem append (l k : Lines) : shape (l++k)=shape l∪shape k := by
  ext p; simp [shape_mem];grind

def Point.vertex (p : Point) (d : Axis) (b : Bool) : Node :=
  let z := if b then p.w else p.z
  match d with
  | .X => (z,p.x,p.y)
  | .Y => (p.x,z,p.y)
  | .Z => (p.x,p.y,z)

def Wire.edge (d : Axis) (m : Bool) (e : Wire) : Edge := (e.a.vertex d m,e.b.vertex d m)

theorem edge_eq (e : Wire) (d : Axis) (b : Bool) :
    line (e.edge d b)=draw d b [e.strip] := by
  rw [singleton_draw]
  cases d <;> cases b <;> rfl

theorem stripes (l : List Wire) (d : Axis) (b : Bool) :
    shape (l.map (Wire.edge d b))=draw d b (l.map Wire.strip) := by
  induction l with
  | nil => ext; simp [shape_mem,draw_iff,Trace]
  | cons e l ih =>
    rw [List.map_cons,cons,edge_eq,ih,←draw_append,List.map_cons]
    rfl

def good (l : List Wire) : Bool := l.all fun a => l.all (safe a)

theorem ordered {l : List Wire} (s : good l=true) : Ordered (l.map Wire.strip) := by
  rintro p q ⟨a,x,u⟩ ⟨b,y,v⟩
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp x
  obtain ⟨e,k,rfl⟩ := List.mem_map.mp y
  exact compatible (List.all_eq_true.mp (List.all_eq_true.mp s c h) e k) _ _ u v

def join (d : Axis) (a b : Node) : Point :=
  match d with
  | .X => ⟨a.2.1,a.2.2,a.1,b.1⟩
  | .Y => ⟨a.1,a.2.2,a.2.1,b.2.1⟩
  | .Z => ⟨a.1,a.2.1,a.2.2,b.2.2⟩

def sweep (d : Axis) (x y : Lines) := x.zipWith
  (fun a b => (⟨join d a.1 b.1,join d a.2 b.2⟩ : Wire)) y

def check (d : Axis) (x y : Lines) : Bool :=
  let l := sweep d x y
  (l.map (Wire.edge d false)==x) && (l.map (Wire.edge d true)==y) && good l

theorem motion {d : Axis} {x y : Lines} (h : check d x y=true) : Iso (shape x) (shape y) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨a,b⟩,e⟩ := h
  obtain ⟨r,p,t,_⟩ := matching_lifts (ordered e)
  have f := stripes (sweep d x y) d false
  have g := stripes (sweep d x y) d true
  rw [a] at f
  rw [b] at g
  rw [f,g]
  exact ⟨5*r,by positivity,⟨narrow (t.transport d.turn) (d.support p)⟩⟩

end HardPetal.Drawing
