import WarpMove

namespace HardPetal.Warp
open AmbientTriangle Vertical Set
noncomputable section

variable {A B C D : Set V} {d : Axis} {P Q : Rule}

theorem draw_iff {v : V} {b : Bool} {l : List Strip} :
    v∈draw d b l ↔ ∃ p, Trace l p ∧ d.turn.map (lift b p)=v := by
  constructor
  · rintro ⟨w,h,rfl⟩
    obtain ⟨p,m,rfl⟩ := (on_edge _ _ _).mp h
    exact ⟨p,m,rfl⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨_,(on_edge _ _ _).mpr ⟨p,h,rfl⟩,rfl⟩

theorem draw_append (d : Axis) (b : Bool) (l m : List Strip) :
    draw d b (l++m) = draw d b l ∪ draw d b m := by
  ext x
  simp only [mem_union,draw_iff,Trace,List.mem_append]
  grind

theorem Wires.join (h : Wires d P A B) (g : Wires d P C D) :
    Wires d P (A∪C) (B∪D) := by
  obtain ⟨l,rfl,rfl,u⟩ := h
  obtain ⟨m,rfl,rfl,v⟩ := g
  refine ⟨l++m,draw_append ..,draw_append ..,?_⟩
  rintro p ⟨e,h,t⟩
  exact (List.mem_append.mp h).elim (fun a => u _ ⟨_,a,t⟩) (fun a => v _ ⟨_,a,t⟩)

theorem Wires.mono (w : Wires d P A B)
    (h : ∀ x y u v, P x y u v → Q x y u v) : Wires d Q A B := by
  obtain ⟨l,rfl,rfl,g⟩ := w
  exact ⟨l,rfl,rfl,fun p t => h _ _ _ _ (g p t)⟩

theorem Wires.empty : Wires d P ∅ ∅ :=
  ⟨[],by ext; simp [draw_iff,Trace],by ext; simp [draw_iff,Trace],by simp [Trace]⟩

theorem Wires.finite {ι : Type*} {F G : ι → Set V} {s : Set ι} (hf : s.Finite)
    (h : ∀ i∈s, Wires d P (F i) (G i)) :
    Wires d P (⋃ i∈s, F i) (⋃ i∈s, G i) := by
  induction s,hf using Set.Finite.induction_on with
  | empty => simpa using (Wires.empty (d:=d) (P:=P))
  | @insert i s hi _ ih =>
    rw [biUnion_insert,biUnion_insert]
    exact (h _ (mem_insert ..)).join (ih (fun j hj => h _ (mem_insert_of_mem _ hj)))

abbrev arc (a b : V) := segment ℝ a b

theorem singleton_draw (d : Axis) (b : Bool) (s : Strip) :
    draw d b [s] = arc (d.turn.map (lift b s.a)) (d.turn.map (lift b s.b)) := by
  ext v
  have e (r : ℝ) : d.turn.map (lift b (atPos s r))=
      (1-r) • d.turn.map (lift b s.a) + r • d.turn.map (lift b s.b) := by
    cases d <;> cases b <;> rfl
  rw [draw_iff,arc,segment_eq_image]
  constructor
  · rintro ⟨_,⟨s',t,r,a,c,rfl⟩,rfl⟩
    obtain rfl := List.mem_singleton.mp t
    exact ⟨r,⟨a,c⟩,(e r).symm⟩
  · rintro ⟨r,⟨a,c⟩,rfl⟩
    exact ⟨_,⟨s,by simp,r,a,c,rfl⟩,e r⟩

theorem Wires.single {x y a b u v c f : ℝ}
    (h : ∀ r : ℝ, 0≤r → r≤1 → P (blend r x u) (blend r y v) (blend r a c) (blend r b f)) :
    Wires d P (arc (d.turn.map (x,y,a)) (d.turn.map (u,v,c)))
               (arc (d.turn.map (x,y,b)) (d.turn.map (u,v,f))) := by
  let s : Strip := ⟨⟨x,y,a,b⟩,⟨u,v,c,f⟩⟩
  refine ⟨[s],singleton_draw d false s,singleton_draw d true s,?_⟩
  rintro _ ⟨s',m,r,t,w,rfl⟩
  obtain rfl := List.mem_singleton.mp m
  exact h r t w

theorem Wires.Z {x y a b u v c f : ℝ}
    (h : ∀ r : ℝ, 0≤r → r≤1 → P (blend r x u) (blend r y v) (blend r a c) (blend r b f)) :
    Wires .Z P (arc (x,y,a) (u,v,c)) (arc (x,y,b) (u,v,f)) :=
  Wires.single (d:=.Z) h

theorem Wires.Y {x y a b u v c f : ℝ}
    (h : ∀ r : ℝ, 0≤r → r≤1 → P (blend r x u) (blend r y v) (blend r a c) (blend r b f)) :
    Wires .Y P (arc (x,a,y) (u,c,v)) (arc (x,b,y) (u,f,v)) :=
  Wires.single (d:=.Y) h

theorem Wires.X {x y a b u v c f : ℝ}
    (h : ∀ r : ℝ, 0≤r → r≤1 → P (blend r x u) (blend r y v) (blend r a c) (blend r b f)) :
    Wires .X P (arc (a,x,y) (c,u,v)) (arc (b,x,y) (f,u,v)) :=
  Wires.single (d:=.X) h

end
end HardPetal.Warp
