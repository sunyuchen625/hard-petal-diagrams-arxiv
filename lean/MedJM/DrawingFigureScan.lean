import DrawingFigureLoop
import DrawingFigureReading

namespace HardPetal.Drawing
open AmbientTriangle Vertical Warp Set

namespace Four
open FigureEight

variable {x y z w t l u a : ℝ} {b : Bool} {A B : Set V}

def Double (A : Set V) (x y z w : ℝ) :=
  (x,y,z)∈A ∧ (x,y,w)∈A ∧ z<w

def Strip (l u : ℝ) (A : Set V) :=
  ∀ {x y z : ℝ}, (x,y,z)∈A → (l<y ∧ y<u) ∨ (l≤y ∧ y≤u ∧ z=1)

theorem Strip.join (s : Strip l a A) (r : Strip a u B) (p : l≤a) (q : a≤u) :
    Strip l u (A∪B) := by
  rintro i j k (h|h)
  · rcases s h with ⟨v,d⟩|⟨v,d,e⟩
    · exact .inl ⟨v,d.trans_le q⟩
    exact .inr ⟨v,d.trans q,e⟩
  rcases r h with ⟨v,d⟩|⟨v,d,e⟩
  · exact .inl ⟨p.trans_lt v,d⟩
  exact .inr ⟨p.trans v,d,e⟩

theorem separate (s : Strip l a A) (r : Strip a u B) :
    Double (A∪B) x y z w ↔ Double A x y z w ∨ Double B x y z w := by
  constructor
  · rintro ⟨p|p,q|q,d⟩
    · exact .inl ⟨p,q,d⟩
    · rcases s p with ⟨_,h⟩|⟨_,h,h'⟩ <;> rcases r q with ⟨e,_⟩|⟨e,_,e'⟩ <;> linarith
    · rcases s q with ⟨_,h⟩|⟨_,h,h'⟩ <;> rcases r p with ⟨e,_⟩|⟨e,_,e'⟩ <;> linarith
    exact .inr ⟨p,q,d⟩
  rintro (⟨p,q,d⟩|⟨p,q,d⟩)
  · exact ⟨.inl p,.inl q,d⟩
  exact ⟨.inr p,.inr q,d⟩

theorem plain (h : l≤u) : Strip l u (Strand.band 3 l u) ∧ ¬ Double (Strand.band 3 l u) x y z w := by
  have e {i j k : ℝ} (p : (i,j,k)∈Strand.band 3 l u) : l≤j ∧ j≤u ∧ k=1 := by
    simp only [Strand.band,mem_iUnion,rail_set _ _ h] at p
    obtain ⟨_,_,_,f,g,m⟩ := p
    exact ⟨g,m,f⟩
  refine ⟨fun p => .inr (e p),?_⟩
  rintro ⟨p,q,r⟩
  linarith [(e p).2.2,(e q).2.2]

theorem banded (t : ℝ) (b : Bool) : Strip (t-1) (t+1) (tile t b) := by
  intro i j k p
  rw [tile,mem_union,mem_union,over_set,under_set,third,rail_set _ _ (by linarith)] at p
  rcases p with ((⟨g,h,_,f⟩|⟨g,h,_,f⟩)|⟨_,f,g,h⟩)
  · rcases g.eq_or_lt with a|a
    · exact .inr ⟨by linarith,by linarith,by rw [f,←a];norm_num [depth]⟩
    rcases h.eq_or_lt with c|c
    · exact .inr ⟨by linarith,by linarith,by rw [f,c];norm_num [depth]⟩
    exact .inl ⟨by linarith,by linarith⟩
  · exact .inr ⟨by linarith,by linarith,f⟩
  exact .inr ⟨g,h,f⟩

theorem read_one : Double (tile t b) x y z w ↔
    y=t ∧ x=centre b ∧ z=0 ∧ w=1 := by
  constructor
  · rintro ⟨p,q,d⟩
    change (x,y,z)∈over t b ∪ under t b ∪ third t b at p
    change (x,y,w)∈over t b ∪ under t b ∪ third t b at q
    rcases p with p|p <;> rcases q with q|q
    · rcases p with p|p <;> rcases q with q|q
      · linarith [(over_set.mp p).2.2.2,(over_set.mp q).2.2.2]
      · exact crossing.mp ⟨p,q⟩
      · obtain ⟨_,_,a,c⟩ := crossing.mp ⟨q,p⟩;linarith
      linarith [(under_set.mp p).2.2.2,(under_set.mp q).2.2.2]
    · exact (isolated q p).elim
    · exact (isolated p q).elim
    rw [third,rail_set _ _ (by linarith)] at p q
    exact False.elim <| (ne_of_lt d) (p.2.1.trans q.2.1.symm)
  intro g
  obtain ⟨p,q⟩ := crossing.mpr g
  exact ⟨.inl (.inl p),.inl (.inr q),by linarith [g.2.2.1,g.2.2.2]⟩

def timings (s : ℝ) : List (ℝ × Bool) → Prop
  | [] => s≤28
  | (c,_)::r => s≤c-1 ∧ timings (c+1) r

theorem scan {r : List (ℝ × Bool)} (e : timings l r) :
    l≤28 ∧ Strip l 28 (braid l r) ∧
    (Double (braid l r) x y z w ↔ ∃ c∈r, y=c.1 ∧ x=centre c.2 ∧ z=0 ∧ w=1) := by
  induction r generalizing l with
  | nil =>
    rw [timings] at e
    rw [braid]
    exact ⟨e,(plain (x:=x) (y:=y) (z:=z) (w:=w) e).1,by simp [(plain e).2]⟩
  | cons c tl ih =>
    obtain ⟨j,i⟩ := c
    rw [timings] at e
    obtain ⟨g,h,d⟩ := ih e.2
    obtain ⟨p,q⟩ := plain (x:=x) (y:=y) (z:=z) (w:=w) e.1
    have a : Strip l (j+1) (Strand.band 3 l (j-1)∪tile j i) := p.join (banded j i) e.1 (by linarith)
    rw [braid]
    exact ⟨by linarith [e.1],a.join h (by linarith [e.1]) g,by
      rw [separate a h,separate p (banded j i),read_one,d]
      simp [q]⟩

/-- Projection of the open braid, before attaching the three back
returns. This lists every fibre with two distinct depths. -/
theorem exactly_four :
    Double (braid (-4) schedule) x y z w ↔
    (y=4 ∧ x=1/2 ∨ y=16 ∧ x=3/2 ∨ y=20 ∧ x=1/2 ∨ y=24 ∧ x=3/2) ∧
      z=0 ∧ w=1 := by
  rw [(scan (r:=schedule) (l:=-4) (by norm_num [timings,schedule])).2.2]
  simp [schedule,centre]
  tauto

def letterCode (b : Bool) : ℤ := if b then 1 else -2

theorem reading : schedule.map (fun t => letterCode t.2)=[1,-2,1,-2] := rfl

end Four
end HardPetal.Drawing
