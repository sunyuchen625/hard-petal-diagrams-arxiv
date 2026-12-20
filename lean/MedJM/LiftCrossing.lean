import LiftAmbient

/-! Reduction of the height-order test to the signed vertices of a
common subdivision. No generic-position assumption on pairs of lines. -/
namespace HardPetal.Vertical
noncomputable section
open AmbientTriangle

def proj (p : Mark) := (p.x,p.y)
def tips (l : List Strip) := l.flatMap fun e => [e.a,e.b]

/-- An open edge of the subdivided projection is disjoint from every
other closed edge. Adjacent edges may be collinear. -/
structure Subdivision (l : List Strip) : Prop where
  proper : ∀ e∈l, proj e.a ≠ proj e.b
  separate : ∀ e∈l, ∀ f∈l, e≠f → ∀ r : ℝ, 0<r → r<1 →
    ∀ q, On f q → proj (atPos e r) ≠ proj q

/-- At distinct lifted vertices of a common planar vertex, read which
one is higher. Repeated copies of a knot vertex agree in both lifts. -/
def Signed (l : List Strip) :=
  ∀ p∈tips l, ∀ q∈tips l, proj p=proj q →
    (p.z=q.z → p.h=q.h) ∧ (p.z<q.z → p.h<q.h)

theorem equal_parameter {a b r s : ℝ} (h : a≠b) (e : blend r a b=blend s a b) : r=s := by
  have x : (r-s)*(b-a)=0 := by unfold blend at e; linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_right (sub_ne_zero.mpr h.symm))

theorem order_of_tips {l : List Strip} (g : Subdivision l) (h : Signed l) : Ordered l := by
  have tip {e f : Strip} (me : e∈l) (mf : f∈l) (d : e≠f) {p q : Mark}
      (hp : On e p) (hq : On f q) (eq : proj p=proj q) : p∈tips l := by
    obtain ⟨r,u,v,rfl⟩ := hp
    apply List.mem_flatMap.mpr
    refine ⟨e,me,?_⟩
    rcases u.eq_or_lt with u|u
    · have r0 := u.symm
      rw [r0]; simp [atPos,blend]
    rcases v.eq_or_lt with v|v
    · rw [v]; simp [atPos,blend]
    · exact (g.separate _ me _ mf d r u v _ hq eq).elim
  rintro p q ⟨e,me,hp⟩ ⟨f,mf,hq⟩ x y
  by_cases d : e=f
  · subst f
    obtain ⟨r,_,_,rfl⟩ := hp
    obtain ⟨s,_,_,rfl⟩ := hq
    have z : r=s := by
      by_cases k : e.a.x=e.b.x
      · exact equal_parameter (a:=e.a.y) (b:=e.b.y) (fun a => g.proper _ me (Prod.ext k a)) y
      · exact equal_parameter k x
    subst s
    exact ⟨fun _ => le_rfl,fun v => (lt_irrefl _ v).elim⟩
  · have xy : proj p=proj q := Prod.ext x y
    obtain ⟨a,b⟩ := h p (tip me mf d hp hq xy) q (tip mf me (Ne.symm d) hq hp xy.symm) xy
    exact ⟨fun i => i.eq_or_lt.elim (fun j => (a j).le) (fun j => (b j).le),b⟩

theorem signed_lifts {l : List Strip} (g : Subdivision l) (h : Signed l) :
    ∃ R : ℝ, 0<R ∧ ∃ H : RelMove (exterior R) (carriers (edges false l)) (carriers (edges true l)),
      (∀ p, Trace l p → H.H (1,lift false p)=(1,lift true p)) ∧
      (∀ u, (H.H u).2.1=u.2.1 ∧ (H.H u).2.2.1=u.2.2.1) ∧
      Polyhedral (fun u => (H.H u).2.2.2) ∧ Polyhedral (fun u => (H.H.symm u).2.2.2) :=
  matching_lifts (order_of_tips g h)

/-- An actual reversal at a double point is incompatible with the
conclusion, even for a merely continuous increasing fibre map. -/
theorem reversal {l : List Strip} {p q : Mark} (hp : Trace l p) (hq : Trace l q)
    (eq : proj p=proj q) (up : p.z<q.z) (bad : q.h≤p.h) :
    ¬∃ f : Fibre, ∀ u, Trace l u → f.value u=u.h := by
  rintro ⟨f,e⟩
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change p.x=q.x at x
  change p.y=q.y at y
  rw [←e p hp,←e q hq,Fibre.value,Fibre.value,x,y] at bad
  have a := (f.fwd ..).mp bad
  have b := (f.bwd 1 q.x q.y p.z _).mp le_rfl
  exact (not_le_of_gt up) (a.trans b)

end
end HardPetal.Vertical
#print axioms HardPetal.Vertical.signed_lifts
#print axioms HardPetal.Vertical.reversal
