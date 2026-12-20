import LiftFinite

/-! Combine the matching of signed diagrams and the vertical change
of heights on one and the same compact space. -/
namespace HardPetal.Bridge
open AmbientTriangle Motion Atlas Joint ReturnGrid Vertical Surface Set
noncomputable section

variable {S : Type*} [TopologicalSpace S] {c : Placement S}
variable {k : ℕ} {b : Branch} {l : List Strip}

/-- Projection of the target into the first two coordinates of the
flat patch. The source is addressed in the same *triangle*
coordinates. There is no premise about an ambient motion. -/
def Positions (i : Inputs c k b) (l : List Strip) (source target : Mark → S) :=
  ∀ p, Trace l p → (∃ u, i.u.draw u=source p ∧ i.v.draw u=target p) ∧
    (c.pos (target p)).1=p.x ∧ (c.pos (target p)).2.1=p.y

def drawn (c : Placement S) (a : ℝ) (l : List Strip) (x : Mark → S) (v : Mark → ℝ) :=
  {y : Shell c | ∃ p, Trace l p ∧ ∃ z : Level, z.val=v p/a ∧ surface c z (x p)=y}

def Isotopic (A B : Set (Shell c)) :=
  ∃ H : Universe c ≃ₜ Universe c, FinitePL H ∧ FinitePL H.symm ∧
    (∀ x, (H x).1=x.1) ∧ (∀ x, H (zeroT,x)=(zeroT,x)) ∧
    (∀ t z, 2≤|z.val| → ∀ x, H (t,surface c z x)=(t,surface c z x)) ∧
    (fun x => (H (oneT,x)).2) '' A=B

theorem carry [T2Space S] (hk : 1≤k) (i : Inputs c k b) (r : Ordered l) :
    ∃ a : ℝ, 0<a ∧ (∀ p, Trace l p → |p.z/a|≤1 ∧ |p.h/a|≤1) ∧
      ∃ H : Universe c ≃ₜ Universe c, FinitePL H ∧ FinitePL H.symm ∧
        (∀ x, (H x).1=x.1) ∧ (∀ x, H (zeroT,x)=(zeroT,x)) ∧
        (∀ t z, 2≤|z.val| → ∀ x, H (t,surface c z x)=(t,surface c z x)) ∧
        ∀ p, Trace l p → ∀ u, (c.pos (i.v.draw u)).1=p.x → (c.pos (i.v.draw u)).2.1=p.y →
          ∀ z w : Level, z.val=p.z/a → w.val=p.h/a →
          H (oneT,surface c z (i.u.draw u))=(oneT,surface c w (i.v.draw u)) := by
  obtain ⟨H,hw,hv,initial,rest,finish,_⟩ := signed i hk
  obtain ⟨a,ha,f,s,hf⟩ := fit r
  obtain ⟨fw,bw⟩ := bothWays (c:=c) s
  let G := H.trans (Vertical.act s)
  have sends (p : Mark) (hp : Trace l p) (u : Tiles (2*k+1))
      (xp : (c.pos (i.v.draw u)).1=p.x) (yp : (c.pos (i.v.draw u)).2.1=p.y)
      (z w : Level) (hz : z.val=p.z/a) (hh : w.val=p.h/a) :
      G (oneT,surface c z (i.u.draw u))=(oneT,surface c w (i.v.draw u)) := by
    obtain ⟨l₁,l₂,val⟩ := hf p hp
    have sz : z=level _ l₁ := Subtype.ext hz
    have sw : w=level _ l₂ := Subtype.ext hh
    rw [sz,sw]
    change Vertical.act s (H (oneT,surface c (level _ l₁) (i.u.draw u)))=_
    rw [finish _ l₁]
    exact finishes s _ _ _ (by rw [xp,yp,val])
  refine ⟨a,ha,fun p v => ⟨(hf p v).1,(hf p v).2.1⟩,G,
    (sameHeight hw).comp fw,bw.comp (sameHeight hv),?_,?_,?_,sends⟩
  · intro u
    exact (hw.choose_spec.2 u).1
  · intro u
    exact (congrArg (Vertical.act s) (initial u)).trans (begins s u)
  · intro t z hz p
    refine (congrArg (Vertical.act s) (rest t z hz p)).trans ?_
    exact Prod.ext rfl (Subtype.ext (stopped s _ _ (.inr
      ((by norm_num : (1:ℝ)≤2).trans hz))))

theorem matched [T2Space S] (hk : 1≤k) (i : Inputs c k b)
    {x y : Mark → S} (m : Positions i l x y) (r : Ordered l) :
    ∃ a : ℝ, 0<a ∧ (∀ p, Trace l p → |p.z/a|≤1 ∧ |p.h/a|≤1) ∧
      Isotopic (drawn c a l x Mark.z) (drawn c a l y Mark.h) := by
  obtain ⟨a,ha,hf,G,pl,inv,time,initial,rest,all⟩ := carry hk i r
  have sends (p : Mark) (hp : Trace l p) (z w : Level) (hz : z.val=p.z/a) (hh : w.val=p.h/a) :
      G (oneT,surface c z (x p))=(oneT,surface c w (y p)) := by
    obtain ⟨⟨u,xu,yu⟩,xp,yp⟩ := m p hp
    rw [←xu,←yu]
    exact all p hp u (by rw [yu,xp]) (by rw [yu,yp]) _ _ hz hh
  refine ⟨a,ha,hf,G,pl,inv,time,initial,rest,?_⟩
  · ext v
    constructor
    · rintro ⟨_,⟨p,hp,z,hz,rfl⟩,rfl⟩
      let w := level _ (hf p hp).2
      exact ⟨p,hp,w,rfl,congrArg Prod.snd (sends p hp z w hz rfl).symm⟩
    · rintro ⟨p,hp,w,hw,rfl⟩
      let z := level _ (hf p hp).1
      exact ⟨_,⟨p,hp,z,rfl,rfl⟩,congrArg Prod.snd (sends p hp z w rfl hw)⟩

/-- It suffices to check the vertex heights on the common subdivision.
The scale is positive and common to both lifts. -/
theorem signed_lifts [T2Space S] (hk : 1≤k) (i : Inputs c k b)
    {x y : Mark → S} (m : Positions i l x y) (g : Subdivision l) (s : Signed l) :
    ∃ a : ℝ, 0<a ∧ (∀ p, Trace l p → |p.z/a|≤1 ∧ |p.h/a|≤1) ∧
      Isotopic (drawn c a l x Mark.z) (drawn c a l y Mark.h) :=
  matched hk i m (order_of_tips g s)

end
end HardPetal.Bridge
#print axioms HardPetal.Bridge.signed_lifts
