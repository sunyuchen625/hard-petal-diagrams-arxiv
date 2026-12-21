import RoundingCorrection

namespace PetalProjection.Rounded
open ReturnGrid Set
noncomputable section


abbrev I := ↥(Icc (0:ℝ) 1)
def start : I := ⟨0,by norm_num⟩
def stop : I := ⟨1,by norm_num⟩

structure Flow (X : Type) [TopologicalSpace X] where
  f : I × X → X
  g : I × X → X
  direct : Continuous f
  back : Continuous g
  left : ∀ t x, g (t,f (t,x))=x
  right : ∀ t x, f (t,g (t,x))=x
  first : ∀ x, f (start,x)=x

variable {X : Type} [TopologicalSpace X]

def Flow.stationary (X : Type) [TopologicalSpace X] : Flow X :=
  ⟨Prod.snd,Prod.snd,continuous_snd,continuous_snd,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

def Flow.thenDo (p q : Flow X) : Flow X where
  f x := q.f (x.1,p.f x)
  g x := p.g (x.1,q.g x)
  direct := q.direct.comp (continuous_fst.prodMk p.direct)
  back := p.back.comp (continuous_fst.prodMk q.back)
  left _ _ := by rw [q.left,p.left]
  right _ _ := by rw [p.right,q.right]
  first _ := by rw [p.first,q.first]

def Flow.slice (p : Flow X) (t : I) : X ≃ₜ X where
  toFun x := p.f (t,x)
  invFun x := p.g (t,x)
  left_inv := p.left t
  right_inv := p.right t
  continuous_toFun := p.direct.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := p.back.comp (continuous_const.prodMk continuous_id)

structure Pair where
  base : Flow Plane
  up : Flow Space
  across : ∀ t x, proj (up.f (t,x))=base.f (t,proj x)

def Pair.still : Pair :=
  ⟨.stationary _,.stationary _,fun _ _ => rfl⟩

def Pair.trans (p q : Pair) : Pair where
  base := p.base.thenDo q.base
  up := p.up.thenDo q.up
  across t x := by simp only [Flow.thenDo,q.across,p.across]

theorem Pair.double (p : Pair) (S : Set Space) (t : I) (x : Plane) :
    doublePoint (p.up.slice t '' S) (p.base.slice t x) ↔ doublePoint S x := by
  have c (y : Space) : proj (p.up.slice t y)=p.base.slice t (proj y) := p.across t y
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,_,⟨b,k,rfl⟩,u,v,w⟩
    rw [c] at u v
    exact ⟨a,h,b,k,(p.base.slice t).injective u,(p.base.slice t).injective v,
      fun e => w (congrArg _ e)⟩
  rintro ⟨a,h,b,k,u,v,w⟩
  exact ⟨_,⟨_,h,rfl⟩,_,⟨_,k,rfl⟩,by rw [c,u],by rw [c,v],fun e => w ((p.up.slice t).injective e)⟩

def atPlane (f : Flow Plane) (c : Plane → ℝ) (v : I × Space) :=
  liftPoint (f.f (v.1, proj v.2)) (v.2.2.2 + v.1.val * c (proj v.2))

def atPlaneInv (f : Flow Plane) (c : Plane → ℝ) (v : I × Space) :=
  let a := f.g (v.1,proj v.2)
  liftPoint a (v.2.2.2 - v.1.val * c a)

def correctedLift (f : Flow Plane) (c : Plane → ℝ) (hc : Continuous c) : Pair where
  base := f
  up := {
    f := atPlane f c
    g := atPlaneInv f c
    direct := by have := f.direct;unfold atPlane liftPoint proj;fun_prop
    back := by have := f.back;unfold atPlaneInv liftPoint proj;fun_prop
    left t x := by
      change liftPoint (f.g (t,f.f (t,proj x)))
        (x.2.2+t.val*c (proj x)-t.val*c (f.g (t,f.f (t,proj x))))=x
      rw [f.left,add_sub_cancel_right]
      rfl
    right t x := by
      change liftPoint (f.f (t,f.g (t,proj x)))
        (x.2.2-t.val*c (f.g (t,proj x))+t.val*c (f.g (t,proj x)))=x
      rw [f.right,sub_add_cancel]
      rfl
    first x := by rw [atPlane,f.first];simp only [start,zero_mul,add_zero];rfl
  }
  across _ _ := rfl

end
end PetalProjection.Rounded
