import OutsideEscape

namespace HardPetal.Petal.Fill.Outside
open AmbientTriangle Vertical Warp Set Board Roof Cut Petal.Fill.Star Topology Filter
noncomputable section
variable {n i j k : ℕ} {d : Labels} {A B C X : V} {K U D : Set V}
  {a b z r t s u : ℝ} {P Q T : Petal.Plane} {O F G : Plane}

theorem triangle (n i : ℕ) (d : Labels) :
    lobe ((0,n):Plane) (L n (slope n) (plain d) i) (R n (slope n) (plain d) i)
        (beam n (slope n) (plain d) i) =
      view '' (spoke n (slope n) (plain d) i ∪ beam n (slope n) (plain d) i) := by
  rw [lobe,loop,spoke,image_union,image_union,projected,projected,
    segment_symm ℝ (view (R ..)) ((0,n):Plane)]
  change _ = (segment ℝ ((0,n):Plane) _ ∪ segment ℝ ((0,n):Plane) _) ∪ _
  ac_rfl

theorem in_sector (n i : ℕ) (d : Labels)
    (q : P∈lobe ((0,n):Plane) (L n (slope n) (plain d) i) (R n (slope n) (plain d) i)
        (beam n (slope n) (plain d) i)) :
    P-((0,n):Plane)∈Petal.sector n i := by
  rw [triangle] at q
  obtain ⟨X,m,rfl⟩ := q
  have h : view X-((0,n):Plane)=proj n X := by simp [view,proj]
  rw [h]
  rcases m with v|v
  · obtain ⟨r,b,t,k,j,_⟩ := on_spoke v
    exact ⟨r,b,t,by rcases k with rfl|rfl <;> simp,j⟩
  obtain ⟨t,k,j,_⟩ := on_beam v
  exact ⟨1,⟨zero_le_one,le_rfl⟩,t,k,j⟩

theorem unnested (a : 1≤n) (d : Labels) :
    Unnested n ((0,n):Plane) (L n (slope n) (plain d)) (R n (slope n) (plain d))
      (beam n (slope n) (plain d)) := by
  intro i h j g k P q b
  exact sheltered (in_sector n j d q) a h g k b (fun _ => in_sector n i d)

theorem transverse (p : Raw n K) (a : i<2*n+1) (b : j<2*n+1) (g : i≠j) :
    det (p.L i) (p.L j)≠0 := by
  have w : det (signed p.L i) (signed p.L j)≠0 := by
    rcases lt_or_gt_of_ne g with d|d
    · exact (p.ordered i j d b).ne'
    rw [det_swap];exact neg_ne_zero.mpr (p.ordered j i d a).ne'
  intro e
  apply w
  rw [Star.signed,Star.signed,det_mul,e];ring

def of_raw (p : Raw n K) (k : Unnested n p.center p.left p.right p.outer) :
    Drawing n K where
  count := p.count
  center := p.center
  height := p.height
  distinct := p.distinct
  left := p.left
  right := p.right
  straight := p.local_order.opposite
  transverse := fun _ a _ b => transverse p a b
  outer := p.outer
  simple := p.simple
  apart := p.apart
  touch := p.touch
  trace := p.trace
  clear := k

theorem model_clear (a : 1≤n) (v : Row (2*n+1) d) :
    let p := input (standard a d).toPicture a v
    Unnested n p.center p.left p.right p.outer := by
  have w : Star.endA (standard a d).toPicture=L n (slope n) (plain d) :=
    funext fun i => Frame.id_apply _
  have v' : Star.endB (standard a d).toPicture=R n (slope n) (plain d) :=
    funext fun i => Frame.id_apply _
  dsimp only [input]
  rw [w,v']
  simpa only [standard,Picture.center,Frame.id,one_mul,zero_add] using unnested a d

end
end HardPetal.Petal.Fill.Outside
