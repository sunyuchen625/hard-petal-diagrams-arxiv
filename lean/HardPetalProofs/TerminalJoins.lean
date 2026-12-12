import JoinImage
import EdgePorts
namespace PetalProjection
open ReturnGrid Set
noncomputable section
def patch (b : Branch) (l : Layout) (i : Tag) (t : ℝ) : ℝ → Space :=
  let e := edge b l i; let f := edge b l (prev b l i)
  localCurve (xy e.a) (direction f) (direction e) f.b.z e.a.z t
private theorem leftImage (p : XY) (a b : Dir) (z : ℝ) (q : Space) :
    q∈pieceA p a b z '' Icc (-1) 0 ↔ ∃s∈Icc (-delta) (0:ℝ), q=atZ (ray p a s) z := by
  constructor
  · rintro ⟨u,⟨hl,hr⟩,rfl⟩
    exact ⟨delta*u,⟨by unfold delta; linarith,by unfold delta; linarith⟩,by simp [pieceA,ray,lc,liftPoint,atZ]⟩
  · rintro ⟨s,⟨hl,hr⟩,rfl⟩
    exact ⟨8*s,⟨by unfold delta at hl; linarith,by linarith⟩,by simp [pieceA,ray,lc,liftPoint,atZ,delta]⟩
private theorem rightImage (p : XY) (a b : Dir) (z : ℝ) (q : Space) :
    q∈pieceC p a b z '' Icc 0 1 ↔ ∃s∈Icc (0:ℝ) delta, q=atZ (ray p b s) z := by
  constructor
  · rintro ⟨u,⟨hl,hr⟩,rfl⟩
    exact ⟨delta*u,⟨by unfold delta; linarith,by unfold delta; linarith⟩,by simp [pieceC,ray,lc,liftPoint,atZ]⟩
  · rintro ⟨s,⟨hl,hr⟩,rfl⟩
    exact ⟨8*s,⟨by linarith,by unfold delta at hr; linarith⟩,by simp [pieceC,ray,lc,liftPoint,atZ,delta]⟩
private theorem centerImage {s : Edge} (p : XY) (a b : Dir) (q : Space) (h : xy s.a=p) (h' : xy s.b=p) :
    q∈pieceB p a b s.a.z s.b.z '' Icc 0 1 ↔ q∈rectangle s := by
  have g (t : ℝ) : pieceB p a b s.a.z s.b.z t = (1-t) • point s.a+t • point s.b := by
    have hx := congrArg Prod.fst h; have hy := congrArg Prod.snd h
    have hx' := congrArg Prod.fst h'; have hy' := congrArg Prod.snd h'
    dsimp [xy] at hx hy hx' hy'
    apply Prod.ext
    · dsimp [pieceB,lc,liftPoint,point]; rw [hx,hx']; ring
    · apply Prod.ext
      · dsimp [pieceB,lc,liftPoint,point]; rw [hy,hy']; ring
      · dsimp [pieceB,lc,liftPoint,point]; ring
  have eq := h.trans h'.symm
  rw [←axisBox (Or.inl ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩),line,segment_eq_image]
  simp only [mem_image, g]
theorem terminalPatch {k : ℤ} (hk : 1≤k) (b : Branch) (i : Tag) (hi : valid b (layout k b) i) :
    let l := layout k b; let p := xy (edge b l i).a
    patch b l i 0 '' Icc 0 1 = diagram b l (finalStage b) ∩ proj ⁻¹' inner p := by
  let l := layout k b
  let e := edge b l i
  let f := edge b l (prev b l i)
  let p := xy e.a
  have nb := neighbors hk b i hi
  have cn : xy f.b=p := nb.2.2.2.2
  have ea:=axial hk b i hi
  have fa:=axial hk b (prev b l i) nb.1
  dsimp only
  ext q
  change q∈localCurve p (direction f) (direction e) f.b.z e.a.z 0 '' Icc 0 1 ↔ _
  rw [initialImage]
  change ((q∈_ ∨ q∈_) ∨ q∈_) ↔ q∈diagram b l (finalStage b) ∧ proj q∈inner p
  have pf : q∈rectangle f ∧ proj q∈inner (xy f.b) ↔ ∃s∈Icc (-delta) (0:ℝ),q=atZ (ray (xy f.b) (direction f) s) f.b.z := endPort fa.1 fa.2 q
  rw [cn] at pf
  rw [leftImage,rightImage,←pf,←startPort ea.1 ea.2]
  have mid := centerImage (s:=spacer b l i) p (direction f) (direction e) q cn rfl
  change (q∈rectangle f ∧ proj q∈inner p ∨ q∈pieceB p (direction f) (direction e) f.b.z e.a.z '' Icc 0 1) ∨ _ ↔ _
  change q∈pieceB p (direction f) (direction e) f.b.z e.a.z '' Icc 0 1 ↔ q∈rectangle (spacer b l i) at mid
  rw [mid]
  constructor
  · rintro ((⟨g,h⟩|g)|⟨g,h⟩)
    · exact ⟨(terminalCarrier hk b q).mpr ⟨_,nb.1,Or.inl g⟩,h⟩
    · have cen := spacerShadow hk b i hi g
      exact ⟨(terminalCarrier hk b q).mpr ⟨i,hi,Or.inr g⟩,by rw [cen]; simp [inner,p,e,l,xy,delta]⟩
    · exact ⟨(terminalCarrier hk b q).mpr ⟨i,hi,Or.inl g⟩,h⟩
  · rintro ⟨g,h⟩
    obtain ⟨j,hj,vis|sp⟩ := (terminalCarrier hk b q).mp g
    · have id := onlyIncident hk b hi hj (inner_sub _ h) (show proj q∈shadow (edge b l j) from ⟨vis.1,vis.2.1⟩)
      rcases id with rfl|rfl
      · exact Or.inr ⟨vis,h⟩
      · exact Or.inl (Or.inl ⟨vis,h⟩)
    · have cen := spacerShadow hk b j hj sp
      have hn : proj q ∈square (xy (edge b l j).a) := by rw [cen]; simp [square,xy,l]
      by_cases he : i=j
      · subst j; exact Or.inl (Or.inr sp)
      · exact (Set.disjoint_left.mp (boxesDisjoint hk b hi hj he) (inner_sub _ h) hn).elim
end
end PetalProjection
