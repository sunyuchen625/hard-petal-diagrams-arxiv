import AmbientTriangle
namespace AmbientTriangle
noncomputable section
/-- An affine scalar functional of time and the three spatial coordinates. -/
structure LinearForm where
  c : ℝ
  t : ℝ
  x : ℝ
  y : ℝ
  z : ℝ
def LinearForm.val (a : LinearForm) (p : W) := a.c+a.t*p.1+a.x*p.2.1+a.y*p.2.2.1+a.z*p.2.2.2
def LinearForm.add (a b : LinearForm) : LinearForm := ⟨a.c+b.c,a.t+b.t,a.x+b.x,a.y+b.y,a.z+b.z⟩
def LinearForm.scale (r : ℝ) (a : LinearForm) : LinearForm := ⟨r*a.c,r*a.t,r*a.x,r*a.y,r*a.z⟩
theorem LinearForm.addVal (a b : LinearForm) (p : W) : (a.add b).val p=a.val p+b.val p := by dsimp [add,val]; ring
theorem LinearForm.scaleVal (r : ℝ) (a : LinearForm) (p : W) : (a.scale r).val p=r*a.val p := by dsimp [scale,val]; ring
structure Piece where
  halfspaces : List LinearForm
  affine : LinearForm
def Piece.contains (c : Piece) (p : W) := ∀a∈c.halfspaces, 0≤a.val p
/-- A finite cover by closed polyhedra, with one affine formula valid on
each entire polyhedron (including all faces). -/
def Polyhedral (f : W→ℝ) := ∃L : List Piece, (∀p, ∃c∈L,c.contains p) ∧
  ∀c∈L,∀p,c.contains p → f p=c.affine.val p
theorem polyForm (a : LinearForm) : Polyhedral (fun p=>a.val p) :=
  ⟨[⟨[],a⟩],fun _=>⟨⟨[],a⟩,by simp,by simp [Piece.contains]⟩,by simp⟩
theorem Polyhedral.scale {f} (h : Polyhedral f) (r : ℝ) : Polyhedral (fun p=>r*f p) := by
  obtain ⟨A,cover,valid⟩ := h
  let mul (a : Piece) : Piece := ⟨a.halfspaces,a.affine.scale r⟩
  refine ⟨A.map mul,?_,?_⟩
  · intro p; obtain ⟨a,ha,hp⟩ := cover p
    exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,hp⟩
  · rintro c hc p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact (congrArg (r*·) (valid a ha p hp)).trans (a.affine.scaleVal r p).symm
theorem Polyhedral.merge {f g} (hf : Polyhedral f) (hg : Polyhedral g) (op : ℝ→ℝ→ℝ)
    (combine : Piece→Piece→List Piece)
    (coverage : ∀a b p, a.contains p → b.contains p → ∃c∈combine a b,c.contains p)
    (valid : ∀a b c, c∈combine a b → ∀p,c.contains p →
      a.contains p ∧ b.contains p ∧ op (a.affine.val p) (b.affine.val p)=c.affine.val p) :
    Polyhedral (fun p=>op (f p) (g p)) := by
  obtain ⟨A,ca,va⟩ := hf; obtain ⟨B,cb,vb⟩ := hg
  refine ⟨A.flatMap (fun a=>B.flatMap (combine a)),?_,?_⟩
  · intro p; obtain ⟨a,ha,hp⟩ := ca p; obtain ⟨b,hb,hq⟩ := cb p
    obtain ⟨c,hc,hh⟩ := coverage a b p hp hq
    exact ⟨c,List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,hc⟩⟩,hh⟩
  · intro c hc p hp
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨b,hb,h'⟩ := List.mem_flatMap.mp h
    obtain ⟨hx,hy,hz⟩ := valid a b c h' p hp
    dsimp only; rw [va a ha p hx,vb b hb p hy]; exact hz
theorem Polyhedral.add {f g} (hf : Polyhedral f) (hg : Polyhedral g) : Polyhedral (fun p=>f p+g p) := by
  apply hf.merge hg (·+·) (fun a b=>[⟨a.halfspaces++b.halfspaces,a.affine.add b.affine⟩])
  · intro a b p ha hb
    refine ⟨⟨a.halfspaces++b.halfspaces,a.affine.add b.affine⟩,by simp,?_⟩; exact List.forall_mem_append.mpr ⟨ha,hb⟩
  · intro a b c h p hp; simp only [List.mem_singleton] at h; subst c
    exact ⟨(List.forall_mem_append.mp hp).1,(List.forall_mem_append.mp hp).2,(a.affine.addVal b.affine p).symm⟩
def splitPieces (a b : Piece) : List Piece :=
  let d := b.affine.add (a.affine.scale (-1))
  [⟨d::(a.halfspaces++b.halfspaces),a.affine⟩,⟨(d.scale (-1))::(a.halfspaces++b.halfspaces),b.affine⟩]
theorem Polyhedral.min {f g} (hf : Polyhedral f) (hg : Polyhedral g) : Polyhedral (fun p=>min (f p) (g p)) := by
  apply hf.merge hg Min.min splitPieces
  · intro a b p ha hb; rcases le_total (a.affine.val p) (b.affine.val p) with h|h
    · refine ⟨_,List.mem_cons_self,?_⟩
      simpa [Piece.contains,-List.mem_append,List.forall_mem_append,LinearForm.addVal,LinearForm.scaleVal] using And.intro h (And.intro ha hb)
    · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,?_⟩
      simpa [Piece.contains,-List.mem_append,List.forall_mem_append,LinearForm.addVal,LinearForm.scaleVal] using And.intro h (And.intro ha hb)
  · intro a b c h p hp
    simp only [splitPieces,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    all_goals simp [Piece.contains,-List.mem_append,List.forall_mem_append,LinearForm.addVal,LinearForm.scaleVal] at hp ⊢
    · exact ⟨hp.2.1,hp.2.2,hp.1⟩
    · exact ⟨hp.2.1,hp.2.2,hp.1⟩
theorem PL.polyhedral {f : W→ℝ} (hf : PL f) : Polyhedral f := by
  induction hf with
  | c c => simpa [LinearForm.val] using polyForm ⟨c,0,0,0,0⟩
  | time => simpa [LinearForm.val] using polyForm ⟨0,1,0,0,0⟩
  | x => simpa [LinearForm.val] using polyForm ⟨0,0,1,0,0⟩
  | y => simpa [LinearForm.val] using polyForm ⟨0,0,0,1,0⟩
  | z => simpa [LinearForm.val] using polyForm ⟨0,0,0,0,1⟩
  | add _ _ a b => exact a.add b
  | scale c _ a => exact a.scale c
  | lo _ _ a b => exact a.min b
  | hi _ _ a b =>
    have negMin (x y : ℝ) : -min (-x) (-y)=max x y := by grind
    simpa only [neg_one_mul,negMin] using ((a.scale (-1)).min (b.scale (-1))).scale (-1)
end
end AmbientTriangle
