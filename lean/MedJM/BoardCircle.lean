import BoardMeet

namespace HardPetal.Board
open AmbientTriangle Vertical Warp Set
noncomputable section

open ReturnGrid (Step Polygon EdgeIndex Param idx joinRel polygonCircle)
variable {n i : ℕ} {x y : Labels}

theorem trace_embed (r : Row (2*n+1) x) (s : Row (2*n+1) y) (h : 1≤n) :
    Topology.IsClosedEmbedding (trace r s) := by
  apply Continuous.isClosedEmbedding
  · apply continuous_quot_lift
    apply continuous_prod_of_discrete_left.mpr
    intro i
    exact (Path.segment (post x y i.1.val i.2) (stop x y i.1.val i.2)).continuous
  have joint (a b : Param n) (g : walk x y a=walk x y b)
      (e : ReturnGrid.following n (idx a.1).1 a.1.2=idx b.1)
      (t : walk x y a=stop x y a.1.1 a.1.2) : joinRel n a b := by
    refine ⟨e,segment_inj r s h a.1 ?_,segment_inj r s h b.1 ?_⟩
    · rw [Path.target];exact t
    · rw [Path.source];exact g.symm.trans (t.trans (attach r s e))
  intro a b
  induction a using Quot.inductionOn with | h a =>
  induction b using Quot.inductionOn with | h b =>
  intro k
  change walk x y a=walk x y b at k
  rcases contacts r s h a.1 b.1 _ (on_trip x y a) (k ▸ on_trip x y b) with e|⟨e,f⟩|⟨e,f⟩
  · obtain ⟨i,t⟩ := a
    obtain ⟨j,v⟩ := b
    change i=j at e
    subst j
    have l : t=v := segment_inj r s h i k
    subst v;rfl
  · exact Quot.sound (joint a b k e f)
  · exact (Quot.sound (joint b a k.symm e (k.symm.trans f))).symm

theorem cell_range {p : V} :
    p∈cell x y i 1 ↔ ∃ w, p∈edgesAt x y i w := by
  have k : edgesAt x y i .down=pin (x i) (y (i+1)) 1 := segment_symm ..
  constructor
  · rintro (((m|m)|m)|m)
    · exact ⟨.up,m⟩
    · exact ⟨.acrossY,m⟩
    · exact ⟨.down,by rwa [k]⟩
    · exact ⟨.acrossX,m⟩
  rintro ⟨w,m⟩
  cases w
  · exact .inl (.inl (.inl m))
  · exact .inl (.inl (.inr m))
  · exact .inl (.inr (by rwa [k] at m))
  · exact .inr m

theorem trace_range (r : Row (2*n+1) x) (s : Row (2*n+1) y) :
    range (trace r s)=board (2*n+1) x y := by
  ext p
  rw [in_board]
  constructor
  · rintro ⟨u,rfl⟩
    induction u using Quot.inductionOn with | h a =>
    exact ⟨_,a.1.1.isLt,cell_range.mpr ⟨a.1.2,on_trip x y a⟩⟩
  rintro ⟨i,l,m⟩
  obtain ⟨w,g⟩ := cell_range.mp m
  rw [edgesAt,arc,←Path.range_segment] at g
  obtain ⟨t,rfl⟩ := g
  exact ⟨Quot.mk _ ((⟨i,l⟩,w),t),rfl⟩

theorem board_knot (r : Row (2*n+1) x) (s : Row (2*n+1) y) (h : 1≤n) :
    Knot (board (2*n+1) x y) := by
  rw [←trace_range r s]
  exact ⟨(polygonCircle _).symm.trans (trace_embed r s h).toIsEmbedding.toHomeomorph⟩

theorem lattice_knot {p : Word} (v : IsPetalWord p) (l : 2≤p.length) : Knot (diagram p) := by
  have e : p.length=2*(p.length/2)+1 := by have := v.1;omega
  have a := row_col v.1
  have b := row_height v
  rw [normal l,lattice]
  set x := cols p.length
  change Row p.length x at a
  rw [e] at a b ⊢
  exact board_knot a b (by omega)

theorem word_knot {p : Word} (h : IsPetalWord p) : Knot (diagram p) := by
  by_cases l : 2≤p.length
  · exact lattice_knot h l
  have e : TPlusStep p (tPlusAt p 0 0 false) := ⟨0,0,false,by omega,by omega,rfl⟩
  refine (insertion h e).symm.knot (lattice_knot ((StepM.tPlus e).preserves_isPetalWord h) ?_)
  rw [tPlusAt_length _ _ _ _ (by omega)];omega

end
end HardPetal.Board
