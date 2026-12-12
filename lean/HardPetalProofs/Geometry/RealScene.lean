import Scene
import GridEmbedding
import RelativeTriangle
namespace ReturnGrid
noncomputable section
open Set
theorem initialRange {k : ℤ} (hk : 1≤k) (b : Branch) (p : Space) :
    let l := layout k b
    p∈Set.range (embed l.n.toNat) ↔ ∃e,initial k b e ∧ p∈line e := by
  let n := (layout k b).n
  have hn : 0≤n := by cases b <;> simp [n,layout] <;> omega
  have eq : (n.toNat:ℤ)=n := Int.toNat_of_nonneg hn
  change p∈Set.range (embed n.toNat) ↔ _
  rw [rangeGrid]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨ge i,fromGrid hk b ?_,hi⟩
    obtain ⟨h₁,h₂⟩ := bounds i
    refine ⟨(idx i).1,h₁,?_,i.2,?_⟩
    · change _≤2*n; rwa [eq] at h₂
    · dsimp [ge]; change gridEdge _ _ _=gridEdge n _ _; rw [eq]; rfl
  · rintro ⟨e,he,hp⟩
    obtain ⟨j,hj,hm,t,rfl⟩ := toGrid hk b he
    have hj' : (j.toNat:ℤ)=j := Int.toNat_of_nonneg hj
    let i : EdgeIndex n.toNat := (⟨j.toNat,by change j≤2*n at hm; omega⟩,t)
    refine ⟨i,?_⟩
    simpa only [ge,idx,i,eq,hj'] using hp

theorem finiteRemaining {k : ℤ} (hk : 1≤k) (s : Move) :
    let l := layout k s.branch
    ∃L : List (Space × Space), AmbientTriangle.carriers L=remaining s l := by
  classical
  let l := layout k s.branch
  let gs := (List.range (2*l.n+1).toNat).flatMap (fun (j : ℕ)=>[Step.up,.acrossY,.down,.acrossX].map (gridEdge l.n (j:ℤ)))
  let rs := (gs ++ fixedReturn s l (s.cut l).src ++ (s.cut l).pre ++ (s.cut l).post).filter
    (fun e=>decide (rest s l e))
  have covered (e : Edge) (hr : rest s l e) : e∈rs := by
    have mem : e∈gs ++ fixedReturn s l (s.cut l).src ++ (s.cut l).pre ++ (s.cut l).post := by
      rcases hr with h|h
      · obtain ⟨j,hj,hm,i,rfl⟩ := toGrid hk s.branch (Or.inl h)
        have hcast := Int.toNat_of_nonneg hj
        have inGS : gridEdge l.n j i ∈gs := by
          apply List.mem_flatMap.mpr
          refine ⟨j.toNat,List.mem_range.mpr ?_,List.mem_map.mpr ⟨i,by cases i <;> simp,by rw [hcast]⟩⟩
          change j≤2*l.n at hm; omega
        simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inl inGS))
      · simp only [List.mem_append] at h ⊢; tauto
    simpa [rs,hr] using mem
  refine ⟨rs.map (fun e=>(point e.a,point e.b)),?_⟩
  ext p; constructor
  · rintro ⟨ab,hm,hp⟩
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
    have hr := (List.mem_filter.mp he).2
    exact ⟨e,of_decide_eq_true hr,hp⟩
  · rintro ⟨e,he,hp⟩
    exact ⟨_,List.mem_map.mpr ⟨e,covered e he,rfl⟩,hp⟩
end
end ReturnGrid
