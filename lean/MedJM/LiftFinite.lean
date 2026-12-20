import LiftShell

namespace HardPetal.Vertical
open AmbientTriangle Motion Atlas Joint
noncomputable section

variable {S : Type*} [TopologicalSpace S] {c : Placement S} {f : Fibre}

def plug : Joint.Law :=
  ⟨fun _ z _ => z,Joint.ins,.z,.t,.x,.y,.z⟩

def cell (p : AmbientTriangle.Piece) : ChartPiece where
  dom t z u := p.contains (Joint.ins t z u)
  reg := (Cell.poly p.halfspaces).pre plug.linear
  rule := ⟨fun t z u => p.affine.val (Joint.ins t z u),fun _ _ u => u,
    plug.linear.pull (.form p.affine),Joint.identity⟩

theorem finite (s : Stopped f) : FinitePL (raise (c:=c) s) := by
  obtain ⟨L,m,a⟩ := f.fp.polyhedral
  refine ⟨L.map cell,?_,?_⟩
  · intro x
    obtain ⟨p,h,k⟩ := m (Joint.ins x.1.val (ht x) (pos x))
    exact ⟨_,List.mem_map.mpr ⟨p,h,rfl⟩,k⟩
  · intro q h x b
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,(a p hp _ b).symm,rfl⟩

theorem bothWays (s : Stopped f) :
    FinitePL (act (c:=c) s) ∧ FinitePL (act (c:=c) s).symm := ⟨finite s,finite s.rev⟩

end
end HardPetal.Vertical
#print axioms HardPetal.Vertical.bothWays
