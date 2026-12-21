import AffineReject

namespace HardPetal.AffineTest
open Angular Flat Zone
noncomputable section
variable {n i j k b d e p : ℕ} {w : Word} {G H : Type} [Group G] [CommGroup H] {a : ℕ → G}

variable [Fact (Nat.Prime p)]

def vector (m : (F p)ˣ) (v : Word) (i : ℕ) : Aff (F p) := ⟨m,v[i]!⟩

def probe (p : ℕ) [Fact (Nat.Prime p)] (d e n : ℕ) (w : Word) (c r : ℕ) (v : Word) :=
  if h : (c:F p)*r=1 then
    let m : (F p)ˣ := ⟨c,r,h,(mul_comm ..).trans h⟩
    let z := vector m v
    decide ((c:F p)^d=1) && decide ((c:F p)^e≠1) && decide ((z 1).offset≠(z 0).offset) &&
      (List.range (N n-1)).all fun j =>
        let u := run n w z (j+1) (N n)
        decide (u.slope.val=1) && decide (u.offset=0)
  else false

theorem accepted (f : Legal w n) {c r : ℕ} {v : Word} (g : probe p d e n w c r v=true) :
    distinguish (F p) d e w := by
  rw [detects f]
  unfold probe at g
  split at g
  next h =>
    let m : (F p)ˣ := ⟨c,r,h,(mul_comm ..).trans h⟩
    let z := vector m v
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at g
    obtain ⟨⟨⟨y,t⟩,a⟩,u⟩ := g
    have j := f.depth
    refine ⟨z,?_,?_,?_,1,by unfold N;omega,a⟩
    · intro b o l
      obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
      have k := u b (by omega)
      exact Aff.ext (Units.ext k.1) k.2
    · exact Units.ext (by simpa [z,vector,m] using y)
    intro x
    exact t (by simpa [z,vector,m] using congrArg Units.val x)
  contradiction

theorem family (t : 1≤n) : Legal (linearWord n) n :=
  ⟨linearWord_isPetalWord n,t,linearWord_length _⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem five : distinguish (F 3) 2 1 (linearWord 2) :=
  accepted (family (by decide)) (c:=2) (r:=2) (v:=[0,2,2,1,0]) (by decide +kernel)

theorem seven : distinguish (F 3) 2 1 (linearWord 3) :=
  accepted (family (by decide)) (c:=2) (r:=2) (v:=[0,1,2,2,1,1,0]) (by decide +kernel)

theorem nine : distinguish (F 5) 2 1 (linearWord 4) :=
  accepted (family (by decide)) (c:=4) (r:=4) (v:=[0,4,4,3,3,2,4,1,0]) (by decide +kernel)

theorem eleven : distinguish (F 5) 2 1 (linearWord 5) :=
  accepted (family (by decide)) (c:=4) (r:=4) (v:=[0,1,4,2,3,3,2,2,1,1,0]) (by decide +kernel)

theorem thirteen : distinguish (F 29) 14 7 (linearWord 6) :=
  accepted (family (by decide)) (c:=4) (r:=22)
    (v:=[0,13,13,18,18,11,11,15,27,21,22,1,0]) (by decide +kernel)

theorem fifteen : distinguish (F 29) 14 7 (linearWord 7) :=
  accepted (family (by decide)) (c:=4) (r:=22)
    (v:=[0,7,9,2,15,18,19,19,12,12,17,17,1,1,0]) (by decide +kernel)

theorem figure : distinguish (F 5) 2 1 FigureEight.target :=
  accepted (n:=3) ⟨(isPetalWordB_true_iff _).mp (by decide +kernel),by decide,rfl⟩
    (c:=4) (r:=4) (v:=[0,1,2,3,3,1,0]) (by decide +kernel)

end
end HardPetal.AffineTest
