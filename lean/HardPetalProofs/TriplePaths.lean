import TripleMove

/-! Fixed-cut paths printed in the proof of Theorem 1.5. Compare ShieldCertificates
for independent paths without a condition on the initial move types. -/
namespace HardPetal.Shield
open HardPetal.Chords HardPetal.Block HardPetal.Omega
variable {p q w t x y u v : Word} {z B C N : Nat}

/-- Execute I [I X D], then the ordinary suffix. The visible cap starts
two above the length of p. The two internal steps are hidden only after
checking all three operations. -/
def compressed (p : Word) : List Op → Option Word
  | .I i h s :: .I j m r :: .X a b d :: .D e :: tail => do
    let u ← next p (.I i h s)
    if u.length>p.length+2 then none else
      let x ← next u (.I j m r)
      let y ← next x (.X a b d)
      let v ← next y (.D e)
      run (p.length+2) v tail
  | _ => none

def checked (p : Word) (ops : List Op) : Bool :=
  certified p ops && decide (compressed p ops = some [0])

def short9 : List Op :=
  [.I 6 4 false, .I 10 5 false, .X 3 1 4, .D 0, .X 6 4 7,
   .D 3, .D 6, .D 0, .D 0, .D 1]
def short11 : List Op :=
  [.I 8 4 false, .I 12 5 false, .X 3 1 4, .D 0, .X 6 3 8,
   .D 4, .D 5, .D 2, .X 3 0 5, .D 4, .D 1, .D 1]
def short13 : List Op :=
  [.I 7 5 false, .I 3 6 false, .X 12 7 14, .D 15, .X 4 1 6,
   .D 7, .D 5, .D 2, .D 5, .D 4, .D 3, .D 0]
def short15 : List Op :=
  [.I 11 15 true, .I 7 16 false, .X 0 1 17, .D 2, .X 13 11 14,
   .D 10, .D 13, .D 11, .D 9, .D 0, .D 2, .D 1, .D 0]

theorem nine_short : checked W9 short9 := by decide +kernel
theorem eleven_short : checked W11 short11 := by decide +kernel
theorem thirteen_short : checked W13 short13 := by decide +kernel
theorem fifteen_short : checked W15 short15 := by decide +kernel

theorem choose_short {r : Nat} (hr : r<8) (even : r%2=0) :
    ∃ p ops, checked p ops ∧ p.length=9+r := by
  have : r=0 ∨ r=2 ∨ r=4 ∨ r=6 := by omega
  rcases this with rfl|rfl|rfl|rfl
  · exact ⟨_,_,nine_short,rfl⟩
  · exact ⟨_,_,eleven_short,rfl⟩
  · exact ⟨_,_,thirteen_short,rfl⟩
  · exact ⟨_,_,fifteen_short,rfl⟩

theorem short_relative {ops : List Op} (h : checked p ops) (hq : IsPetalWord (z::t)) :
    Once ((surround z t p).length+2) (surround z t p) (z::t) := by
  have fr := (List.nodup_cons.mp hq.nodup).1
  have hz : z≤t.length := by
    have := hq.mem_lt (x:=z) (by simp)
    simp only [List.length_cons] at this
    omega
  have ev : t.length%2=0 := by
    have := hq.1
    simp only [List.length_cons] at this
    omega
  have g : compressed p ops = some [0] := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
  unfold compressed at g
  split at g
  · simp only [bind,Option.bind_eq_some_iff] at g
    obtain ⟨u,i,r⟩ := g
    split at r
    · contradiction
    · rename_i le
      simp only [Option.bind_eq_some_iff] at r
      obtain ⟨x,j,y,k,v,l,endp⟩ := r
      have tail := run_sound fr hz ev endp
      rw [singleton] at tail
      have pre := next_sound fr hz ev (by omega : p.length≤p.length+2)
        (by omega : u.length≤p.length+2) _ i
      exact Once.mono ⟨_,_,pre,triple_record fr hz ev j k l,tail⟩ (by simp;omega)
  · contradiction

end HardPetal.Shield
#print axioms HardPetal.Shield.choose_short
#print axioms HardPetal.Shield.short_relative
