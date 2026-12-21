import TrailPeel

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

open Chords Block Omega

theorem peel_more {q v : Word} (s : Peel q p) (hq : IsPetalWord q) (c : covers q v) (b : below q v) :
    ∃ w : Word, IsPetalWord w ∧ w.length=q.length+8*v.length ∧
      covers w [] ∧ Peel w p := by
  match v with
  | [] => exact ⟨q,hq,by simp,c,s⟩
  | z::v =>
    obtain ⟨w,hw,lw,cw,bw,t⟩ := peel_block nine rfl hq c b
    have lu := show w.length=q.length+9-1 from lw
    have d := t.follow (s.plain.mono (by omega))
    obtain ⟨u,hu,l,cu,z⟩ := peel_more d hw cw bw
    rw [List.length_map] at l
    exact ⟨u,hu,by rw [List.length_cons];omega,cu,z⟩
termination_by v.length

theorem peel_cover (hq : IsPetalWord q) (c : covers q v) (b : below q v)
    (pos : 0<v.length) (hn : q.length+8*v.length≤N) (o : N%2=1) :
    ∃ w : Word, IsPetalWord w ∧ w.length=N ∧ covers w [] ∧ Peel w q := by
  cases v with
  | nil => contradiction
  | cons z v =>
    rw [List.length_cons] at hn
    let k := N-(q.length+8*(v.length+1))
    have kdef : k=N-(q.length+8*(v.length+1)) := rfl
    have ev : k%2=0 := by have := hq.1;omega
    obtain ⟨p,ops,cp,two,lp⟩ := choose_pair (Nat.mod_lt k (by decide : 0<8)) (by omega)
    obtain ⟨w,hw,lw,cw,bw,s⟩ := peel_block cp two hq c b
    let v' := v.map (shift z p.length) ++ List.replicate (k/8) 0
    have cv : covers w v' := by
      intro a b t e bad
      exact (cw _ _ _ e bad).imp (fun m => List.mem_append_left _ m) (fun m => List.mem_append_left _ m)
    have bv : below w v' := by
      intro x hx
      rcases List.mem_append.mp hx with g|g
      · exact bw x g
      have eq := (List.mem_replicate.mp g).2
      have := hw.2.1
      omega
    obtain ⟨u,hu,lu,cu,t⟩ := peel_more s hw cv bv
    simp only [v',List.length_append,List.length_map,List.length_replicate] at lu
    have e : u.length=N := by omega
    exact ⟨u,hu,e,cu,t⟩


end HardPetal.Trail
