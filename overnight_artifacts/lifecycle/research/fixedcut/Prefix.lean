import Gap

/-! The two exchanges in Theorem 1.4. All d lower labels survive
untouched. A and B can have arbitrary entries, subject to parity. -/
namespace HardPetal.Fixed
open HardPetal.Block HardPetal.Chords HardPetal.Omega

def eight (d : Nat) (A B : Word) : Word :=
  [d,d+6,d+3,d+5] ++ band d 8 A ++ [d+1,d+4,d+2,d+7] ++ band d 8 B
private def ins (d : Nat) (A B : Word) : Word :=
  [d,d+8,d+3,d+7] ++ band d 10 A ++ [d+1,d+5,d+6,d+4,d+2,d+9] ++ band d 10 B
private def swap₁ (d : Nat) (A B : Word) : Word :=
  [d,d+8,d+4,d+6] ++ band d 10 A ++ [d+1,d+5,d+7,d+3,d+2,d+9] ++ band d 10 B
private def del (d : Nat) (A B : Word) : Word :=
  [d,d+6,d+2,d+4] ++ band d 8 A ++ [d+1,d+3,d+5,d+7] ++ band d 8 B
private def swap₂ (d : Nat) (A B : Word) : Word :=
  [d,d+5,d+3,d+4] ++ band d 8 A ++ [d+1,d+2,d+6,d+7] ++ band d 8 B

variable (d : Nat) (A B : Word)

private theorem insertion (h : d≤A.length+B.length) :
    TPlusStep (eight d A B) (ins d A B) := by
  let l := [d,d+6,d+3,d+5] ++ band d 8 A ++ [d+1]
  let r := [d+4,d+2,d+7] ++ band d 8 B
  have k : TPlusStep (l++r)
      (l.map (gShift (d+5)) ++ [d+5,d+6] ++ r.map (gShift (d+5))) :=
    ⟨l.length,d+5,false,by simp,by simp [l,r]; omega,by simp [tPlusAt]⟩
  unfold l r at k
  simp (disch := omega) only [List.map_append,raiseBand] at k
  simpa +arith [eight,ins,gShift,List.append_assoc] using k

private theorem firstX (o : A.length%2=1) (e : B.length%2=0) (h : d≤A.length+B.length) :
    X (ins d A B) (swap₁ d A B) := by
  let l := [d,d+8,d+3,d+7] ++ band d 10 A ++ [d+1]
  let r := [d+6,d+4,d+2,d+9] ++ band d 10 B
  have a := atPair (d+3) (d+7) (r++[d,d+8]) (band d 10 A++[d+1]) (by simp [r]; omega)
  have g := shortX (d+3) l r (by simp [r,l]; omega) (by simp [r,l]; omega)
    (by simp +arith [r,l,outside (d:=d) (k:=10) (x:=d+5) (by omega) (by omega)])
    ⟨(d+3,d+7),by simpa [l,List.append_assoc] using a,by simp [samePair]⟩
    ⟨(d+6,d+4),by simp [r,pairsAdj],by simp [samePair]⟩
  unfold l r at g
  simp (disch := omega) only [List.map_append,List.map_cons,List.map_nil,fixed] at g
  simpa +arith [ins,swap₁,List.append_assoc,swapMW] using g

private theorem firstD : D (swap₁ d A B) (del d A B) := by
  have g := erase ([d,d+8,d+4,d+6] ++ band d 10 A ++ [d+1,d+5,d+7])
    ([d+9] ++ band d 10 B) (d+3) (d+2) (by omega)
  simp (disch := omega) only [List.map_append,List.map_cons,List.map_nil,lower (k:=8)] at g
  simpa +arith [swap₁,del,List.append_assoc,dec] using g

private theorem secondX (o : A.length%2=1) (e : B.length%2=0) (h : d≤A.length+B.length) :
    X (del d A B) (swap₂ d A B) := by
  let l := [d,d+6,d+2]
  let r := band d 8 A ++ [d+1,d+3,d+5,d+7] ++ band d 8 B
  have a := atPair (d+6) (d+2) (r++[d]) [] (by simp [r]; omega)
  have b := atPair (d+3) (d+5) (band d 8 A ++ [d+1]) ([d+7] ++ band d 8 B ++ l)
    (by simp; omega)
  have g := shortX (d+2) l r (by simp [r,l]; omega) (by simp [r,l]; omega)
    (by simp +arith [r,l,outside (d:=d) (k:=8) (x:=d+4) (by omega) (by omega)])
    ⟨(d+6,d+2),by simpa [l,List.append_assoc] using a,by simp [samePair]⟩
    ⟨(d+3,d+5),by simpa [r,List.append_assoc] using b,by simp [samePair]⟩
  unfold l r at g
  simp (disch := omega) only [List.map_append,List.map_cons,List.map_nil,fixed] at g
  simpa +arith [del,swap₂,List.append_assoc,swapMW] using g

private theorem finalD : Down (swap₂ d A B) (A++B) := by
  have a := delete [d,d+5] (band d 8 A ++ [d+1,d+2,d+6,d+7] ++ band d 8 B)
    (d+3) (d+4) (by omega)
  have b := delete ([d,d+3] ++ band d 6 A) ([d+4,d+5] ++ band d 6 B)
    (d+1) (d+2) (by omega)
  have c := delete [] (band d 4 A ++ [d+2,d+3] ++ band d 4 B) d (d+1) (by omega)
  have f := delete (band d 2 A) (band d 2 B) d (d+1) (by omega)
  simp (disch := omega) only [List.map_append,List.map_cons,
    lower (k:=6),lower (k:=4),lower (k:=2),lower (k:=0),
    List.append_assoc,List.cons_append,List.nil_append] at a b c f
  simp +arith [dec] at a b c f
  simpa [swap₂,List.append_assoc] using a.trans (b.trans (c.trans f))

theorem reduce_eight (o : A.length%2=1) (e : B.length%2=0) (h : d≤A.length+B.length) :
    Opening (eight d A B) (A++B) :=
  ⟨_,_,_,_,_,cyclicEq_refl _,insertion d A B h,firstX d A B o e h,firstD d A B,
   secondX d A B o e h,finalD d A B⟩

end HardPetal.Fixed
#print axioms HardPetal.Fixed.reduce_eight
