import TrailMaximum

namespace HardPetal.Trail
open MedJM Shield PetalDescent
variable {p q r u v : Word} {N B k : ℕ}

/-- A first decrease of a prescribed kind, simultaneously optimal
for the peak and the number of insertions, among all allowed paths. -/
def Optimal (t : Path p q) (H i : ℕ) :=
  t.ordinary ∧ t.first ∧ t.peak=H ∧ t.inserts=i ∧
  ∀ r, ∀ z : Path p r, r.length<p.length → H≤z.peak ∧ i≤z.inserts

open Op
def seven (n : ℕ) : List (Op × ℕ) :=
  [(add,n+2),(add,n+4),(exchange,n+4),(exchange,n+4),(drop,n+2),(drop,n),(drop,n-2)]
def four (n : ℕ) : List (Op × ℕ) :=
  [(add,n+2),(exchange,n+2),(drop,n),(drop,n-2)]

theorem certificate {H i : ℕ} {t : Path p q}
    (g : ∀ B, (∃ q : Word, ReachableBounded B p q ∧ q.length<p.length) ↔ H≤B)
    (d : H=p.length+2*i) (o : t.ordinary) (f : t.first) (j : t.inserts=i) :
    Optimal t H i := by
  have b (r : Word) (z : Path p r) (l : r.length<p.length) : H≤z.peak ∧ i≤z.inserts := by
    have h := (g _).mp ⟨_,z.bounded,l⟩
    have := z.ceiling
    exact ⟨h,by omega⟩
  have h := (b q t f.1).1
  have := t.ceiling
  exact ⟨o,f,by omega,j,b⟩

theorem plus (h : 2≤k) :
    ∃ t : Path (linearWord (2*k)) (PetalDescent.Seven.endpoint (k-2)),
      t.steps=seven (4*k+1) ∧ Optimal t (4*k+5) 2 := by
  let j := k-2
  obtain ⟨p,q,r,s,u,v,w,x,y,i,c,i',c',ex,c'',ex',d,f,g,
    lp,lq,lr,ls,lu,lv,lw,lx,ly,lz⟩ := PetalDescent.Seven.sevenMoves j
  have b := (theorem12_plus h).2.2.2.1
  rw [show 2*k=2*j+4 by omega] at b ⊢
  let t : Path (linearWord (2*j+4)) (Seven.endpoint j) :=
    .step .add i (.step .cut c (.step .add i' (.step .cut c' (.step .exchange ex
      (.step .cut c'' (.step .exchange ex' (.step .drop d (.step .drop f
        (.step .drop g (.stop _))))))))))
  have l : (linearWord (2*j+4)).length=4*k+1 := by simp;omega
  have e : t.steps=seven (4*k+1) := by
    simp [t,Path.steps,seven]
    omega
  rw [←l] at b
  refine ⟨t,e,certificate b (by omega) ?_ ?_ ?_⟩
  · simp [Path.ordinary,e,seven]
  · dsimp [j] at lz
    simp [Path.first,e,seven,l,lz]
    omega
  · simp [Path.inserts,e,seven]

theorem minus (h : 1≤k) :
    ∃ t : Path (linearWord (2*k+1)) (PetalDescent.W (k-1)),
      t.steps=four (4*k+3) ∧ Optimal t (4*k+5) 1 := by
  obtain ⟨u,v,w,x,y,i,c,e,d,g,rfl,lu,lv,lw,lx,ly⟩ := PetalDescent.fourMoves k h
  let t : Path (linearWord (2*k+1)) (PetalDescent.W (k-1)) :=
    .step .add i (.step .cut c (.step .exchange e (.step .drop d (.step .drop g (.stop _)))))
  have l : (linearWord (2*k+1)).length=4*k+3 := by simp;omega
  have o : t.steps=four (4*k+3) := by simp [t,Path.steps,four,lu,lw,lx,ly]
  have b := (theorem12_minus h).2.2.2.1
  rw [←l] at b
  refine ⟨t,o,certificate b (by omega) ?_ ?_ ?_⟩
  · simp [Path.ordinary,o,four]
  · simp [Path.first,o,four,l]
    omega
  · simp [Path.inserts,o,four]

end HardPetal.Trail
