import FrequencyBase

namespace PetalProbability.Frequency
open HardPetal Chords Block Omega Lanes FigureEight
variable {m u i j k a b d r : ℕ} {p q w v : Word} {t : Table}

namespace S4

noncomputable def t5a : Batch 0 :=
  ⟨laneTable% "freq5a.bin",0,[]⟩

noncomputable def t7a : Batch 1 :=
  ⟨laneTable% "freq7a.bin",0,[]⟩

noncomputable def t7b : Batch 1 :=
  ⟨laneTable% "freq7b.bin",0,[]⟩

noncomputable def t9a : Batch 2 :=
  ⟨laneTable% "freq9a.bin",0,[]⟩

noncomputable def t9b : Batch 2 :=
  ⟨laneTable% "freq9b.bin",0,[]⟩

noncomputable def t9c : Batch 2 :=
  ⟨laneTable% "freq9c.bin",0,[]⟩
noncomputable def h9c : List Hint := laneHints% "freq9clinks.bin"

noncomputable def t9d : Batch 2 :=
  ⟨laneTable% "freq9d.bin",0,[]⟩
noncomputable def h9d : List Hint := laneHints% "freq9dlinks.bin"

noncomputable def t11a : Batch 3 :=
  ⟨laneTable% "freq11a.bin",10,[5209,7731,8164,8165,8178,8179]⟩

noncomputable def t11b : Batch 3 :=
  ⟨laneTable% "freq11b.bin",10,[626,16429]⟩

noncomputable def t11c : Batch 3 :=
  ⟨laneTable% "freq11c.bin",10,[]⟩
noncomputable def h11c : List Hint := laneHints% "freq11clinks.bin"

noncomputable def t11d : Batch 3 :=
  ⟨laneTable% "freq11d.bin",10,[]⟩
noncomputable def h11d : List Hint := laneHints% "freq11dlinks.bin"

noncomputable def t13a : Batch 4 :=
  ⟨laneTable% "freq13a.bin",12,[7282,578863,925976,986504,995169,995170,995547,995565,995572,995573]⟩

noncomputable def t13b : Batch 4 :=
  ⟨laneTable% "freq13b.bin",12,[]⟩

noncomputable def t13c : Batch 4 :=
  ⟨laneTable% "freq13c.bin",12,[]⟩
noncomputable def h13c : List Hint := laneHints% "freq13clinks.bin"

noncomputable def t13d : Batch 4 :=
  ⟨laneTable% "freq13d.bin",12,[]⟩
noncomputable def h13d : List Hint := laneHints% "freq13dlinks.bin"

end S4
end PetalProbability.Frequency
