module

public import Proofs.BeeKEM.Security.PhaseTrafficGuard
public import Proofs.BeeKEM.Security.LotteryCostRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Guard

open Wide.Select.Common.Pack
open Learning (Replayed Ground)
variable {B W p : Nat} {l : Wide.Slot q}

open Cost (Tick scanBound scan_poly ViewBound)
open Common.Pack.Meter (Routine Slicer)
variable {D : Online m q B} {F : Feature m q W} (A : Routine D) (V : Feature.Program F)

def read (b : Fin B) (xs : List (Query (User m))) (j : Wide.Slot q) : Tick Bool :=
  let slice := (Slicer.through (m := m)).take j xs
  let feature := V.run j slice.value
  let bit := A.read b j (Feature.key m feature.value)
  ⟨bit.value,slice.steps+feature.steps+bit.steps+5⟩

theorem read_value (b : Fin B) (xs : List (Query (User m))) (j : Wide.Slot q) :
    (read A V b xs j).value = (localMask D F b xs).row j := by
  simp only [read,Slicer.value,V.value,A.read_value]
  rfl

def readPrice (q p : Nat) := Slicer.price q + p + p + 5

theorem read_steps (cheap : A.Within p) (simple : V.Within p)
    (b : Fin B) (xs : List (Query (User m))) (j : Wide.Slot q)
    (len : xs.length ≤ q+1) (views : ViewBound xs (q+1)) :
    (read A V b xs j).steps ≤ readPrice q p := by
  obtain ⟨size,limits⟩ := Slicer.through.limits j xs len views
  have features := simple j _ size limits
  have answer := cheap.read b j (Feature.key m (V.run j (Slicer.through.take j xs).value).value)
    (Nat.succ_pos _) (by intro u v leak; simp [Feature.key] at leak)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Slicer.through_within j xs len views) features) answer) 5

def probe (b : Fin B) (xs : List (Query (User m))) (M : Mask m q) : Tick Bool :=
  let leaf := Cost.every (List.finRange (m+1)) fun u ↦
    let z := A.initial b u
    ⟨!M.initial u || z.value,z.steps+4⟩
  let rows := Cost.every (List.finRange (q+1)) fun j ↦
    let z := read A V b xs j
    ⟨!M.row j || z.value,z.steps+4⟩
  ⟨leaf.value && rows.value,leaf.steps+rows.steps+1⟩

theorem probe_value (b : Fin B) (xs : List (Query (User m))) (M : Mask m q) :
    (probe A V b xs M).value = subset M (localMask D F b xs) := by
  apply Bool.eq_iff_iff.mpr
  simp only [probe,subset,Bool.and_eq_true,Cost.every_true,List.all_eq_true,A.initial_value,
    read_value]
  rfl

def probePrice (m q p : Nat) :=
  scanBound (m+1) (p+4) + scanBound (q+1) (readPrice q p+4) + 1

theorem probe_steps (cheap : A.Within p) (simple : V.Within p)
    (b : Fin B) (xs : List (Query (User m))) (M : Mask m q)
    (len : xs.length ≤ q+1) (views : ViewBound xs (q+1)) :
    (probe A V b xs M).steps ≤ probePrice m q p := by
  refine Nat.add_le_add_right (Nat.add_le_add ?_ ?_) 1
  · exact Cost.every_steps List.length_finRange.le (fun u _ ↦ Nat.add_le_add_right (cheap.initial b u) 4)
  · exact Cost.every_steps List.length_finRange.le
      (fun j _ ↦ Nat.add_le_add_right (read_steps A V cheap simple b xs j len views) 4)

def run (b : Fin B) (i : Wide.Slot q) (xs : List (Query (User m))) : Tick Bool :=
  let history := Frontier.Work.replay none xs
  let req := Lottery.Audit.least (Syntax.dag history.value) (complete xs) i
  let result := probe A V b xs req.value
  ⟨result.value,history.steps+4*(m+1)+req.steps+result.steps+6⟩

theorem run_value (b : Fin B) (i : Wide.Slot q) (xs : List (Query (User m))) :
    (run A V b i xs).value = (program D F).read b i xs := by
  simp only [run,Frontier.Work.replay_value,Lottery.Audit.least_value,probe_value]
  rfl

def price (m q p : Nat) :=
  15*(q+1)+1+4*(m+1) + Lottery.Audit.leastBound m q (m+1+(q+1)) + probePrice m q p + 6 + p

theorem run_steps (cheap : A.Within p) (simple : V.Within p)
    (b : Fin B) (i : Wide.Slot q) (xs : List (Query (User m)))
    (len : xs.length ≤ q+1) (views : ViewBound xs (q+1)) :
    (run A V b i xs).steps ≤ price m q p := by
  have total : (complete xs).length ≤ m+1+(q+1) := by
    simpa only [complete,List.length_append,List.length_map,List.length_finRange] using
      Nat.add_le_add_left len (m+1)
  have bound : ViewBound (complete xs) (m+1+(q+1)) :=
    fun u v hit ↦ (views u v (complete_leak.mp hit)).trans (Nat.le_add_left ..)
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right ?_ _) (Lottery.Audit.least_steps _ _ i total bound))
    (probe_steps A V cheap simple b xs _ len views)) 6) (Nat.le_add_right _ _)
  rw [Frontier.Work.replay_steps]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 15 len) 1

def routine : Routine (program D F) where
  initial := A.initial
  read := run A V
  initial_value := A.initial_value
  read_value := run_value A V

theorem within (cheap : A.Within p) (simple : V.Within p) :
    (routine A V).Within (price m q p) :=
  ⟨fun b u ↦ (cheap.initial b u).trans (Nat.le_add_left _ _),run_steps A V cheap simple⟩

theorem price_poly {m q p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (q z) (p z)) :=
  let one := PolyBound.const 1
  let users := pm.add one
  let rows := pq.add one
  let four := PolyBound.const 4
  let localRead := (((Slicer.price_poly pq).add pp).add pp).add (PolyBound.const 5)
  let probeCost := ((scan_poly users (pp.add four)).add (scan_poly rows (localRead.add four))).add one
  let history := (((PolyBound.const 15).mul rows).add one).add (four.mul users)
  let least := Lottery.Audit.least_poly pm pq (users.add rows)
  (((history.add least).add probeCost).add (PolyBound.const 6)).add pp

end Guard
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
