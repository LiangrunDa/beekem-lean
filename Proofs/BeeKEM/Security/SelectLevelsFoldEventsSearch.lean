module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEventsProbe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

variable (B : Fin N → Storage.Table m q) (h k : Nat) (i : Slot q) (t : Transcript (User m))

def search : Tick (Option (Fin N)) :=
  let r := Wide.Select.Meter.first (fun a ↦ probe (B a) h k i t) (List.finRange N)
  ⟨r.value,r.steps + 4*N + 2⟩

theorem search_value : (search B h k i t).value =
    (List.finRange N).find? (fun a ↦ (probe (B a) h k i t).value) :=
  first_value _ _

theorem exists_iff : (search B h k i t).value.isSome = true ↔ ∃ a, Works (B a) h k i t := by
  simp only [search_value,List.find?_isSome,List.mem_finRange,true_and,probe_iff]

theorem found {a : Fin N} (yes : (search B h k i t).value = some a) : Works (B a) h k i t := by
  rw [search_value] at yes
  have saved := List.find?_some yes
  exact (probe_iff _ _ _ _ _).mp saved

def searchFee (m q h N : Nat) := scanBound N (probeFee m q h) + 4*N + 2

theorem search_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (search B h k i t).steps ≤ searchFee m q h N :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (first_steps List.length_finRange.le (fun a _ ↦ probe_steps (B a) h k i len views)) _) _

theorem search_poly {m q h N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pr : PolyBound N) :
    PolyBound (fun z ↦ searchFee (m z) (q z) (h z) (N z)) :=
  let fee := probe_poly pm pq ph
  ((scan_poly pr fee).add ((PolyBound.const 4).mul pr)).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
