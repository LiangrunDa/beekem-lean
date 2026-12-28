module

public import Proofs.BeeKEM.Security.GuardKeys

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {i : Slot q}

def packetAt (r : Earlier i) (vs : Fin 2 → Version P) : Patch P :=
  ⟨(vs 0).focus, [vs 1, Batch.Pool.one r (vs 0)]⟩

variable (u : Bool) (r : Earlier i) (x : Sample P i)

theorem lower_same :
    Batch.Pool.one r (shown i (adjusted u r x) 0) =
      Batch.Pool.one r (shown i x 0) := by
  unfold shown versions send
  rw [Batch.Pool.one_encrypt, Batch.Pool.one_encrypt, first_layer]
  have hit : pool u r x r = (x.2 0).1.2 r := Function.update_self ..
  simp only [hit, above, show (0 : Fin 2).val + 1 < 2 from by decide, ↓reduceDIte]
  rfl

theorem packet_same :
    packetAt r (shown i (adjusted u r x)) = packetAt r (shown i x) := by
  have upper : shown i (adjusted u r x) 1 = shown i x 1 := by
    rw [upper_eq, upper_eq, selectedRow, first_layer, last_layer]
    rfl
  have focus : (shown i (adjusted u r x) 0).focus = (shown i x 0).focus := by
    simp only [shown, versions, send, Batch.Public.pack, first_layer]
  rw [packetAt, packetAt, upper, focus, lower_same]

theorem packet_eq (K : Keys P) {pk : P.PK}
    (mem : pk ∈ List.ofFn (peers (world K u r x) u i))
    (chosen : Batch.Pool.first (peers (world K u r x) u i) pk mem = r) :
    packetAt r (shown i x) = (generated (world K u r x) u i pk).path := by
  rw [← packet_same u r x, ← target_eq K u (adjusted u r x) pk mem]
  change _ = target (peers (world K u r x) u i) _ _
  rw [target, dite_eq_left mem, chosen]
  rfl

end Proofs.BeeKEM.Security.Live.Repeated.Guard
