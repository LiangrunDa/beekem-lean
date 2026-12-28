module

public import Proofs.BeeKEM.Security.RepeatedPacket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {i : Slot q}

def target (pool : Earlier i → P.PK) (vs : Fin 2 → Version P) (pk : P.PK) : Patch P :=
  let v := if mem : pk ∈ List.ofFn pool then
      Batch.Pool.one (Batch.Pool.first pool pk mem) (vs 0) else vs 0
  ⟨(vs 0).focus, [vs 1, v]⟩

def selectedRow (x : Sample P i) : Row P i := (x.1.1, (x.2 0).2, x.2 1)

theorem upper_eq (x : Sample P i) : shown i x 1 = topBox (selectedRow x) := by
  simp [shown, versions, above, topBox, selectedRow, upper, send, Batch.Public.pack,
    Batch.encrypt, width, List.ofFn_succ]

theorem lower_eq (x : Sample P i) (pk : P.PK) (mem : pk ∈ List.ofFn (x.2 0).1.2) :
    Batch.Pool.one (Batch.Pool.first (x.2 0).1.2 pk mem) (shown i x 0) =
      Version.wrap (P := P) (x.2 0).1.1.1 (x.2 0).1.1.2 (x.2 1).1.1.1 (x.2 1).1.1.2 [pk]
        (Batch.Pool.byKey (x.2 0).1.2 (x.2 0).2 ((x.2 1).2 0)) :=
  Batch.Pool.one_wrap ⟨(x.2 0).1.1.1, (x.2 0).1.2⟩ (x.2 1).1.1.1 (x.2 0).1.1.2
    (x.2 1).1.1.2 (x.2 0).2 ((x.2 1).2 0) pk mem

theorem target_eq (K : Keys P) (u : Bool) (x : Sample P i) (pk : P.PK)
    (mem : pk ∈ List.ofFn (peers (overlay K u i x) u i)) :
    target (peers (overlay K u i x) u i) (shown i x) pk =
      (generated (overlay K u i x) u i pk).path := by
  rw [peer_table] at mem
  simp only [target, generated, peer_table, dite_eq_left mem, upper_eq x, lower_eq x pk mem,
    self_book, refreshSelf, Function.update_self]
  rfl

end Proofs.BeeKEM.Security.Live.Repeated
