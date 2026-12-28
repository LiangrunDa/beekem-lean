module

public import Proofs.BeeKEM.Security.Batch

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

variable {N : Nat} {P : Suite}

def one (i : Fin N) (v : Version P) : Version P :=
  { v with boxes := v.boxes[i.val]?.toList }

theorem box_pack (p : Public P N) (pk : P.PK) (ct : Fin N → P.CT) (i : Fin N) :
    (p.pack pk ct).boxes[i.val]? = some (p.peer i, ct i) := by
  simp [Public.pack, i.isLt]

theorem one_pack (p : Public P N) (pk : P.PK) (ct : Fin N → P.CT) (i : Fin N) :
    one i (p.pack pk ct) = ⟨pk, p.focus, [(p.peer i, ct i)]⟩ := by
  rw [one, box_pack]
  rfl

theorem one_encrypt (p : Public P N) (pk : P.PK) (d : Fin N → P.DK) (m : P.SK)
    (r : Fin N → P.Coins) (i : Fin N) :
    one i (p.pack pk (encrypt (P := P) d m r)) =
      ⟨pk, p.focus, [(p.peer i, P.enc (d i) m (r i))]⟩ :=
  one_pack p pk _ i

theorem peers_pack (p : Public P N) (pk : P.PK) (ct : Fin N → P.CT) :
    (p.pack pk ct).boxes.map Prod.fst = List.ofFn p.peer := by
  rw [Public.pack, List.map_ofFn]
  rfl

section First

variable {α β : Type} [DecidableEq α] (y : Fin N → α) (a : α) (ha : a ∈ List.ofFn y)

def first : Fin N := ⟨(List.ofFn y).idxOf a, by
  simpa using List.idxOf_lt_length_of_mem ha⟩

theorem first_eq : y (first y a ha) = a := by
  have e := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  rw [List.getElem_ofFn] at e
  exact e

def byKey (x : Fin N → β) (fallback : β) (q : α) : β :=
  if h : q ∈ List.ofFn y then x (first y q h) else fallback

theorem byKey_mem (x : Fin N → β) (fallback : β) :
    byKey y x fallback a = x (first y a ha) := by
  rw [byKey, dite_eq_left ha]

end First

theorem one_wrap (p : Public P N) (pk : P.PK) (sk m : P.SK)
    (r : Fin N → P.Coins) (fallback : P.Coins) (q : P.PK) (hq : q ∈ List.ofFn p.peer) :
    one (first p.peer q hq)
      (p.pack pk (encrypt (P := P) (fun i ↦ P.share (p.peer i) sk) m r)) =
    Version.wrap (P := P) p.focus sk pk m [q] (byKey p.peer r fallback) := by
  rw [one_encrypt, first_eq p.peer q hq]
  simp only [Version.wrap, List.map_cons, List.map_nil, byKey_mem p.peer q hq]

end Proofs.BeeKEM.Security.Batch.Pool
