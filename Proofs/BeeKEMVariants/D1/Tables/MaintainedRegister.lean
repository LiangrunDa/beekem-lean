module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedTape

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

open Head.LocalName HistoryPull.Named
open D1Wire.Meta (token archiveHeaders papers pool)

open D1Wire.Meta (station afterStation issued causal original_iff causal_stable
  inserted archive_later archive_real received paper_scope stored_stable received_stable
  cachePacket attach afterState cache_attach)

abbrev PacketAt (M : Nat) := Packet (Fin M) Unit

def paper (b : Fin Q) (x : Fin M) :=
  let old := (station tr b x).files.head?
  let now := (afterStation tr b x).files.head?
  if old.map Head.Note.seq = now.map Head.Note.seq then none else
    now.map fun p ↦ Packet.aux (note (address (tr.idx b).state) p)

def upload (b : Fin Q) : Option (PacketAt M) :=
  match (tr.idx b).plan (tr.cmd b) with
  | .publish e => some (.real (causal tr b e))
  | .receive x _ => paper tr b x
  | _ => none

theorem issued_at {rs : List Head.Link} (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (added : (afterStation tr q x).files = issued tr q x rs :: (station tr q x).files) :
    upload tr q = some (.aux (note (address (tr.idx q).state) (issued tr q x rs))) := by
  have ne : (station tr q x).files.head?.map Head.Note.seq ≠
      some (issued tr q x rs).seq := by
    intro eq
    obtain ⟨p,hp,seq⟩ := Option.map_eq_some_iff.mp eq
    have m : p ∈ (station tr q x).files := List.mem_of_mem_head? hp
    have lt : p.seq < (station tr q x).files.length :=
      ((paper_scope tr q.isLt.le x).readback (tr.base q.val).state.hist.dag p m).1
    exact lt.ne seq
  rw [upload,hit]
  simp only [paper,added,List.head?_cons,Option.map_some,ite_eq_right ne]

theorem archive_iff (n : Nat) (le : n ≤ Q) (p : PacketAt M) :
    pool tr n p ↔ ∃ b : Fin Q, b.val < n ∧ upload tr b = some p := by
  constructor
  · intro src
    cases src with
    | @main h mem =>
      obtain ⟨b,lt,e,pub,rfl⟩ := (original_iff tr le _).mp mem
      refine ⟨b,lt,?_⟩
      rw [causal_stable tr pub lt le,upload,Stage.Index.event_iff.mp pub]
    | @aux x p mem =>
      obtain ⟨b,lt,i,rs,got,add,rfl⟩ := inserted tr le p mem
      refine ⟨b,lt,?_⟩
      have m : issued tr b x rs ∈ (afterStation tr b x).files := by rw [add]; exact .head _
      have same := received_stable tr got m [] []
      rw [afterState,← stored_stable tr (show b.val+1 ≤ n from lt) le (y := x) m] at same
      have named := congrArg cachePacket same
      rw [cache_attach,cache_attach] at named
      rw [named]
      exact issued_at tr got add
  rintro ⟨b,lt,hit⟩
  unfold upload at hit
  cases cmd : (tr.idx b).plan (tr.cmd b) with
  | publish e =>
    rw [cmd] at hit
    obtain rfl := Option.some.inj hit
    exact archive_real tr (Stage.Index.event_iff.mpr cmd) lt le
  | receive y j =>
    rw [cmd] at hit
    change paper tr b y = some p at hit
    unfold paper at hit
    dsimp only at hit
    split at hit
    · contradiction
    obtain ⟨u,m,rfl⟩ := Option.map_eq_some_iff.mp hit
    have seen : u ∈ (afterStation tr b y).files := List.mem_of_mem_head? m
    exact archive_later tr cmd lt le seen [] []
  | _ => rw [cmd] at hit; contradiction

end BeeKEMVariants.Dynamic.Maintained
