module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireDebt

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

abbrev Cell := Bool × Option Bool

def inspect (cells : List Cell) : Option D1Paid.Flags :=
  if cells.all (fun c ↦ c.2.isSome) then
    some ⟨cells.all Prod.fst,cells.all (fun c ↦ c.2.getD false)⟩
  else none

def collect (h : Header (Fin M)) (seen : Name (Fin M) → Bool) (settled : Bool)
    (cached : Ptr (Fin M) → Option Bool) : List Cell :=
  h.refs.map fun r ↦ (r.elim seen (fun _ ↦ settled),cached (ptr h.name.1 r))

theorem collected (h : Header (Fin M)) (seen : Name (Fin M) → Bool) (settled : Bool)
    (cached : Ptr (Fin M) → Option Bool) :
    (collect h seen settled cached).length = h.refs.length := List.length_map ..

def join (db : Cache (Fin M)) (paid : D1Paid.Bits (Fin M)) (k : Ptr (Fin M)) :=
  (db k).map fun _ ↦ paid k

theorem inspect_missing (h : Header (Fin M)) (seen : Name (Fin M) → Bool) (settled : Bool)
    (db : Cache (Fin M)) (paid : D1Paid.Bits (Fin M)) :
    inspect (collect h seen settled (join db paid)) = none ↔
      ¬ Ready db (.real (Sig := Unit) h) := by
  have valid : (collect h seen settled (join db paid)).all (fun c ↦ c.2.isSome) = true ↔
      Ready db (.real (Sig := Unit) h) := by
    simp only [collect,List.all_eq_true,List.forall_mem_map,Ready,Packet.refs,
      join,Option.isSome_map,Known]
    simp only [Option.isSome_iff_exists]
  rw [inspect]
  split
  · rename_i yes
    exact iff_of_false (by simp) (not_not.mpr (valid.mp yes))
  rename_i no
  exact iff_of_true rfl (mt valid.mpr no)

theorem inspect_present (h : Header (Fin M)) (seen : Name (Fin M) → Bool) (settled : Bool)
    (db : Cache (Fin M)) (paid : D1Paid.Bits (Fin M))
    (ready : Ready db (.real (Sig := Unit) h)) :
    inspect (collect h seen settled (join db paid)) =
      some ⟨scan seen settled h.refs,D1Paid.query paid (.real (Sig := Unit) h)⟩ := by
  have given (r) (mem : r ∈ h.refs) :
      join db paid (ptr h.name.1 r) = some (paid (ptr h.name.1 r)) := by
    obtain ⟨rs,eq⟩ := ready _ (List.mem_map_of_mem (f := ptr h.name.1) mem)
    rw [join,eq,Option.map_some]
  have yes : (collect h seen settled (join db paid)).all (fun c ↦ c.2.isSome) = true := by
    rw [List.all_eq_true]
    intro c mem
    obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
    simp only [given r hit,Option.isSome_some]
  rw [inspect,ite_eq_left yes]
  congr 2
  · simp [scan,collect,List.all_map,Function.comp_def]
  rw [Bool.eq_iff_iff,List.all_eq_true,D1Paid.query,List.all_eq_true]
  simp only [collect,Packet.refs,List.forall_mem_map]
  exact forall_congr' fun r ↦ forall_congr' fun mem ↦ by simp [given r mem]

def settledBits (st : Ledger.State (Fin M)) (x : Fin M) (xs : List (D1Wire.Meta.Item M)) :=
  D1Paid.bits (D1Paid.clear (D1Paid.received st x) (D1Paid.localRecords st x xs)) xs

def cells (n : ℕ) (b : Fin Q) (e : Event (Fin M)) (x : Fin M)
    (xs : List (D1Wire.Meta.Item M)) (db : Cache (Fin M)) :=
  let st := (tr.base n).state
  collect (D1Wire.Meta.causal tr b e) (D1Paid.done (D1Paid.received st x))
    (decide ((remaining tr n b e x).card = 0)) (join db (settledBits st x xs))

variable {xs : List (D1Wire.Meta.Item M)} {db : Cache (Fin M)}

theorem waiting (n : ℕ) (b : Fin Q) (e : Event (Fin M)) (x : Fin M) :
    inspect (cells tr n b e x xs db) = none ↔
      ¬ Ready db (.real (Sig := Unit) (D1Wire.Meta.causal tr b e)) := inspect_missing ..
theorem exact_flags (pub : tr.Posted b e) (prior : b.val < n) (bound : n ≤ Q)
    (path : Path (D1Wire.Meta.pool tr n) (fun _ ↦ none) xs db)
    (ready : Ready db (.real (Sig := Unit) (D1Wire.Meta.causal tr b e))) (x : Fin M) :
    inspect (cells tr n b e x xs db) =
      some (D1Paid.checks (tr.base n).state x (tr.idx b).state.hist.rank) := by
  have issued := D1Paid.issued_archive tr pub prior bound
  have same := D1Paid.issued_packet tr pub prior bound
  have ok := ready
  rw [← same] at ok
  have flags := D1Paid.flags_eq (D1Paid.material tr bound) (D1Paid.located_trace tr bound)
    path issued ok x
  rw [same,← D1Paid.flags_local] at flags
  rw [cells,inspect_present _ _ _ _ _ ready]
  congr 2
  · rw [Bool.eq_iff_iff]
    rw [decide_eq_true_eq]
    exact named_scan tr pub prior bound x
  exact congrArg D1Paid.Flags.paid flags

theorem visits (pub : tr.Posted b e) (n : ℕ) (x : Fin M)
    (xs : List (D1Wire.Meta.Item M)) (db : Cache (Fin M)) :
    let r := (cells tr n b e x xs db).length
    r = (refs tr b e).length ∧
    r ≤ D1Wire.Meta.beforeCount tr b e + 2 ∧
    (¬ D1Wire.forked tr b e → r ≤ 1) := by
  have eq : (cells tr n b e x xs db).length = (refs tr b e).length := collected ..
  exact ⟨eq,eq.le.trans (bounds tr pub).1,fun h ↦ eq.le.trans ((bounds tr pub).2 h)⟩

end Proofs.BeeKEM.Variants.C1.HotWire
