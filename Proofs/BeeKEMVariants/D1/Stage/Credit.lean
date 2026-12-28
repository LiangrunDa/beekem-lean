module

public import Proofs.BeeKEMVariants.D1.Stage.Audit

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Controller Replay Vault

variable {P S W A : Type}
def readWord (s : Index Q M) (q : Fin Q) (u : Command M) (f : Addr Q M → Bool → W) :
    Option W :=
  match s.plan u with
  | .ask how j => some (f (sessionOf s q j) how)
  | _ => none

namespace Trace
variable (z : Trace Q M P S W A)

def coin (j : Addr Q M) (how : Bool) :=
  if how ∧ z.t ≤ j.val then z.ideal j else (z.lane j).1.word

theorem cells_at (q : Fin Q) :
    (z.step (q.val+1)).value.cells =
    (selectWord (z.idx q) q (z.cmd q) (z.deposited q)).2 := by
  rw [z.last]
  rfl

theorem put_away {B : ℕ} (v : Store B W) {i j : Fin B} (h : i ≠ j)
    (w : Option (Bool → W)) : put v j w i = v i := by
  cases e : v j <;> cases w <;> simp [put,e,h]

theorem future (b : Fin Q) (n : ℕ) (le : n ≤ b.val) :
    (z.step n).value.cells (session M b) = .empty := by
  induction n with
  | zero => rw [start]
  | succ n ih =>
    let q : Fin Q := ⟨n,(show n < b.val from le).trans b.isLt⟩
    have ne : session M b ≠ session M q :=
      fun eq ↦ (show q < b from le).ne' (slot_inj.mp eq).1
    have eq : z.deposited q (session M b) = .empty := by
      have h := ih (Nat.le_of_lt le)
      unfold deposited
      rw [(z.same q).2.2.1]
      exact (put_away _ ne _).trans h
    rw [show n+1 = q.val+1 from rfl,cells_at,selectWord]
    split
    · rename_i s j _
      by_cases e : session M b = sessionOf (z.idx q) q j
      · unfold take
        rw [← e,eq]
        exact eq
      unfold take
      cases z.deposited q (sessionOf (z.idx q) q j) <;> simp [e,eq]
    exact eq

theorem put_here (live : (z.idx q).live (z.cmd q)) :
    z.deposited q (session M q) = .fresh (z.coin (session M q)) := by
  unfold deposited
  rw [(z.same q).2.2.1]
  simp [put,z.future q q.val le_rfl,load,live]
  rfl

theorem put_other {b : Fin Q} (ne : q ≠ b) :
    z.deposited q (session M b) = (z.step q.val).value.cells (session M b) := by
  have sep : session M b ≠ session M q := fun eq ↦ ne (slot_inj.mp eq).1.symm
  unfold deposited
  rw [(z.same q).2.2.1]
  exact put_away _ sep _

theorem read_slot {j : ℕ} {s : Bool}
    (hit : (z.idx q).plan (z.cmd q) = .ask s j) :
    let h := (z.idx q).state
    j ∈ h.hist.seen ∧ ((h.hist.event j).row).isSome ∧ j ∉ h.used ∧
      j ∈ (z.base (q.val+1)).state.used := by
  rw [z.ending,after]
  cases eq : z.cmd q with
  | inl _ =>
    rw [eq] at hit
    contradiction
  | inr r =>
    rw [eq] at hit
    have req : Ledger.plan (z.idx q).state r = .ask s j := hit
    obtain ⟨u,c,_,_,row,_⟩ := Ledger.ask_log req
    exact ⟨Ledger.ask_seen req,by rw [row]; rfl,Ledger.ask_fresh req,Ledger.ask_mem req⟩

theorem select_preserves {j : ℕ} {b : Fin Q}
    (lookup' : lookup z.flags j = some b)
    (unused : j ∉ (z.base (q.val+1)).state.used) :
    (z.step (q.val+1)).value.cells (session M b) = z.deposited q (session M b) := by
  rw [z.cells_at,selectWord]
  split
  · rename_i s i req
    obtain ⟨known,_,_,mem⟩ := z.read_slot req
    obtain ⟨a,_,ha,h'⟩ := (z.certified q).old known
    have ne : session M b ≠ session M a := by
      intro eq
      have ij := lookup_unique (ha.trans (congrArg some (slot_inj.mp eq).1.symm)) lookup'
      exact unused (ij ▸ mem)
    rw [sessionOf,h',Option.getD_some]
    unfold take
    cases z.deposited q (session M a) <;> simp [ne]
  rfl

theorem funded {j : ℕ} {b : Fin Q} (n : ℕ) (le : n ≤ Q)
    (mem : j ∈ (z.base n).state.hist.seen)
    (row : ((z.base n).state.hist.event j).row.isSome)
    (unused : j ∉ (z.base n).state.used)
    (h : lookup z.flags j = some b) :
    (z.step n).value.cells (session M b) = .fresh (z.coin (session M b)) := by
  induction n with
  | zero =>
    rw [base,start] at mem
    exact (Finset.notMem_empty _ mem).elim
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    rw [show n+1 = q.val+1 from rfl,z.select_preserves (q := q) h unused]
    by_cases prior : j ∈ (z.idx q).state.hist.seen
    · obtain ⟨a,lt,lookup',_⟩ := (z.certified q).old prior
      have eq := Option.some.inj (lookup'.symm.trans h)
      subst a
      rw [z.put_other (show q ≠ b from (show b < q from lt).ne')]
      have no : j ∉ (z.idx q).state.used := fun m ↦ unused ((z.log_inc q).used m)
      rw [show n+1 = q.val+1 from rfl,(z.log_inc q).hist.event j prior] at row
      rw [z.old] at prior row no
      exact ih (Nat.le_of_lt le) prior row no
    · cases pub : (z.idx q).event (z.cmd q) with
      | none =>
        rw [show n+1 = q.val+1 from rfl,z.ending,after,(Index.pass q pub).1] at mem
        contradiction
      | some a =>
        rw [show n+1 = q.val+1 from rfl,z.ending,after,(Index.send q pub).1] at mem row
        obtain rfl : j = (z.idx q).state.hist.rank := by
          change j ∈ insert (z.idx q).state.hist.rank (z.idx q).state.hist.seen at mem
          exact (Finset.mem_insert.mp mem).resolve_right prior
        rw [History.publish_event] at row
        have eq : b = q := Option.some.inj (h.symm.trans (z.birth pub))
        subst b
        exact z.put_here (Index.live_iff.mpr ⟨a,pub,row⟩)

theorem credit {j : ℕ} {s : Bool}
    (hit : (z.idx q).plan (z.cmd q) = .ask s j) :
    z.deposited q (sessionOf (z.idx q) q j) =
      .fresh (z.coin (sessionOf (z.idx q) q j)) := by
  obtain ⟨known,row,no,_⟩ := z.read_slot hit
  obtain ⟨a,lt,ha,h'⟩ := (z.certified q).old known
  rw [sessionOf,h',Option.getD_some,z.put_other (show q ≠ a from (show a < q from lt).ne')]
  rw [z.old] at known row no
  exact z.funded q.val q.isLt.le known row no ha

theorem word_eq (q : Fin Q) :
    (selectWord (z.idx q) q (z.cmd q) (z.deposited q)).1 =
      readWord (z.idx q) q (z.cmd q) z.coin := by
  rw [readWord,selectWord]
  cases h : (z.idx q).plan (z.cmd q) with
  | ask s j => simp only [take,z.credit h]
  | _ => rfl

end Trace

end BeeKEMVariants.Dynamic.Stage
