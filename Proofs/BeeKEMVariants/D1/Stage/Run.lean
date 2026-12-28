module

public import Proofs.BeeKEMVariants.D1.Stage.Receipt

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Controller Replay Vault

structure Trace (Q M : ℕ) (P S W A : Type) where
  client : Client M P S W A
  anchor : Fin M
  k : ℕ
  π : Primitive P S W
  t : ℕ
  ideal : Addr Q M → W
  lane : Lane (Q*(M+1)) P S W

open Controller Replay Vault

variable {P S W A : Type}
namespace Trace
variable (z : Trace Q M P S W A)

def machine := actor z.client z.k Q z.anchor
def program := driver z.machine z.t z.ideal
def graph := tree z.π z.program
def run (n : ℕ) := prefixAt z.π z.program z.lane n
def step (n : ℕ) := z.run (n*(M+1))
def atEnd (q : Fin Q) := z.run (session M q).val
def app (q : Fin Q) := (z.atEnd q).value.app
def idx (q : Fin Q) := (z.app q).data.idx
def cmd (q : Fin Q) := command z.client (z.app q)
def flags (q : Fin Q) := ((z.idx q).event (z.cmd q)).isSome
def after (q : Fin Q) := (z.idx q).next q (z.cmd q)
def frame (q : Fin Q) := (z.idx q).work q (z.cmd q)
def packetAt (b : Addr Q M) :=
  emit z.π (role b) (fun r ↦ z.graph.edge r b z.lane) b z.lane
def patch (q : Fin Q) :=
  includePacket z.client (z.app q) q M (z.packetAt (session M q))
def deposited (q : Fin Q) :=
  put (z.atEnd q).value.cells (session M q)
    (load z.t z.ideal (session M q) ((z.idx q).live (z.cmd q))
      (some (z.lane (session M q)).1.word))
def keys (q : Fin Q) := available z.program z.lane (session M q)

theorem roles : z.program.role = Birth.role := rfl

theorem start : z.step 0 =
    (⟨⟨startApp z.client Q z.anchor, fun _ ↦ .empty⟩,∅⟩ :
      Outcome (Q*(M+1)) W (App Q M P W A)) := by
  rw [step,zero_mul]
  rfl

theorem advance (b : Addr Q M) :
    z.run (b.val+1) =
      let h := z.run b.val
      let w := consumeAt z.π z.program z.lane b h.value
      ⟨w.value,h.exposed ∪ w.exposed⟩ := by
  unfold run
  conv_lhs => rw [prefixAt,dite_eq_left b.isLt]

include z in
theorem hm : 0 < M := Nat.zero_lt_of_lt z.anchor.isLt

theorem wordAt (q : Fin Q) :
    (if z.program.role (session M q) = .session then
      some (z.lane (session M q)).1.word else none) =
      some (z.lane (session M q)).1.word := by
  rw [roles,session_role _ z.hm,ite_eq_left rfl]

theorem unit_at (q : Fin Q) (o : Fin (M+1)) :
    let b := slot q o
    let h := (z.run b.val).value
    consumeAt z.π z.program z.lane b h =
      ((feed z.client z.k h.app q o.val (z.packetAt b)).execute
        (put h.cells b (load z.t z.ideal b (h.app.data.idx.live (command z.client h.app))
          (word (role b) (z.lane b).1.word)))).run (available z.program z.lane b) := by
  dsimp only [consumeAt,program,driver,machine,actor]
  rw [unpack_slot]
  rfl

theorem machine_step (q : Fin Q) (o : Fin (M+1)) :
    let b := slot q o
    let prev := z.run b.val
    let h := prev.value
    let w := ((feed z.client z.k h.app q o.val (z.packetAt b)).execute
        (put h.cells b (load z.t z.ideal b (h.app.data.idx.live (command z.client h.app))
          (word (role b) (z.lane b).1.word)))).run (available z.program z.lane b)
    z.run (b.val+1) = ⟨w.value,prev.exposed ∪ w.exposed⟩ := by
  dsimp only
  rw [advance]
  simpa only using congrArg
    (fun u : Outcome (Q*(M+1)) W (App Q M P W A) ↦
      (⟨u.value,(z.run (slot q o).val).exposed ∪ u.exposed⟩ :
      Outcome (Q*(M+1)) W (App Q M P W A))) (z.unit_at q o)

theorem middle (q : Fin Q) (o : Fin (M+1)) (lt : o.val < M) :
    let b := slot q o
    let v := z.run b.val
    let w := includePacket z.client v.value.app q o.val (z.packetAt b)
    z.run (b.val+1) = ⟨⟨{v.value.app with batch := w},v.value.cells⟩,v.exposed⟩ := by
  have h : role (slot q o) ≠ .session := by
    simp [role,slot_val,Nat.mul_add_mod_of_lt o.isLt,lt.ne]
    split <;> decide
  have skip (v : Store (Q*(M+1)) W) (i : Addr Q M) : put v i none = v := by
    unfold put
    cases v i <;> rfl
  dsimp only
  rw [z.machine_step]
  have no (b : Bool) : load z.t z.ideal (slot q o) b none = none := by cases b <;> rfl
  simp only [feed,ite_eq_right lt.ne,word,ite_eq_right h,no,skip,Script.execute,Probe.run,
    Finset.union_empty]

theorem last (q : Fin Q) :
    let w := settled z.k z.client (z.app q) q (z.patch q) (z.deposited q) (z.keys q)
    z.step (q.val+1) = ⟨w.value,(z.atEnd q).exposed ∪ w.exposed⟩ := by
  have eq : (q.val+1)*(M+1) = (slot q (Fin.last M)).val + 1 := by
    rw [slot_val,Fin.val_last,Nat.succ_mul,Nat.add_assoc]
  rw [step,eq,z.machine_step]
  simp only [Fin.val_last,feed,↓reduceIte,word,show role (slot q (Fin.last M)) =
    .session from session_role q z.hm,finish_run]
  rfl

def base (n : ℕ) := (z.step n).value.app.data.idx

theorem ending (q : Fin Q) : z.base (q.val+1) = z.after q := by
  rw [base,z.last]
  rfl

theorem log_inc (q : Fin Q) :
    Ledger.Progress (z.idx q).state (z.base (q.val+1)).state := by
  rw [ending]
  exact Index.progress ..

theorem track (q : Fin Q) (j : ℕ) (hj : j ≤ M) :
    let x := z.run (q.val*(M+1) + j)
    let y := z.step q.val
    x.value.app.data = y.value.app.data ∧
    x.value.app.localState = y.value.app.localState ∧
    x.value.cells = y.value.cells ∧ x.exposed = y.exposed := by
  induction j with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ j ih =>
    let a : Fin (M+1) := ⟨j,by omega⟩
    have eq : (slot q a).val = q.val*(M+1)+j := slot_val q a
    have mid := z.middle q a (by exact hj)
    dsimp only at mid ⊢
    rw [eq] at mid
    rw [← Nat.add_assoc,mid]
    exact ih (by omega)

theorem same (q : Fin Q) :
    let x := z.atEnd q
    let y := z.step q.val
    x.value.app.data = y.value.app.data ∧
    x.value.app.localState = y.value.app.localState ∧
    x.value.cells = y.value.cells ∧ x.exposed = y.exposed := by
  simp only [atEnd,session,slot_val,Fin.val_last]
  exact z.track q M le_rfl

theorem old (q : Fin Q) : z.idx q = z.base q.val := congrArg Public.idx (z.same q).1

theorem sound (n : ℕ) (le : n ≤ Q) : (z.base n).Sound z.flags n := by
  induction n with
  | zero =>
    rw [base,start]
    exact Index.initial _ _
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    rw [show n+1 = b.val+1 from rfl,ending]
    have h : (z.idx b).Sound z.flags b.val := by rw [old]; exact ih (by omega)
    exact h.next rfl

theorem certified (q : Fin Q) : (z.idx q).Sound z.flags q.val := by
  rw [old]
  exact z.sound q.val q.isLt.le

end Trace

end BeeKEMVariants.Dynamic.Stage
