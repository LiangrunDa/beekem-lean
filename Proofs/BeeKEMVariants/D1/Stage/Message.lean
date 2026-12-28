module

public import Proofs.BeeKEMVariants.D1.Stage.Credit

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Controller Replay Vault

section
variable {P S W : Type}

def linkAt (c : Index Q M) (q : Fin Q) (u : Command M) (o : Fin (M+1)) (r : Bool) :=
  pointer role (slot q o) r (c.target q u o.val r)

def fragment (π : Primitive P S W) (d : Lane (Q*(M+1)) P S W)
    (c : Index Q M) (q : Fin Q) (u : Command M) (o : Fin (M+1)) :=
  emit π (role (slot q o)) (linkAt c q u o) (slot q o) d

def insertFragment (c : Index Q M) (q : Fin Q) (u : Command M)
    (o : Fin (M+1)) (v : Packet P W) (l : Patch P W) :=
  if c.active q u o.val then (o.val,v)::l else l

def assemble (π : Primitive P S W) (d : Lane (Q*(M+1)) P S W)
    (c : Index Q M) (q : Fin Q) (u : Command M) : ℕ → Patch P W
  | 0 => []
  | o+1 =>
    let old := assemble π d c q u o
    if h : o < M+1 then
      insertFragment c q u ⟨o,h⟩ (fragment π d c q u ⟨o,h⟩) old
    else old

def message (π : Primitive P S W) (d : Lane (Q*(M+1)) P S W)
    (c : Index Q M) (q : Fin Q) (u : Command M) :=
  assemble π d c q u (M+1)

end

open Controller Replay Vault

variable {P S W A : Type}
namespace Trace
variable (z : Trace Q M P S W A)

theorem edge_eq (q : Fin Q) (o : Fin (M+1)) (r : Bool) :
    z.graph.edge r (slot q o) z.lane = linkAt (z.idx q) q (z.cmd q) o r := by
  change pointer z.program.role _ r (requestAt z.π z.program z.lane (slot q o) r) = _
  rw [z.roles,z.pointer_at]
  rfl

theorem packet_eq (q : Fin Q) (o : Fin (M+1)) :
    z.packetAt (slot q o) = fragment z.π z.lane (z.idx q) q (z.cmd q) o := by
  unfold packetAt fragment
  simp_rw [z.edge_eq]

theorem empty_batch (n : ℕ) (le : n ≤ Q) :
    (z.step n).value.app.batch = [] := by
  cases n with
  | zero => rw [z.start]; rfl
  | succ n => rw [show n+1 = (⟨n,le⟩ : Fin Q).val+1 from rfl,z.last]; rfl

theorem batch_at (q : Fin Q) (j : ℕ) (hj : j ≤ M) :
    (z.run (q.val*(M+1) + j)).value.app.batch =
      assemble z.π z.lane (z.idx q) q (z.cmd q) j := by
  induction j with
  | zero => exact z.empty_batch q.val q.isLt.le
  | succ j ih =>
    let o : Fin (M+1) := ⟨j,by omega⟩
    have eq : (slot q o).val = q.val*(M+1)+j := slot_val q o
    have mid := z.middle q o hj
    dsimp only at mid
    rw [eq] at mid
    rw [← Nat.add_assoc,mid,assemble,dite_eq_left (show j < M+1 from o.isLt)]
    dsimp only
    rw [includePacket,z.packet_eq,ih (by omega)]
    have tr := z.track q j (by omega)
    dsimp only at tr
    rw [insertFragment,command,tr.1,tr.2.1,← (z.same q).1,← (z.same q).2.1]
    rfl

theorem message_eq (q : Fin Q) :
    z.patch q = message z.π z.lane (z.idx q) q (z.cmd q) := by
  rw [message,assemble,dite_eq_left (Nat.lt_succ_self M)]
  have past : (z.app q).batch = assemble z.π z.lane (z.idx q) q (z.cmd q) M := by
    simp only [app,atEnd,session,slot_val,Fin.val_last]
    exact z.batch_at q M le_rfl
  rw [patch,includePacket,past,session,z.packet_eq]
  rfl

end Trace

end BeeKEMVariants.Dynamic.Stage
