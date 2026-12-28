module

public import Proofs.BeeKEMVariants.D1.Stage.Run
public import Proofs.BeeKEMVariants.D1.Embedding.Hybrid
public import Proofs.BeeKEMVariants.D1.Machine.PortUniform

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Port
open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret (Bits)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open Stage (Trace Entry Held Patch Reply Snapshot Client App)
open Birth (Addr slot session)
open Finset

variable {K S W A B : Type} {Q M i j : ℕ}
    {c : Client M K S W A} {d : Client M K S W B}

private def Linked (c : Client M K S W A) (d : Client M K S W B) (i : ℕ) (a : A) (b : B) :=
  (asActor c).compile i a = (asActor d).compile i b

private theorem Linked.move {a : A} {b : B} (h : Linked c d (i+1) a b) :
    c.move a = d.move b := by
  simp only [Linked, Actor.compile,asActor] at h
  cases u : c.move a <;> cases v : d.move b <;> simp [u,v] at h ⊢ <;> simp [h]

private def react (c : Client M K S W A) (a : A) (y : Reply M K S W) :=
  match c.move a with
  | .inl _ => a
  | .inr _ => c.react a y

private theorem Linked.after {a : A} {b : B} (h : Linked c d (i+1) a b)
    (y : Reply M K S W) :
    Linked c d i (react c a y) (react d b y) := by
  have eq := h.move
  simp only [Linked,Actor.compile,asActor] at h
  rw [react,react,eq]
  rw [eq] at h
  cases u : d.move b with
  | inl val =>
    cases i <;> simp only [Linked,Actor.compile,asActor,eq,u]
  | inr r =>
    rw [u] at h
    exact congrFun (Strategy.ask.inj h).2 y

private theorem Linked.guess {a : A} {b : B} (h : Linked c d 0 a b) :
    (c.move a).elim id (fun _ ↦ false) = (d.move b).elim id (fun _ ↦ false) := by
  simp only [Linked,Actor.compile,asActor,Strategy.stop.injEq] at h
  cases u : c.move a <;> cases v : d.move b <;> simp [u,v,Actor.final] at h ⊢ <;> exact h

abbrev Cursor (Q M : ℕ) (K W A : Type) :=
  Vault.State (Q*(M+1)) W (App Q M K W A)

private structure Related (c : Client M K S W A) (d : Client M K S W B) (n : ℕ)
    (x : Cursor Q M K W A) (y : Cursor Q M K W B) : Prop where
  data : x.app.data = y.app.data
  batch : x.app.batch = y.app.batch
  cells : x.cells = y.cells
  live : Linked c d n x.app.localState y.app.localState

variable {x : Cursor Q M K W A} {y : Cursor Q M K W B}

private theorem Related.cmd (h : Related c d (i+1) x y) :
    Stage.command c x.app = Stage.command d y.app := h.live.move

private theorem Related.patch (h : Related c d (i+1) x y)
    (q : Fin Q) (o : ℕ) (v : Controller.Packet K W) :
    Stage.includePacket c x.app q o v = Stage.includePacket d y.app q o v := by
  rw [Stage.includePacket,Stage.includePacket,h.data,h.batch,h.cmd]

private theorem Related.settle (h : Related c d (i+1) x y)
    (k : ℕ) (q : Fin Q) (batch : Patch K W) (st : Vault.Store (Q*(M+1)) W)
    (sk : Addr Q M → Option S) :
    Related c d i (Stage.settled k c x.app q batch st sk).value
      (Stage.settled k d y.app q batch st sk).value := by
  let s := y.app.data.idx
  let u := Stage.command d y.app
  let reply := Stage.response y.app.data u batch (Stage.contents k s q u sk)
    (Stage.selectWord s q u st).1
  have step := h.live.after reply
  constructor
  · dsimp only [Stage.settled,Stage.conclude]
    rw [h.data,h.cmd]
  · rfl
  · dsimp only [Stage.settled]
    rw [h.data,h.cmd]
  · dsimp only [Stage.settled,Stage.conclude]
    dsimp only [react,reply,s,u,Stage.command] at step
    rw [h.data,h.cmd]
    rw [h.live.move] at step
    exact step

private def other (t : Trace Q M K S W A) (d : Client M K S W B) : Trace Q M K S W B :=
  ⟨d,t.anchor,t.k,t.π,t.t,t.ideal,t.lane⟩

variable {t : Trace Q M K S W A}

private def Synced (t : Trace Q M K S W A) (d : Client M K S W B) (i j : ℕ) :=
  Related t.client d i (t.run j).value ((other t d).run j).value

private theorem Synced.packet {b : Addr Q M} (h : Synced t d (i+1) b.val) :
    t.packetAt b = (other t d).packetAt b := by
  unfold Synced at h
  have same : Stage.request t.client (t.run b.val).value.app (Stage.unpack b).1
        (Stage.unpack b).2.val =
      Stage.request d ((other t d).run b.val).value.app (Stage.unpack b).1
        (Stage.unpack b).2.val := by
    rw [Stage.request,Stage.request,h.data,h.cmd]
  exact congrArg (fun f : Bool → Option (Addr Q M) ↦ Controller.emit t.π (Birth.role b)
    (fun r ↦ Controller.pointer Birth.role b r (f r)) b t.lane) same

private theorem Synced.middle {q : Fin Q} {o : Fin (M+1)}
    (h : Synced t d (i+1) (slot q o).val) (lt : o.val < M) :
    Synced t d (i+1) ((slot q o).val+1) := by
  have pkt := h.packet
  unfold Synced at *
  rw [t.middle q o lt,(other t d).middle q o lt,pkt]
  exact ⟨h.data,h.patch q o.val _,h.cells,h.live⟩

private theorem Synced.endRow {q : Fin Q}
    (h : Synced t d (i+1) (session M q).val) :
    Synced t d i ((q.val+1)*(M+1)) := by
  have pkt := h.packet
  unfold Synced at *
  have patch : t.patch q = (other t d).patch q := by
    rw [Stage.Trace.patch,Stage.Trace.patch,pkt]
    exact h.patch q M _
  have dep : t.deposited q = (other t d).deposited q := by
    have old : (t.atEnd q).value.cells = ((other t d).atEnd q).value.cells := h.cells
    have hist : t.idx q = (other t d).idx q := congrArg Stage.Public.idx h.data
    have req : t.cmd q = (other t d).cmd q := h.cmd
    rw [Stage.Trace.deposited,Stage.Trace.deposited,old,hist,req]
    rfl
  change Related t.client d i (t.step (q.val+1)).value ((other t d).step (q.val+1)).value
  rw [t.last,(other t d).last,patch,dep]
  exact h.settle t.k q _ _ (t.keys q)

private theorem Synced.within {q : Fin Q} (h : Synced t d (i+1) (q.val*(M+1)))
    (n : ℕ) (hn : n ≤ M) : Synced t d (i+1) (q.val*(M+1)+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    let o : Fin (M+1) := ⟨n,by omega⟩
    have pre : Synced t d (i+1) (slot q o).val := by
      rw [Birth.slot_val]
      exact ih (by omega)
    have after := pre.middle (show o.val < M from hn)
    rw [Birth.slot_val] at after
    exact after

private theorem synced_rows (h : (asActor t.client).player Q = (asActor d).player Q)
    (n : ℕ) (hn : n ≤ Q) : Synced t d (Q-n) (n*(M+1)) := by
  induction n with
  | zero =>
    rw [Nat.zero_mul,Nat.sub_zero]
    exact ⟨rfl,rfl,rfl,congrFun h .ready⟩
  | succ n ih =>
    let q : Fin Q := ⟨n,hn⟩
    have pre : Synced t d (Q-(n+1)+1) (q.val*(M+1)) := by
      rw [show Q-(n+1)+1 = Q-n by omega]
      exact ih (by omega)
    have last : Synced t d (Q-(n+1)+1) (session M q).val := by
      rw [Birth.session,Birth.slot_val,Fin.val_last]
      exact pre.within M le_rfl
    exact last.endRow

theorem verdict_eq (h : (asActor c).player Q = (asActor d).player Q)
    (k : ℕ) (anchor : Fin M) (offset : ℕ) (ideal : Addr Q M → W)
    (π : Controller.Primitive K S W) (lane : Controller.Lane (Q*(M+1)) K S W) :
    Vault.verdict (Stage.actor c k Q anchor) offset ideal π lane =
      Vault.verdict (Stage.actor d k Q anchor) offset ideal π lane := by
  let t : Trace Q M K S W A := ⟨c,anchor,k,π,offset,ideal,lane⟩
  have eq := synced_rows (t := t) (d := d) h Q le_rfl
  rw [Nat.sub_self] at eq
  unfold Synced at eq
  have accepted : Stage.accept t.client k (t.step Q).value.app =
      Stage.accept d k ((other t d).step Q).value.app := by
    unfold Stage.accept Stage.command
    refine congrArg₂ Bool.and eq.live.guess ?_
    exact congrArg (fun p : Stage.Public Q M K W ↦ Variants.C1.Ledger.check p.idx.state k)
      eq.data
  change (if Stage.accept t.client k (t.step Q).value.app then 1 else (0 : ℝ)) =
    (if Stage.accept d k ((other t d).step Q).value.app then 1 else 0)
  rw [accepted]

section Delta

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {z : ℕ}
    {Ω : Type} [Fintype Ω]

theorem delta_eq (setup : Setup P bits) (z : ℕ)
    (C : Ω → Client M (P z).PK (P z).SK (Bits (bits z)) A)
    (D : Ω → Client M (P z).PK (P z).SK (Bits (bits z)) B)
    (h : ∀ v, (asActor (C v)).player Q = (asActor (D v)).player Q)
    (k : ℕ) (anchor : Fin M) :
    Embedding.delta setup z (fun v ↦ Stage.actor (C v) k Q anchor) =
      Embedding.delta setup z (fun v ↦ Stage.actor (D v) k Q anchor) := by
  unfold Embedding.delta
  refine expect_congr rfl fun v _ ↦ ?_
  apply congrArg₂ (· - ·) <;> unfold Embedding.rowMean <;>
    exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ verdict_eq (h v) k anchor _ _ _ _

theorem represents_delta {A : ℕ → Type} {C : Family P bits m r A}
    {setup : Setup P bits} {wire : Wire P} (ok : Uniform setup wire m q r C) :
    ∃ a : Machine.Program, ∀ z k (anchor : Fin (m z+1)),
      Embedding.delta setup z
        (fun v ↦ Stage.actor (family setup wire m r a z v) k (q z+1) anchor) =
      Embedding.delta setup z (fun v ↦ Stage.actor (C z v) k (q z+1) anchor) := by
  obtain ⟨a,h⟩ := represents ok
  exact ⟨a,fun z k anchor ↦ delta_eq setup z _ _ (h z) k anchor⟩

end Delta

end BeeKEMVariants.Dynamic.D1Port
