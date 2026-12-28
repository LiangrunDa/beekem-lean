module

public import Proofs.BeeKEMVariants.D1.Stage.Run

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Controller Replay Vault

variable {P S W A : Type}
namespace Trace
variable (z : Trace Q M P S W A)

theorem later {n m : ℕ} (le : n ≤ m) (last : m ≤ Q) :
    Ledger.Progress (z.base n).state (z.base m).state := by
  induction le with
  | refl => exact .refl _
  | @step w _ ih =>
    have h := z.log_inc ⟨w,last⟩
    rw [z.old] at h
    exact (ih (by omega)).trans h

theorem probed (n : ℕ) (le : n ≤ Q) :
    ∀ e ∈ (z.step n).exposed, Witness z.k z.flags (z.base n).state e := by
  induction n with
  | zero =>
    rw [z.start]
    exact fun _ mem ↦ False.elim (Finset.notMem_empty _ mem)
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    intro e mem
    rw [show n+1 = q.val+1 from rfl,z.last] at mem
    rcases Finset.mem_union.mp mem with old | this
    · rw [(z.same q).2.2.2] at old
      exact (ih (by omega) e old).later (z.later (Nat.le_succ n) le)
    rw [settled_expose] at this
    rw [show n+1 = q.val+1 from rfl,z.ending]
    exact expose_origin (z.certified q) this

theorem claimed (n : ℕ) (le : n ≤ Q) (b : Fin Q)
    (hit : used (z.step n).value.cells (session M b) true) :
    Claimed z.flags (z.base n).state b := by
  induction n with
  | zero =>
    rw [z.start] at hit
    contradiction
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    rw [show n+1 = q.val+1 from rfl,z.last] at hit
    dsimp only at hit
    rw [settled_cells] at hit
    rcases select_origin (z.certified q) hit with old | this
    · unfold deposited at old
      have used' := after_put old
      rw [(z.same q).2.2.1] at used'
      exact (ih (by omega) used').later (z.later (Nat.le_succ n) le)
    rw [show n+1 = q.val+1 from rfl,z.ending]
    exact this

theorem pointer_at (q : Fin Q) (o : Fin (M+1)) (s : Bool) :
    requestAt z.π z.program z.lane (slot q o) s =
      (z.idx q).target q (z.cmd q) o.val s := by
  have tr := z.track q o.val (Nat.le_of_lt_succ o.isLt)
  have alt :
      requestAt z.π z.program z.lane (slot q o) s =
        request z.client (z.run (slot q o).val).value.app q o.val s := by
    dsimp only [requestAt,program,driver,machine,actor]
    rw [unpack_slot]
    rfl
  dsimp only at tr
  rw [alt,slot_val,request,idx,cmd,app,command,command,tr.1,tr.2.1,(z.same q).1,(z.same q).2.1]

def Posted (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  (z.idx q).event (z.cmd q) = some a

theorem birth (p : z.Posted q a) :
    lookup z.flags (z.idx q).state.hist.rank = some q :=
  (z.certified q).born (u := z.cmd q) rfl p

theorem fit (p : z.Posted q a) :
    (z.frame q).ok (Roster.after (z.idx q).state.hist a) :=
  Index.work_ok (z.certified q).cat p q

theorem positive (p : z.Posted q a) : 0 < (z.frame q).n :=
  Index.work_pos (z.certified q).cat p q

def Stored (r q : Fin Q) :=
  Saved z.graph z.lane z.flags r (member M q) (z.idx q).state.hist (z.idx q).book

theorem plan (r : Fin Q) (h : z.Stored r q) (p : z.Posted q a) :
    Prepared z.graph z.lane z.flags r q (z.frame q) :=
  (z.certified q).plan_for (u := z.cmd q) rfl h p

theorem archive (r : Fin Q) (h : z.Stored r q) (p : z.Posted q a) :
    Archive z.graph z.lane (session M q) (z.frame q).n ((z.frame q).addresses z.flags r) := by
  have prep := z.plan r h p
  apply Plan.commit prep z.roles
  intro i hi changed s
  rw [Birth.parent,pointer_at]
  exact (z.certified q).address_parent (u := z.cmd q) rfl prep p hi changed s

theorem store_step {r q : Fin Q} (h : z.Stored r q) :
    Saved z.graph z.lane z.flags r (session M q) (z.base (q.val+1)).state.hist
      (z.base (q.val+1)).book := by
  have before : member M q ≤ session M q := by
    simp [member,session,Fin.le_def,slot_val]
  have next := Saved.later h before
  rw [ending,after]
  cases p : (z.idx q).event (z.cmd q) with
  | some a =>
    obtain ⟨eq,db⟩ := Index.send q p
    rw [eq,db]
    exact next.send (v := z.frame q) (z.archive r h p) _
  | none =>
    obtain ⟨eq,db,_⟩ := Index.pass q p
    rw [db]
    intro i hi
    exact next _ (by rwa [eq] at hi)

theorem stored (r q : Fin Q) : z.Stored r q := by
  rcases q with ⟨n,bound⟩
  induction n with
  | zero =>
    unfold Stored
    rw [z.old,base]
    simp only [z.start]
    intro i hi
    exact (Finset.notMem_empty _ hi).elim
  | succ n ih =>
    let b : Fin Q := ⟨n,by omega⟩
    have hold := z.store_step (ih b.isLt)
    unfold Stored
    rw [z.old]
    exact hold.later (Birth.next M (show b < ⟨n+1,bound⟩ from Nat.lt_succ_self n)).le

theorem links (p : z.Posted q a) (live : (z.idx q).live (z.cmd q)) (r : Fin Q) :
    z.graph.edge false (session M q) z.lane = ptr (((z.frame q).addresses z.flags r) 1) ∧
    z.graph.edge true (session M q) z.lane = .skip := by
  have h := z.stored r q
  have prep := z.plan r h p
  have hr : requestAt z.π z.program z.lane (session M q) false =
      some (ref (((z.frame q).addresses z.flags r) 1)) := by
    rw [session,pointer_at,Fin.val_last]
    exact (z.certified q).address_root (u := z.cmd q) rfl prep p live
  have age := (z.archive r h p).timed (i := 1) (by decide)
    (by have := z.positive p; omega)
  constructor
  · change pointer z.program.role _ false (requestAt z.π z.program z.lane (session M q) false) = _
    rw [z.roles,hr]
    exact pointer_eq (.inr ⟨session_role q z.hm,rfl⟩) age.1 age.2
  change pointer z.program.role (session M q) true _ = _
  rw [z.roles]
  simp [pointer,session_role q z.hm]

theorem room (p : z.Posted q a) : (z.frame q).n ≤ M :=
  Version.size (g := (z.idx q).state.hist.publish a) (s := post (z.idx q).state.hist a)
    (z.fit p)

theorem session_ready (q : Fin Q) (live : (z.idx q).live (z.cmd q)) :
    Replay.Session z.graph M z.lane (session M q) := by
  obtain ⟨a,p,_⟩ := Index.live_iff.mp live
  obtain ⟨left,right⟩ := z.links p live q
  exact ⟨_,_,z.positive p,z.room p,(z.archive q (z.stored q q) p).points,left,right⟩

theorem past (p : z.Posted q a) :
    ((z.idx q).state.hist.publish a).Extends (z.base Q).state.hist := by
  have h := (z.later (n := q.val+1) q.isLt le_rfl).hist
  rw [ending,after,(Index.send q p).1] at h
  exact h

theorem safe (q : Fin Q) :
    Vault.Safe z.π z.machine (session M q) z.t z.ideal z.lane := by
  intro score used'
  have live : (z.idx q).live (z.cmd q) :=
    (issue_of_used z.π z.machine z.t z.ideal z.lane used').2
  obtain ⟨a,p,_⟩ := Index.live_iff.mp live
  have h := z.archive q (z.stored q q) p
  obtain ⟨left,right⟩ := z.links p live q
  have ok : Ledger.check (z.base Q).state z.k := (Bool.and_eq_true_iff.mp
    (show accept z.client z.k (z.step Q).value.app = true from score)).2
  obtain ⟨j,u,i,hit,log⟩ := z.claimed Q le_rfl q used'
  have eq : j = (z.idx q).state.hist.rank := lookup_unique hit (z.birth p)
  rw [eq] at log
  have mem : (z.idx q).state.hist.rank ∈ ((z.idx q).state.hist.publish a).seen :=
    Finset.mem_insert_self ..
  exact h.disjoint (z.fit p) (z.positive p) mem (z.birth p) left right
    (z.past p) (z.sound Q le_rfl).valid.logged ((Ledger.check_iff ..).mp ok) log
    (Controller.ordered z.π z.program) (z.probed Q le_rfl)

theorem selected (q : Fin Q) (b : Addr Q M)
    (hit : Controller.choose z.π z.program (Vault.target z.machine (session M q)) z.lane = some b) :
    Replay.Session z.graph M z.lane b := by
  unfold Controller.choose at hit
  split at hit
  · rename_i use
    rw [← Option.some.inj hit]
    exact z.session_ready q use.1
  contradiction

end Trace

end BeeKEMVariants.Dynamic.Stage
