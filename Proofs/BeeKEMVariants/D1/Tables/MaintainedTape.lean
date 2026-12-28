module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedWire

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

structure Link (b : Fin Q) where
  dir : Directory (Fin M) Unit
  auth : Published (pool tr b.val) dir.get
  localOK : Title dir (pool tr b.val)

def pulled (b : Fin Q) (w : Link tr b) (x : Fin M) (i : Nat) :=
  let ok := (archive_ok tr b.val b.isLt.le w.auth w.localOK).1
  let st := (tr.base b.val).state
  ok.run (seen st x) (.inl (address st i))

def restored (b : Fin Q) (w : Link tr b) (init : Metadata M) (loc : Resolve M)
    (x : Fin M) (i : Nat) :=
  payload (localize (metadata tr init b.val) (loc x)) (pulled tr b w x i)

def singleInput (b : Fin Q) (init : Metadata M) (loc : Resolve M) (x : Fin M) (i : Nat) :=
  localize (metadata tr init b.val) (loc x) (address (tr.base b.val).state i)

def select (b : Fin Q) (w : Link tr b) (init : Metadata M) (loc : Resolve M)
    (x : Fin M) (i : Nat) (ready : Bool) :=
  if ready then [singleInput tr b init loc x i] else restored tr b w init loc x i

def traffic (init : Metadata M) (loc : Resolve M) (lines : ∀ b, Link tr b)
    (b : Fin Q) : Input M :=
  match (tr.idx b).plan (tr.cmd b) with
  | .publish e => .publish e (loc e.author (e.author,(tr.idx b).state.count e.author + 1))
  | .receive x i => .deliver x (select tr b (lines b) init loc x i
    (decide ((tr.idx b).state.hist.dag.past i ⊆ (tr.idx b).state.hist.inbox x)))
  | _ => .quiet

theorem reached (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    i ∈ (tr.base q.val).state.hist.seen ∧
    tr.cmd q = .inr (.deliver (address (tr.base q.val).state i).1
      (address (tr.base q.val).state i).2 x) := by
  cases action : tr.cmd q with
  | inl bit => rw [action,Stage.Index.plan] at hit; contradiction
  | inr r =>
    rw [action,Stage.Index.plan,tr.old] at hit
    obtain ⟨⟨u,c,req,idx⟩,_,known,_⟩ := Ledger.receive_origin hit
    have same := ((address_iff (tr.sound _ q.isLt.le).valid).mp idx).2
    rw [same,req]
    exact ⟨known,rfl⟩

theorem restored_ok (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (w : Link tr q) (init : Metadata M) (loc : Resolve M) :
    Supply (tr.idx q).state.hist x i (handles tr loc x) (restored tr q w init loc x i) := by
  have known := (reached tr hit).1
  obtain ⟨ok,has⟩ := archive_ok tr q.val q.isLt.le w.auth w.localOK
  obtain ⟨top,out⟩ := ok.input (installed tr x q.val q.isLt.le ok)
    known (has i known) (handles tr loc x) (localize (metadata tr init q.val) (loc x))
    (attached tr q.val q.isLt.le init loc x known)
  rw [tr.old]
  exact ⟨_,top,out⟩

theorem direct_ok (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (init : Metadata M) (loc : Resolve M) (full : Home.Ordinary tr q x i) :
    Supply (tr.idx q).state.hist x i (handles tr loc x) [singleInput tr q init loc x i] := by
  have known := (reached tr hit).1
  obtain ⟨_,_,_,_,_,_,fresh⟩ := Home.receive_source tr hit
  have data := attached tr q.val q.isLt.le init loc x known i
  rw [← tr.old] at data
  have eq : singleInput tr q init loc x i =
      CatchUp.moveItem (handles tr loc x) (HotRoster.incoming (tr.idx q).state.hist i) := by
    rw [singleInput,← tr.old]
    exact data (Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,fresh⟩)
  rw [eq]
  have witness := Supply.exists (tr.idx q).state.hist x i (handles tr loc x)
  rw [witness.single fresh full] at witness
  exact witness

theorem selection (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (w : Link tr q) (init : Metadata M) (loc : Resolve M) {ready : Bool}
    (proof : ready = true → Home.Ordinary tr q x i) :
    Supply (tr.idx q).state.hist x i (handles tr loc x) (select tr q w init loc x i ready) := by
  cases isReady : ready with
  | false => exact restored_ok tr hit _ init loc
  | true => exact direct_ok tr hit init loc (proof isReady)

theorem sender_slot (hit : (tr.idx q).plan (tr.cmd q) = .publish e)
    (loc : Resolve M) :
    loc e.author (e.author,(tr.idx q).state.count e.author + 1) =
      handles tr loc e.author (tr.idx q).state.hist.rank := by
  obtain ⟨r,cmd,sent⟩ := Home.actual_publish tr hit
  have ext := Home.progress tr (show q.val + 1 ≤ Q from q.isLt) le_rfl
  rw [Home.after_request tr cmd] at ext
  rw [handles,ite_eq_right (Nat.ne_of_gt (tr.idx q).state.hist.positive_rank),
    published_address sent ext]

theorem traffic_fits (init : Metadata M) (loc : Resolve M)
    (lines : ∀ b, Link tr b) (n : Nat) :
    Fits tr (handles tr loc) (traffic tr init loc lines) n := by
  intro b _
  rw [traffic]
  cases hit : (tr.idx b).plan (tr.cmd b) with
  | publish e =>
    dsimp only
    rw [sender_slot tr hit loc]
    rfl
  | receive x i => exact ⟨_,rfl,selection tr hit _ init loc (fun h ↦ by unfold Home.Ordinary; exact of_decide_eq_true h)⟩
  | _ => rfl

theorem running (init : Metadata M) (loc : Resolve M)
    (lines : ∀ b, Link tr b) (n : Nat) (le : n ≤ Q) :
    Exact tr (localAt tr (handles tr loc) (traffic tr init loc lines) n) (handles tr loc) n :=
  exactAt tr n le (traffic_fits tr init loc lines n)

end BeeKEMVariants.Dynamic.Maintained
