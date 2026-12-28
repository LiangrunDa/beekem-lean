module

public import Proofs.BeeKEMVariants.D1.Machine.TransitForward

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

open Stage Feedback
open Live.Wide.Select.Meter (Actor)

variable {z : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    (S : Setup P bits) (W : Wire P) (visible : Bool) (g : Labels) (a : Program)
    (x : Bits (s z)) (y : Bits (t z))
    (v : Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A)
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))

def client (q p : ℕ → ℕ) :=
  Side.client (m := m) S W (network visible s m q p g a) z (List.ofFn x ++ List.ofFn y) v

def sent (i : Fin (q z+1)) := left (Play.state tr (i.val+1)).1.2

def log (i : Fin (q z+1)) (req : Request (Fin (m z+1))) (frame cache : Word) :=
  entry (schedule visible (requestCode req))
    (packet visible frame (D1Port.replyCode S W z (Send.raw tr i))) cache

def history : ℕ → Word
  | 0 => []
  | n+1 =>
    if h : n < q z+1 then
      let i : Fin (q z+1) := ⟨n,h⟩
      match tr.cmd i with
      | .inr req => log S W visible tr i req (sent tr i) (history n)
      | .inl _ => history n
    else history n

theorem history_next (cmd : tr.cmd i = .inr req) :
    history S W visible tr (i.val+1) =
      log S W visible tr i req (sent tr i) (history S W visible tr i.val) := by
  rw [history,dite_eq_left i.isLt]
  simp only [cmd]

theorem enter (hc : tr.client = client S W visible g a x y v q p) (zero : tr.anchor.val = 0) :
    (Play.state tr 0).1 =
      combine (Send.track (List.ofFn x) tr 0 [],[]) (emit a (state z (List.ofFn y) [])) := by
  rw [Play.state,tr.start]
  change tr.client.init.1 = _
  rw [hc]
  unfold client Side.client network
  dsimp only
  rw [start]
  unfold Send.machine Send.track Send.page
  rw [Core.boot tr (Send.emit g m q p) (Sites.tracks tr) zero (List.ofFn x)]
  rfl

theorem react (hc : tr.client = client S W visible g a x y v q p) (cmd : tr.cmd i = .inr req) :
    Play.state tr (i.val+1) =
      let note := (network visible s m q p g a).tick
        ((Play.state tr i.val).1.1,requestCode req,D1Port.replyCode S W z (Send.raw tr i))
      (note,(v.resume (Play.state tr i.val).2 (Send.raw tr i,note.2)).value) := by
  have move := (Play.old_move tr i).trans cmd
  rw [hc] at move
  change (v.move (Play.state tr i.val).2).value = .inr req at move
  rw [Play.resume tr (fun _ ↦ false) cmd,Play.current_reply tr _ cmd,hc]
  unfold client Side.client
  dsimp only
  rw [move]
  rfl

def notice (p : ℕ → ℕ) (i : Fin (q z+1)) (prev : Word) :=
  Send.tell g (m z+1) (q z+1) z (p z) (List.ofFn x) (Send.page tr i.val prev)
    (Send.postPage tr i) (D1Port.replyCode S W z (Send.raw tr i))

theorem drive (hc : tr.client = client S W visible g a x y v q p) (cmd : tr.cmd i = .inr req)
    (prev : Word)
    (before : (Play.state tr i.val).1.1 = pair (Send.track (List.ofFn x) tr i.val prev)
        (state z (List.ofFn y) (history S W visible tr i.val))) :
    let frame := notice S W g x tr p i prev
    let fresh := log S W visible tr i req frame (history S W visible tr i.val)
    (Play.state tr (i.val+1)).1 =
      combine (Send.track (List.ofFn x) tr (i.val+1) (Core.result tr i),frame)
        (emit a (state z (List.ofFn y) fresh)) := by
  rw [react S W visible g a x y v tr hc cmd]
  dsimp only
  rw [before,network,tick]
  unfold Send.track Send.machine Send.page
  rw [Core.tick tr (Send.emit g m q p) (Sites.tracks tr) i cmd]
  simp only [Send.emit,Channel.memo,Core.page,Inspect.qTag,left_pair,right_pair,
    size_unary,archive,save_request]
  rfl

theorem step (hc : tr.client = client S W visible g a x y v q p) (cmd : tr.cmd i = .inr req)
    (prev : Word)
    (before : (Play.state tr i.val).1.1 = pair (Send.track (List.ofFn x) tr i.val prev)
        (state z (List.ofFn y) (history S W visible tr i.val))) :
    sent tr i = notice S W g x tr p i prev ∧
    (Play.state tr (i.val+1)).1 =
      combine (Send.track (List.ofFn x) tr (i.val+1) (Core.result tr i),sent tr i)
        (emit a (state z (List.ofFn y) (history S W visible tr (i.val+1)))) := by
  have next := drive S W visible g a x y v tr hc cmd prev before
  dsimp only at next
  have eq : sent tr i = notice S W g x tr p i prev := by
    rw [sent,next,combine]
    exact left_pair ..
  refine ⟨eq,?_⟩
  rw [history_next S W visible tr cmd,eq]
  exact next

theorem prefix_state (hc : tr.client = client S W visible g a x y v q p)
    (zero : tr.anchor.val = 0) (n : ℕ) (le : n ≤ q z+1)
    (earlier : ∀ j : Fin (q z+1), j.val < n → ∃ req, tr.cmd j = .inr req) :
    ∃ prev, (Play.state tr n).1.1 = pair (Send.track (List.ofFn x) tr n prev)
      (state z (List.ofFn y) (history S W visible tr n)) := by
  induction n with
  | zero =>
    exact ⟨[],congrArg Prod.fst (enter S W visible g a x y v tr hc zero)⟩
  | succ n ih =>
    let j : Fin (q z+1) := ⟨n,le⟩
    obtain ⟨_,cmd⟩ := earlier j (Nat.lt_succ_self _)
    obtain ⟨prev,before⟩ := ih (by omega) (fun i h ↦ earlier i (by omega))
    have next := (step S W visible g a x y v tr hc cmd prev before).2
    exact ⟨Core.result tr j,congrArg Prod.fst next⟩

end BeeKEMVariants.Dynamic.D1Transit
