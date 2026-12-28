module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackNotes

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Send
noncomputable section
open Stage D1Wire
open Live.Wide.Select.Meter (Actor)

variable {p : ℕ → ℕ} (S : Setup P bits) (W : Wire P)
    {q : Fin (t z+1)} {req : Request (Fin (m z+1))}
    (g : Labels) (seed : Word)
    (v : Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A)
    (tr : Trace (t z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))

def raw (q : Fin (t z+1)) : Side.Raw P bits m z :=
  response (tr.app q).data (tr.cmd q) (tr.patch q)
    (contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q))
    (selectWord (tr.idx q) q (tr.cmd q) (tr.deposited q)).1

def track (n : ℕ) (prev : Word) := Channel.memo z seed (page tr n prev)

def client (t p : ℕ → ℕ) :=
  Side.client (m := m) S W (machine g m t p).feed z seed v

theorem enter (hc : tr.client = client S W g seed v t p) (zero : tr.anchor.val = 0) :
    (Play.state tr 0).1 = (track seed tr 0 [],[]) := by
  rw [Play.state,tr.start]
  change tr.client.init.1 = _
  rw [hc]
  exact Core.boot tr (emit g m t p) (Sites.tracks tr) zero seed

theorem react (hc : tr.client = client S W g seed v t p) (cmd : tr.cmd q = .inr req) :
    Play.state tr (q.val+1) =
      let note := (machine g m t p).feed.tick
        ((Play.state tr q.val).1.1,requestCode req,D1Port.replyCode S W z (raw tr q))
      (note,(v.resume (Play.state tr q.val).2 (raw tr q,note.2)).value) := by
  have move := (Play.old_move tr q).trans cmd
  rw [hc] at move
  change (v.move (Play.state tr q.val).2).value = .inr req at move
  rw [Play.resume tr (fun _ ↦ false) cmd,Play.current_reply tr _ cmd,hc]
  unfold client Side.client
  dsimp only
  rw [move]
  rfl

theorem drive (hc : tr.client = client S W g seed v t p) (cmd : tr.cmd q = .inr req)
    (prev : Word) (before : (Play.state tr q.val).1.1 = track seed tr q.val prev) :
    (Play.state tr (q.val+1)).1 = (track seed tr (q.val+1) (Core.result tr q),
      tell g (m z+1) (t z+1) z (p z) seed (page tr q.val prev) (postPage tr q)
        (D1Port.replyCode S W z (raw tr q))) := by
  rw [react S W g seed v tr hc cmd]
  dsimp only
  rw [before]
  unfold track machine page postPage
  rw [Core.tick tr (emit g m t p) (Sites.tracks tr) q cmd]
  simp only [emit,Channel.memo,Core.page,Inspect.qTag,left_pair,right_pair,TreeStack.size_unary]
  rfl

theorem prefix_state (hc : tr.client = client S W g seed v t p) (zero : tr.anchor.val = 0)
    (n : ℕ) (le : n ≤ t z+1)
    (earlier : ∀ i : Fin (t z+1), i.val < n → ∃ r, tr.cmd i = .inr r) :
    ∃ d, (Play.state tr n).1.1 = track seed tr n d := by
  induction n with
  | zero => exact ⟨[],congrArg Prod.fst (enter S W g seed v tr hc zero)⟩
  | succ n ih =>
    let j : Fin (t z+1) := ⟨n,le⟩
    obtain ⟨r,cmd⟩ := earlier j (Nat.lt_succ_self _)
    obtain ⟨d,prev⟩ := ih (by omega) (fun i h ↦ earlier i (by omega))
    exact ⟨Core.result tr j,congrArg Prod.fst (drive S W g seed v tr hc cmd d prev)⟩

theorem notice (hc : tr.client = client S W g seed v t p) (zero : tr.anchor.val = 0)
    (cmd : tr.cmd q = .inr req) :
    ∃ prev, (Play.state tr (q.val+1)).1.2 =
      tell g (m z+1) (t z+1) z (p z) seed (page tr q.val prev) (postPage tr q)
        (D1Port.replyCode S W z (raw tr q)) := by
  obtain ⟨d,prev⟩ := prefix_state S W g seed v tr hc zero q.val q.isLt.le
    (fun i h ↦ all_before tr cmd i h.le)
  exact ⟨d,congrArg Prod.snd (drive S W g seed v tr hc cmd d prev)⟩

theorem resume (hc : tr.client = client S W g seed v t p) (cmd : tr.cmd q = .inr req) :
    (Play.state tr (q.val+1)).2 =
      (v.resume (Play.state tr q.val).2 (raw tr q,(Play.state tr (q.val+1)).1.2)).value := by
  rw [react S W g seed v tr hc cmd]

end
end Send

end BeeKEMVariants.Dynamic.Feedback
