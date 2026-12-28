module

public import Proofs.BeeKEMVariants.D1.Paths.ResetLimits
public import Proofs.BeeKEMVariants.D1.History.RecoverPatch

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Reset.OnTrace
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {P S W A : Type} {M Q n j : ℕ} {q : Fin Q}
  {a : Variants.C1.Event (Fin M)} (z : Trace Q M P S W A)

def previous (n j : ℕ) :=
  ((Recover.messages z n j).lookup 0).bind Controller.Packet.recipient

def cached (q : Fin Q) (j : ℕ) :=
  if j = (z.idx q).state.hist.rank then
    if (z.idx q).live (z.cmd q) then (z.packetAt (member M q)).recipient else none
  else previous z q.val j

theorem offset_zero (q : Fin Q) :
    (z.patch q).lookup 0 =
      if (z.idx q).live (z.cmd q) then some (z.packetAt (member M q)) else none := by
  simpa [Stage.Index.active,member] using Recover.patch_lookup z q 0

theorem cached_eq (pub : z.Posted q a) (j : ℕ) :
    cached z q j = previous z (q.val+1) j := by
  unfold Trace.Posted at pub
  rw [previous,Recover.messages_step,pub]
  simp only [Option.isSome_some,ite_true]
  by_cases hit : j = (z.idx q).state.hist.rank
  · rw [cached,ite_eq_left hit,hit,Function.update_self,offset_zero]
    split <;> rfl
  rw [cached,ite_eq_right hit,Function.update_of_ne hit]
  rfl

theorem personal (q : Fin Q) : (z.packetAt (member M q)).recipient =
    some (z.lane (member M q)).1.pair.1 := by
  rw [Trace.packetAt,member_role]
  rfl

theorem prior_key (fallback : Fin Q) (le : n ≤ Q)
    (mem : j ∈ (z.base n).state.hist.seen)
    (row : ((z.base n).state.hist.event j).row.isSome) :
    ∃ b : Fin Q, b.val < n ∧ lookup z.flags j = some b ∧
      previous z n j = some (z.lane (member M b)).1.pair.1 := by
  obtain ⟨b,lt,pub,rank,_,eq,_⟩ := Recover.from_history z fallback n le j mem
  have live := Stage.Index.live_iff.mpr ⟨_,pub,row⟩
  have born := z.birth pub
  rw [rank] at born
  refine ⟨b,lt,born,?_⟩
  rw [previous,eq,offset_zero,ite_eq_left live,Option.bind_some,personal]

theorem roster_key (pub : z.Posted q a)
    (mem : j ∈ after (z.idx q).state.hist a) :
    ∃ b : Fin Q, b ≤ q ∧ lookup z.flags j = some b ∧
      cached z q j = some (z.lane (member M b)).1.pair.1 := by
  let g := (z.idx q).state.hist
  have hist : (z.base (q.val+1)).state.hist = g.publish a := by
    rw [z.ending,Trace.after,(Stage.Index.send q pub).1]
  obtain ⟨u,addr⟩ := mem_roster.mp mem
  obtain ⟨inside,row,_⟩ := address_row addr
  have seen : j ∈ (z.base (q.val+1)).state.hist.seen := by
    rw [hist]
    have new : g.rank ∈ (g.publish a).seen := Finset.mem_insert_self ..
    exact (g.publish a).dag.event_subset (g.publish a).closed new inside
  have there : ((z.base (q.val+1)).state.hist.event j).row.isSome := by
    rw [hist]
    exact Option.isSome_of_eq_some row
  obtain ⟨b,lt,hit,eq⟩ := prior_key z q q.isLt seen there
  exact ⟨b,Fin.le_def.mpr (Nat.le_of_lt_succ lt),hit,(cached_eq z pub j).trans eq⟩

def history (x : Fin M) : ℕ → Bank Q M
  | 0 => emptyBank Q M
  | n+1 =>
    let earlier := history x n
    if lt : n < Q then
      let b := (⟨n,lt⟩ : Fin Q)
      D1Reset.next b (z.idx b).state.hist.rank x earlier
        (fun e ↦ reference (z.idx b).state.hist e (cached z b)) ((z.idx b).event (z.cmd b))
    else earlier

theorem invariant (x : Fin M) (n : ℕ) (le : n ≤ Q) :
    Archive x (z.base n).state.hist (z.base n).book (history z x n) := by
  induction n with
  | zero =>
    rw [Trace.base,z.start]
    exact Archive.initial Q z.anchor x
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have old : Archive x (z.idx b).state.hist (z.idx b).book (history z x n) := by
      rw [z.old]
      exact ih (by omega)
    rw [show n+1 = b.val+1 from rfl,z.ending,Trace.after,history,dite_eq_left b.isLt]
    exact old.step b (key := cached z b) (fun _ _ ↦ reference_good ..)

end BeeKEMVariants.Dynamic.D1Reset.OnTrace
