import Scratch.BeeKEMPPT.Research.matrix.OriginalListed

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h) (u : Back S z m q h)
    (queries : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h)

include queries room

theorem active_row (x : User m) (t : Tree (User m) (P z))
    (ok : t.depth ≤ h) (selected : intended S z hh A k i w a = some (x,t)) (y : Bits (bits z)) :
    score S z hh A k i (plant S z i w a t.depth u) y =
    observedRow S z i a u (program S z hh A k i w) y := by
  rw [score, source_result S z hh A k i w a t.depth u queries,
    same_gate S z hh A k i w a u queries room x t ok selected]
  unfold intended at selected
  simp only [observedRow, dispatch, program, choose, selected, ok, ↓reduceDIte, post, finish_eq,
    gate, Public.Inputs.guarded, reply_mask]
  rfl

theorem issued {p : Public.Root (User m) (P z)}
    (found : hit S z hh A k i (plant S z i w a 0 u) = some p) :
    p.tree.depth ≤ h := by
  have all := reachable S z hh k i w a 0 u
    (actor S z A (plant S z i w a 0 u).1) (queries _) room
  have cert := (Public.Program.locate_spec _ all.tree_roots found).2
  exact cert.2.2.2.1

theorem replay : Replay S z hh A k i w (program S z hh A k i w) := by
  intro a
  by_cases available : ∃ (x : User m) (t : Tree (User m) (P z)),
      t.depth ≤ h ∧ intended S z hh A k i w a = some (x,t)
  · obtain ⟨x,t,ok,selected⟩ := available
    refine ⟨t.depth,ok,fun u ↦ ⟨?_,active_row S z hh A k i w a u queries room x t ok selected⟩⟩
    intro p loc
    have eq := selected_sender S z hh k i w a t.depth u A loc
    exact congrArg Tree.depth (Prod.mk.inj (Option.some.inj (eq.symm.trans selected))).2
  · refine ⟨0,Nat.zero_le _,fun u ↦ ?_⟩
    have miss : hit S z hh A k i (plant S z i w a 0 u) = none := by
      cases loc : hit S z hh A k i (plant S z i w a 0 u) with
      | none => rfl
      | some p =>
        exact (available ⟨p.author,p.tree,issued S z hh A k i w a u queries room loc,
          selected_sender S z hh k i w a 0 u A loc⟩).elim
    refine ⟨fun _ loc ↦ by rw [miss] at loc; contradiction,fun y ↦ ?_⟩
    rw [no_score S z hh A k i queries _ miss]
    cases found : pre S z hh A k i w (label S z a) (pool S z a) with
    | none => simp only [observedRow, dispatch, program, choose, found, post, Bool.false_eq_true, ↓reduceIte]
    | some pair =>
      obtain ⟨x,t⟩ := pair
      have tooBig : ¬ t.depth ≤ h := fun ok ↦ available ⟨x,t,ok,found⟩
      simp only [observedRow, dispatch, program, choose, found, post, tooBig, ↓reduceDIte,
        Bool.false_eq_true, ↓reduceIte]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
