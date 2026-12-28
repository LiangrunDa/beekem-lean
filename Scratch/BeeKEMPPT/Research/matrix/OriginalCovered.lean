import Scratch.BeeKEMPPT.Research.matrix.OriginalReach
import Scratch.BeeKEMPPT.Research.global.PathOccurrences

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide SingleChallenge
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}

def Available {P : Suite} (i : Wide.Slot q) (r : Pairs P (Wide.count m q h))
    (p : Public.Root (User m) P) : Prop :=
  0 < p.op ∧ p.op ≤ q+1 ∧ p.tree.Perfect ∧ p.tree.depth ≤ h ∧
  (Repeated.slot q p.op = i → Covered i r p.author p.tree)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (k : ℕ) (i : Wide.Slot q) (w : Trial S z m q h) (a : Front S z m q h)
    (d : ℕ) (u : Back S z m q h)

theorem static_addresses {v : BeeKEM.Sample (User m) (P z)}
    (alloc : Origin.Allocated hh (sheet S z i w a d u) v) :
    Static v (Available i (pool S z a)) := by
  intro j mem upd
  obtain ⟨pos, le⟩ := alloc.bound j mem
  have issued : ∃ x τ, v.ops j = .update x τ := by
    rw [Network.isUpdate, (v.honest j mem).2] at upd
    cases he : v.ops j with
    | update x τ => exact ⟨x,τ,rfl⟩
    | _ => rw [he] at upd; contradiction
  obtain ⟨x,τ,op⟩ := issued
  have depth := (alloc.row j mem x τ op).1
  refine ⟨pos,le,(materialize_fits _ _).perfect,depth.le,fun eq ↦ ?_⟩
  change Repeated.slot q j = i at eq
  refine covered_of_addresses S z i a (v.ops j).author _ (d := d) w u ?_
  obtain ⟨ds, hit, uniq, src⟩ := PathOwners.oldAddresses alloc mem (v.ops j).author
  refine ⟨ds,hit,uniq,fun l present ↦ ?_⟩
  rw [← eq]
  exact src l present

theorem reachable (B : Wide.Player (P z) (bits z) m) (queries : Game.QueryBound B (q+1))
    (room : Nat.clog 2 (q+2) < h) :
    (source S z hh i w a d u).OpenMulti k B (Available i (pool S z a)) (fun _ _ ↦ True) := by
  let D := board S z hh m q
  let ω := (sheet S z i w a d u, fun _ : ℕ ↦ S.pad z)
  let side := fun _ : ℕ ↦ false
  refine forced_open k D ω side queries fun B' bound ↦ ?_
  exact static_addresses S z hh i w a d u (Origin.allocated hh (S.K z) (S.e z) k ω side bound room)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
