module

public import Proofs.BeeKEMVariants.D1.Paths.AccessSupport

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

structure Delta (Q M : ℕ) (α β γ : Type) where
  labels : List (Label M × Fin Q)
  entries : List (Packet Q M α γ)
  rotation : Option (Fin Q × β)

def Device.start (Q M : ℕ) (α β γ : Type) : Device Q M α β γ :=
  ⟨Directory.empty Q M,Site.start Q M α γ,Wallet.blank Q β⟩

def Device.step (u : Device Q M α β γ) (x : Fin M) (k : ℕ) (v : Delta Q M α β γ) :
    Device Q M α β γ :=
  ⟨u.names.feed v.labels,u.records.feed x v.entries,u.privateKeys.advance (min k Q) v.rotation⟩

noncomputable section

def delta (tr : Stage.Trace Q M α β γ A) (e : ℕ → Fin Q) (x : Fin M)
    (b : Fin Q) (xs : List ℕ) : Delta Q M α β γ :=
  ⟨xs.map (entryAt tr e (b.val+1)),batch tr e b xs,own tr e x b⟩

theorem local_step (tr : Stage.Trace Q M α β γ A) (e : ℕ → Fin Q) (x : Fin M)
    (order : Fin Q → List ℕ) (q : Fin Q) (k : ℕ) :
    localDevice tr e x order (q.val+1) k =
      (localDevice tr e x order q.val k).step x k (delta tr e x q (order q)) := by
  rw [localDevice,directory_step,station_step,account_step]
  rfl

theorem delta_eq (sched : Schedule tr x order (q.val+1))
    (agree : ∀ j ∈ (tr.base (q.val+1)).state.hist.inbox x, e j = f j) :
    delta tr e x q (order q) = delta tr f x q (order q) := by
  have fresh : ∀ j ∈ order q, j ∈ (tr.base (q.val+1)).state.hist.inbox x := by
    intro j here
    have mem := List.mem_toFinset.mpr here
    rw [(sched q q.val.lt_succ_self).listed] at mem
    exact (Finset.mem_sdiff.mp mem).1
  have names : (order q).map (entryAt tr e (q.val+1)) =
      (order q).map (entryAt tr f (q.val+1)) := by
    apply List.map_congr_left
    intro i hi
    rw [entryAt,entryAt,agree _ (fresh i hi)]
  have entries : batch tr e q (order q) = batch tr f q (order q) :=
    List.map_congr_left (fun i hi ↦ item_support q.isLt (fresh i hi) agree)
  have personal : own tr e x q = own tr f x q := by
    dsimp only [own]
    split
    · rename_i mine
      rw [agree _ (own_here mine)]
    rfl
  rw [delta,delta,names,entries,personal]

theorem state_eq (le : n ≤ Q) (sched : Schedule tr x order n) (k : ℕ)
    (agree : ∀ j ∈ (tr.base n).state.hist.inbox x, e j = f j) :
    localDevice tr e x order n k = localDevice tr f x order n k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have prior : Schedule tr x order n := fun q lt ↦ sched _ (lt.trans n.lt_succ_self)
    have before := ih b.isLt.le prior (fun j hj ↦ agree _ ((tr.later n.le_succ le).hist.inbox x hj))
    rw [show n+1 = b.val+1 from rfl,local_step,local_step tr f,before,
      delta_eq (q := b) sched agree]

end
end BeeKEMVariants.Dynamic.D1Access
