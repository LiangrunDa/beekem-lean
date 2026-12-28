module

public import Proofs.BeeKEMVariants.D1.Paths.AccessInspect
public import Proofs.BeeKEMVariants.D1.Paths.AccessCommit

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {s : Site Q M (P z).PK (Bits (bits z))}
open D1Traverse
variable {order : Fin Q → List ℕ}

variable {u : Fin Q}

theorem commit (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (sched : Schedule tr x order (u.val+1)) (k : ℕ) :
    let before := home tr x order u.val u.pos k
    let after := home tr x order (u.val+1) u.pos k
    before.receive x (named tr (u.val+1) i u) = some after := by
  intro before after
  have arr := arrival tr hit
  have one := one_item tr hit past sched
  have arrived := resolved_step hit arr.accepted sched one k
  have atSlot := slot_number (q := u) sched one
  refine commit_step x (allocation tr x order (u.val+1) u.pos i) _ ?_ ?_ arrived
  · rw [tr.old] at atSlot
    exact atSlot
  have span := congrArg Finset.card (arr.hot past)
  rw [Finset.card_insert_of_notMem arr.missing,tr.old] at span
  exact span

theorem receipt (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x) :
    let n := u.val+1
    let ord := chronological tr x
    let e := allocation tr x ord n u.pos
    let msg := named tr n i u
    Prefix p tr (chronological tr) n u.pos ∧
      ∀ k, (home tr x ord u.val u.pos k).receive x msg = some (home tr x ord n u.pos k) ∧
        Checked p tr e x ord n k i := by
  intro n ord e msg
  have ok := inspected p tr ordinary honest u.isLt (arrival tr hit).accepted
  exact ⟨ok.1,fun k ↦ ⟨commit tr hit past (scheduled tr x n) k,ok.2 k⟩⟩

end BeeKEMVariants.Dynamic.D1Access
