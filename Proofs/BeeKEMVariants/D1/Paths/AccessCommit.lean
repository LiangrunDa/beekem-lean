module

public import Proofs.BeeKEMVariants.D1.Paths.AccessReceive
public import Proofs.BeeKEMVariants.D1.Paths.AccessOnline

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open D1Traverse
variable {α β γ A : Type} {Q M n i j k l : ℕ} {x : Fin M} {q : Fin Q}
  {e f : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}
  {order : Fin Q → List ℕ}

def home (tr : Stage.Trace Q M α β γ A) (x : Fin M) (order : Fin Q → List ℕ)
    (n : ℕ) (pos : 0 < Q) (k : ℕ) : Station Q M α β γ :=
  ⟨((tr.base n).state.hist.inbox x).card,online tr x order n pos k⟩

theorem online_index (le : n ≤ Q) (sched : Schedule tr x order n) (pos : 0 < Q) (k : ℕ) :
    Indexed tr (allocation tr x order n pos) n ((tr.base n).state.hist.inbox x)
      (online tr x order n pos k).names :=
  indexed _ le sched

theorem resolved_step (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (here : i ∈ (tr.base (q.val+1)).state.hist.inbox x)
    (sched : Schedule tr x order (q.val+1)) (singleton : order q = [i]) (k : ℕ) :
    let e := allocation tr x order (q.val+1) q.pos
    (online tr x order q.val q.pos k).receive x (e i) (named tr (q.val+1) i q) =
      online tr x order (q.val+1) q.pos k := by
  intro e
  have next := received_step hit sched singleton k
  dsimp only at next
  have installed := online_index q.isLt sched q.pos k
  rw [next] at installed
  rw [next]
  exact receive_eq q.isLt here _ installed q

theorem commit_step {before after : Station Q M α β γ} (x : Fin M) (id : Fin Q)
    (msg : Named M α γ)
    (address : id.val = before.size) (span : after.size = before.size+1)
    (eq : before.device.receive x id msg = after.device) :
    before.receive x msg = some after := by
  have room : before.size < Q := address ▸ id.isLt
  have same : (⟨before.size,room⟩ : Fin Q) = id := Fin.ext address.symm
  rw [Station.receive,dite_eq_left room,same,eq,← span]

end BeeKEMVariants.Dynamic.D1Access
