module

public import Proofs.BeeKEMVariants.D1.Paths.AccessInbox

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}

theorem Stored.later (ok : Stored tr e q.val x ids s)
    (sub : ids ⊆ (tr.base q.val).state.hist.seen) :
    Stored tr e (q.val+1) x ids s := by
  have inc := (tr.later q.val.le_succ q.isLt).hist
  refine ⟨ok.headers,ok.valid,?_,?_⟩
  · intro j hj b hit
    have before : ids ⊆ (tr.idx q).state.hist.seen := by rw [tr.old]; exact sub
    rw [Recover.messages_keep tr q before hj]
    exact ok.covered j hj b hit
  intro j hj
  obtain ⟨cell,lookup,live,root,size,owner⟩ := ok.localAt _ hj
  obtain ⟨b,_,born,_⟩ := (tr.sound q.val q.isLt.le).old (sub hj)
  have saved : (D1Reset.OnTrace.history tr x (q.val+1) j).header =
      (D1Reset.OnTrace.history tr x q.val j).header := by
    rw [Address.retained tr x _ q.isLt (inc.seen (sub hj)) born,
      Address.retained tr x _ q.isLt.le (sub hj) born]
  rw [inc.event _ (sub hj),saved]
  exact ⟨cell,lookup,live,root,size,owner⟩

def gap (tr : Trace Q M α β γ A) (x : Fin M) (q : Fin Q) :=
  (tr.base (q.val+1)).state.hist.inbox x \ (tr.base q.val).state.hist.inbox x

def Schedule (tr : Trace Q M α β γ A) (x : Fin M) (order : Fin Q → List ℕ) (n : ℕ) :=
  ∀ q : Fin Q, q.val < n →
    Boundary.Topo (tr.base (q.val+1)).state.hist.dag (gap tr x q) (order q)

def batch (tr : Trace Q M α β γ A) (e : ℕ → Fin Q) (q : Fin Q) (xs : List ℕ) :=
  xs.map (item tr e (q.val+1))

def station (tr : Trace Q M α β γ A) (e : ℕ → Fin Q) (x : Fin M)
    (order : Fin Q → List ℕ) : ℕ → Site Q M α γ
  | 0 => .start _ _ _ _
  | n+1 =>
    let old := station tr e x order n
    if h : n < Q then
      let b : Fin Q := ⟨n,h⟩
      old.feed x (batch tr e b (order b))
    else old

variable {order : Fin Q → List ℕ}

theorem station_step (tr : Trace Q M α β γ A) (e : ℕ → Fin Q)
    (x : Fin M) (order : Fin Q → List ℕ) (q : Fin Q) :
    station tr e x order (q.val+1) =
      (station tr e x order q.val).feed x (batch tr e q (order q)) := by
  rw [station,dite_eq_left q.isLt]

theorem Stored.advance (ok : Stored tr e q.val x ((tr.base q.val).state.hist.inbox x) s)
    (unique : Address.Distinct e (tr.base (q.val+1)).state.hist.seen)
    (zero : (e 0).val = 0) {xs : List ℕ}
    (topo : Boundary.Topo (tr.base (q.val+1)).state.hist.dag (gap tr x q) xs) :
    Stored tr e (q.val+1) x ((tr.base (q.val+1)).state.hist.inbox x) (s.feed x (batch tr e q xs)) := by
  have inc := (tr.later q.val.le_succ q.isLt).hist.inbox x
  have eq : (tr.base q.val).state.hist.inbox x ∪ xs.toFinset =
      (tr.base (q.val+1)).state.hist.inbox x := by
    rw [topo.listed,gap,Finset.union_sdiff_of_subset inc]
  have sub := (tr.base (q.val+1)).state.hist.sub x
  have closed := (tr.base (q.val+1)).state.hist.localClosed x
  rw [← eq] at sub closed ⊢
  exact (ok.later ((tr.base q.val).state.hist.sub x)).feed
    q.isLt unique zero xs sub closed topo.order

theorem running (le : n ≤ Q) (unique : Address.Distinct e (tr.base n).state.hist.seen)
    (zero : (e 0).val = 0) (sched : Schedule tr x order n) :
    Stored tr e n x ((tr.base n).state.hist.inbox x) (station tr e x order n) := by
  induction n with
  | zero =>
    rw [Trace.base,tr.start]
    exact empty_site tr e 0 x
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have sub := (tr.later n.le_succ le).hist.seen
    have prev : Address.Distinct e (tr.base n).state.hist.seen :=
      fun i hi j hj ↦ unique _ (sub hi) _ (sub hj)
    have old := ih b.isLt.le prev (fun q lt ↦ sched q (lt.trans n.lt_succ_self))
    rw [show n+1 = b.val+1 from rfl,station_step]
    exact old.advance (q := b) unique zero (sched b n.lt_succ_self)

def chronological (tr : Trace Q M α β γ A) (x : Fin M) (q : Fin Q) :=
  (gap tr x q).sort (· ≤ ·)

theorem scheduled (tr : Trace Q M α β γ A) (x : Fin M) (n : ℕ) :
    Schedule tr x (chronological tr x) n :=
  fun _ _ ↦ Boundary.Topo.sorted _ _

end BeeKEMVariants.Dynamic.D1Access
