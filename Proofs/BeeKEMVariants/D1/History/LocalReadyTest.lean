module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyChoices

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

variable {addr : Fin w → U × ℕ} {X Y : Finset (Fin w)} {qs : List (Request U)}

def sent (s : Ledger.State U) (a : U) := Ledger.step s (.update a)
def probe (a b : U) (k : ℕ) : List (Request U) := [.update a,.deliver a k b]
def finish (s : Ledger.State U) (a b : U) (k : ℕ) :=
  Ledger.step (sent s a) (.deliver a k b)

structure Trial (s : Ledger.State U) (K : View) (R : Finset U) (u : Fin w ↪ ℕ)
    (a b : U) (k : ℕ) (X Y : Finset (Fin w)) : Prop where
  before : Poised s.hist K R u a b X Y
  number : s.count a + 1 = k
  issued : Ledger.plan s (.update a) = .publish (.update a)

theorem Poised.trial (pre : Poised s.hist K R u a b X Y) (own : s.owner = some o)
    (number : s.count a + 1 = k) : Trial s K R u a b k X Y := by
  refine ⟨pre,number,post own ?_⟩
  apply Policy.update_iff.mpr
  rw [pre.left]
  exact (pre.base.select pre.old X).inside a pre.sender

namespace Trial
variable (ok : Trial s K R u a b k X Y)

include ok

theorem history : (sent s a).hist = s.hist.publish (.update a) :=
  Ledger.history_publish ok.issued

theorem index : (sent s a).index a k = some s.hist.rank := by
  rw [← ok.number]
  exact Ledger.publish_index ok.issued

theorem event : (sent s a).hist.event s.hist.rank = .update a := by
  rw [ok.history,History.publish_event]

theorem past : (sent s a).hist.dag.past s.hist.rank = K ∪ X.map u := by
  rw [ok.history,History.publish_past]
  exact ok.before.left

theorem box : (sent s a).hist.inbox b = K ∪ Y.map u := by
  rw [ok.history,History.publish_other _ (.update a) (Ne.symm ok.before.diff)]
  exact ok.before.right

theorem fresh : s.hist.rank ∉ (sent s a).hist.inbox b := by
  rw [ok.box,← ok.before.right]
  exact fun mem ↦ s.hist.fresh (s.hist.sub _ mem)

theorem choose (Z : Finset (Fin w)) :
    LiveSet (sent s a).hist (K ∪ Z.map u) R :=
  (ok.before.base.select ok.before.old Z).later (Ledger.step_extends s (.update a))

theorem insert_more {Z : Finset (Fin w)} (sub : X ⊆ Z) :
    LiveSet (sent s a).hist (insert s.hist.rank (K ∪ Z.map u)) R := by
  have earlier : (sent s a).hist.dag.past s.hist.rank ⊆ K ∪ Z.map u := by
    rw [ok.past]
    exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.map_subset_map.mpr sub)
  exact (ok.choose Z).rotate (Ledger.index_sound ok.index).1
    (fun bad ↦ s.hist.fresh ((ok.before.base.select ok.before.old Z).sub bad)) earlier ok.event

theorem version : LiveSet (sent s a).hist ((sent s a).hist.dag.atEvent s.hist.rank) R := by
  rw [DAG.atEvent,ok.past]
  exact ok.insert_more (Finset.Subset.refl _)

theorem merged :
    LiveSet (sent s a).hist
      ((sent s a).hist.inbox b ∪ (sent s a).hist.dag.atEvent s.hist.rank) R := by
  rw [ok.box,DAG.atEvent,ok.past,Finset.union_insert]
  have eq : K ∪ Y.map u ∪ (K ∪ X.map u) = K ∪ (X ∪ Y).map u := by
    ext j
    rw [Finset.map_union]
    simp only [Finset.mem_union]
    tauto
  rw [eq]
  exact ok.insert_more Finset.subset_union_left

theorem paid (no : Cold s.hist u b) :
    Policy.paid (sent s a).hist.dag (sent s a).hist.event
      ((sent s a).hist.inbox b) b s.hist.rank = true :=
  cold_paid (no.later ok.before.old (Ledger.step_extends _ _)) ok.box ok.past

theorem live : In (sent s a).hist ((sent s a).hist.inbox b) b := by
  rw [ok.box]
  exact (ok.choose Y).inside b ok.before.receiver

theorem never :
    Threshold.removals (sent s a).hist.event ((sent s a).hist.inbox b) b = ∅ := by
  rw [ok.box]
  exact ((ok.choose Y).clean b ok.before.receiver).empty

def endpoint : Endpoint U X Y :=
  ⟨sent s a,a,b,s.hist.rank,k,u,K,ok.index,(Ledger.index_sound ok.index).1,
    ok.fresh,ok.event,ok.live,ok.never,ok.before.old.free,ok.past,ok.box⟩

theorem accepted : Ledger.delivery (sent s a) a k b = some s.hist.rank ↔ X ⊆ Y :=
  ok.endpoint.iff_subset

theorem ready : Ready (sent s a).hist s.hist.rank b ↔ X ⊆ Y := by
  rw [← ok.accepted,Ledger.delivery_iff]
  exact (and_iff_right ok.index).symm

theorem decision :
    Ledger.plan (sent s a) (.deliver a k b) =
      if X ⊆ Y then .receive b s.hist.rank else .deny := by
  by_cases sub : X ⊆ Y
  · rw [ite_eq_left sub]
    exact accept ok.index (ok.ready.mpr sub)
  rw [ite_eq_right sub,Ledger.plan,Ledger.delivery,ok.index]
  have miss : ¬Ready (sent s a).hist s.hist.rank b := mt ok.ready.mp sub
  simp [Option.filter,Ready] at miss ⊢
  simp [miss]

theorem result :
    (finish s a b k).hist =
      if X ⊆ Y then (sent s a).hist.receive b s.hist.rank else (sent s a).hist := by
  change Ledger.nextHist _ (Ledger.plan _ _) = _
  rw [ok.decision]
  split <;> rfl

theorem trace (sub : X ⊆ Y) : Accepted s (probe a b k) := by
  refine .cons (by rw [ok.issued]; nofun) (.cons ?_ (.nil _))
  change Ledger.plan (sent s a) _ ≠ .deny
  rw [ok.decision,ite_eq_left sub]
  nofun

theorem rank : (finish s a b k).hist.rank = s.hist.rank + 1 := by
  rw [ok.result,ok.history]
  split <;> simp

theorem small (old : Small s.hist) : Small (finish s a b k).hist := by
  rw [ok.result,ok.history]
  split <;> exact old.pass (fun _ ↦ nofun)

theorem other (za : z ≠ a) (zb : z ≠ b) :
    (finish s a b k).hist.inbox z = s.hist.inbox z := by
  rw [ok.result,ok.history]
  split
  · rw [History.receive_other _ _ _ zb,History.publish_other _ _ za]
  rw [History.publish_other _ _ za]

theorem count (own : s.owner = some o) (za : z ≠ a) :
    (finish s a b k).count z = s.count z := by
  have fixed : (finish s a b k).owner = some o := Ledger.owner_mono _ (Ledger.owner_mono _ own)
  rw [Ledger.State.count,Ledger.State.count,fixed,own,ok.result,ok.history]
  split <;> simp [History.count_publish,Event.author,za]

end Trial

end BeeKEMVariants.Dynamic.D1LocalReady
