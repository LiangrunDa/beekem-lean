module

public import Proofs.BeeKEMVariants.D1.Paths.AccessFresh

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
open D1Traverse

variable {orders : Fin M → Fin Q → List ℕ} {pos : 0 < Q}

structure Prefix (orders : Fin M → Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) : Prop where
  maintained : Maintained.Exact tr (current tr orders n pos) (refs tr orders n pos) n
  exactList : ∀ x, ((current tr orders n pos).sites x).snapshot.1 =
    Address.list (positions tr orders n pos x)
      (Stage.listAt (tr.base n).state.hist ((tr.base n).state.hist.inbox x))
  currentSeat : ∀ x y,
    ((current tr orders n pos).sites x).current y =
      (Roster.address (tr.base n).state.hist ((tr.base n).state.hist.inbox x) y).map
        (fun j ↦ (positions tr orders n pos x j).val)
  archives : ∀ x, Stored tr (positions tr orders n pos x) n x
    ((tr.base n).state.hist.inbox x)
    (station tr (positions tr orders n pos x) x (orders x) n)
  compact : ∀ x k,
    Matches (positions tr orders n pos x)
      (held tr (positions tr orders n pos x) k n x)
      ((D1Ring.machine tr (min k Q) n).project x)
  allocated : ∀ x (b : Fin Q), b.val < n → ∀ i ∈ orders x b,
    (positions tr orders n pos x i).val =
      ((tr.base b.val).state.hist.inbox x).card + (orders x b).idxOf i
  delivered : ∀ x i, i ∈ (tr.base n).state.hist.inbox x →
    let e := positions tr orders n pos x
    let name := Head.LocalName.address (tr.base n).state i
    (locations tr orders n pos x).find name = some (e i) ∧
      ∀ k, Outcome p tr e n i x k (openName p tr e x (orders x) n k name)

theorem assembled (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (sched : Schedules tr orders n) (pos : 0 < Q) :
    Prefix p tr orders n pos := by
  refine ⟨actual_current tr orders n pos le,local_list tr le sched pos,current_slot tr le sched pos,
    ?_,?_,?_,?_⟩
  · intro x
    exact D1Access.running le (distinct le (sched x) pos)
      (allocation_zero tr x (orders x) n pos) (sched x)
  · intro x k
    exact machine tr (min k Q) x n le (distinct le (sched x) pos)
  · intro x b lt i hi
    exact counter le (sched x) pos lt hi
  intro x i got
  exact by_name p tr ordinary honest le (sched x) got

theorem endpoint (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (got : i ∈ (tr.base n).state.hist.inbox x) :
    let pos := positive tr le got
    let e := positions tr (chronological tr) n pos x
    let name := Head.LocalName.address (tr.base n).state i
    Prefix p tr (chronological tr) n pos ∧
    ∀ k, let out := openName p tr e x (chronological tr x) n k name
      Outcome p tr e n i x k out ∧
      (∀ y, out = some y → ∃ v,
        D1Traverse.Exact y v ((tr.base n).book i).n ∧
        namedCost y = 12+6*Nat.log 2 v ∧
        namedCost y ≤ 12+6*Nat.clog 2 ((tr.base n).book i).n) := by
  intro pos e name
  have ready := assembled p tr ordinary honest le (canonical_schedule tr n) pos
  refine ⟨ready,?_⟩
  intro k
  have out := (ready.delivered x i got).2 k
  exact ⟨out,fun _ hit ↦ out.time hit⟩

end BeeKEMVariants.Dynamic.D1Access
