module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceHome
public import Proofs.BeeKEMVariants.D1.Tables.SpacePayload
public import Proofs.BeeKEMVariants.D1.Paths.AccessSpace

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}
open D1Access (positions Schedules)

variable (orders : Fin M → Fin Q → List ℕ)

def board (n : ℕ) (pos : 0 < Q) (x : Fin M) :=
  (D1Access.current tr orders n pos).sites x

def table (le : n ≤ Q) (pos : 0 < Q) (x : Fin M) :
    Image (known tr n x) (board tr orders n pos x).source.index.n :=
  encode ((D1Access.actual_current tr orders n pos le).sites x)

def authFields (n : ℕ) (pos : 0 < Q) (x : Fin M) :=
  extra ((D1Access.current tr orders n pos).homes x) (known tr n x)
    (invitees (tr.base n).state.hist x)

def device (n : ℕ) (pos : 0 < Q) (k : ℕ) (x : Fin M) :=
  D1Access.localDevice tr (positions tr orders n pos x) x (orders x) n k

def activeSlots (n : ℕ) (k : ℕ) (x : Fin M) := min (D1Ring.personal tr n x).card k

def inbox (n : ℕ) (x : Fin M) := (tr.base n).state.hist.inbox x

def hotCount (le : n ≤ Q) (pos : 0 < Q) (x : Fin M) :=
  (table tr orders le pos x).cells + 2 + (known tr n x).card +
    (invitees (tr.base n).state.hist x).card

structure Local (le : n ≤ Q) (pos : 0 < Q) (k : ℕ) (x : Fin M) : Prop where
  indices : D1Access.Space (device tr orders n pos k x) k (D1Ring.personal tr n x).card
  roster : Decodes (table tr orders le pos x) (board tr orders n pos x)
    (tr.base n).state.hist (inbox tr n x)
  permit : (authFields tr orders n pos x).home (table tr orders le pos x).source =
    (D1Access.current tr orders n pos).homes x
  localSlot : ∀ u, (board tr orders n pos x).current u =
    (Roster.address (tr.base n).state.hist (inbox tr n x) u).map
      (fun j ↦ (positions tr orders n pos x j).val)
  hot : hotCount tr orders le pos x ≤ 13+12*(arrived tr n x).card
  stored : D1Access.Stored tr (positions tr orders n pos x) n x (inbox tr n x)
    (device tr orders n pos k x).records
  graph : DAG tr (positions tr orders n pos x) n (inbox tr n x)

theorem local_state (le : n ≤ Q) (sched : Schedules tr orders n)
    (pos : 0 < Q) (k : ℕ) (x : Fin M) : Local tr orders le pos k x := by
  let g := (tr.base n).state.hist
  have exact := D1Access.actual_current tr orders n pos le
  have dist := D1Access.distinct le (sched x) pos
  have dec := decode (exact.sites x) (by rfl)
  have home : Permit.Fits (tr.base n).state.owner g x
      ((D1Access.current tr orders n pos).homes x) := by
    rw [exact.homes]
    exact (Home.valid tr n le).fits _
  refine ⟨D1Access.device_space tr le (sched x) pos k,dec,?_,
    D1Access.current_slot tr le sched pos x,?_,
    D1Access.running le dist (D1Access.allocation_zero tr x (orders x) n pos) (sched x),
    dag tr _ le (g.sub x) (g.localClosed x) (fun _ ha _ hb ↦ dist _ (g.sub _ ha) _ (g.sub _ hb))⟩
  · exact (congrArg (Extra.home (authFields tr orders n pos x)) dec.source).trans
      (home_exact home (exact.sites x))
  have ids : (known tr n x).card ≤ 2*(g.inbox x).card := persons_bound _ _
  have grants : (invitees g x).card ≤ (g.inbox x).card := invites_le
  have cap : (board tr orders n pos x).capacity ≤ (g.inbox x).card :=
    (exact.peak x).le.trans (peak_bound tr le x)
  have idx : (board tr orders n pos x).source.index.n ≤ (g.inbox x).card :=
    (exact.sites x).index.count.le.trans (Finset.card_le_card (Finset.filter_subset _ _))
  rw [arrived_card tr le]
  change 8 + (board tr orders n pos x).capacity + (known tr n x).card +
      (3 + 6*(board tr orders n pos x).source.index.n) + 2 + (known tr n x).card +
        (invitees g x).card ≤ 13 + 12*(g.inbox x).card
  omega

end BeeKEMVariants.Dynamic.Space

end
