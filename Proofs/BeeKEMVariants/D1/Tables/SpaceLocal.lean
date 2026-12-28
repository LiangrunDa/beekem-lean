module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceHeads
public import Proofs.BeeKEMVariants.D1.Tables.SpaceLookup

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

variable (orders : Fin M → Fin Q → List ℕ)

def heapPositions (n : ℕ) (pos : 0 < Q) (x : Fin M) :=
  let g := (tr.base n).state.hist
  let j := g.dag.cut (g.inbox x)
  if g.inbox x = g.dag.atEvent j then
    location tr (D1Access.positions tr orders n pos x) n x j else ∅

theorem current_positions (le : n ≤ Q) (pos : 0 < Q) (x : Fin M) :
    (heapPositions tr orders n pos x).card ≤ (arrived tr n x).card := by
  unfold heapPositions
  dsimp only
  split
  · exact location_count tr _ le _ _
  exact Nat.zero_le _

def growing (le : n ≤ Q) (pos : 0 < Q) (k : ℕ) (x : Fin M) :=
  let dev := device tr orders n pos k x
  5 + hotCount tr orders le pos x + (front tr n x).top.count +
    (heapPositions tr orders n pos x).card +
    (edges tr (D1Access.positions tr orders n pos x) n (inbox tr n x)).card +
    dev.privateKeys.ring.head.width (min k Q)

def stock (le : n ≤ Q) (pos : 0 < Q) (k : ℕ) (x : Fin M) :=
  (device tr orders n pos k x).indexCells + growing tr orders le pos k x

structure SiteReceipt (le : n ≤ Q) (pos : 0 < Q) (k : ℕ) (x : Fin M) : Prop where
  exact : Local tr orders le pos k x
  fresh : (arrived tr n x).card = (inbox tr n x).card
  observed : ∀ i ∈ inbox tr n x, ∃ cell,
    let e := D1Access.positions tr orders n pos x
    (device tr orders n pos k x).records.entry (e i) = some cell ∧
    ∀ w : Node (Symbol Q M),
      (e i,D1Path.label w) ∈ headTable tr e n (inbox tr n x) ∧
        Uses ((alive tr n (inbox tr n x)).image e) (edges tr e n (inbox tr n x)) w ↔
      w = cell.frame.out.root
  growth : growing tr orders le pos k x ≤
    20+14*(arrived tr n x).card + parentsCount tr n (inbox tr n x) + activeSlots tr n k x
  initialized : stock tr orders le pos k x =
    D1Access.indexSpace Q M + growing tr orders le pos k x
  patches : fragments tr n (inbox tr n x) =
    parentsCount tr n (inbox tr n x) + 2*(alive tr n (inbox tr n x)).card
  lane : parentsCount tr n (inbox tr n x) ≤
    ∑ i ∈ inbox tr n x, fee (tr.base n).state.hist ((tr.base n).book i).n i

theorem site (le : n ≤ Q) (sched : D1Access.Schedules tr orders n) (pos : 0 < Q) (k : ℕ)
    (x : Fin M) : SiteReceipt tr orders le pos k x := by
  have cur := local_state tr orders le sched pos k x
  have sub := (tr.base n).state.hist.sub x
  refine ⟨cur,arrived_card tr le x,
    fun _ hi ↦ resident tr _ le sub cur.stored cur.graph hi,?_,?_,
    public_rows tr le sub,(public_bound tr le sub).1⟩
  · have live := cur.hot
    have top := (frontier tr le x).2.1
    have ptr := current_positions tr orders le pos x
    dsimp only [growing,activeSlots]
    rw [cur.graph.branches,cur.indices.width]
    omega
  rw [stock,cur.indices.total]

theorem ring_sum (k : ℕ) (le : n ≤ Q) :
    (∑ x, activeSlots tr n k x) + (D1Ring.rotations tr n).card ≤ 2*n := by
  have bound := D1Ring.peak tr k le
  have eq (x : Fin M) : activeSlots tr n k x =
      ((D1Ring.machine tr k n).privateState x).head.width k := by
    change _ = ((D1Ring.machine tr k n).project x).ring.head.width k
    rw [D1Ring.projected tr k le x,D1Ring.stream_width tr k le x]
    rfl
  simp only [eq]
  exact bound

end BeeKEMVariants.Dynamic.Space

end
