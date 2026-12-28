module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceLocal

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

def indexAt (n k : ℕ) (x : Fin M) : D1Access.Device Q M P S W :=
  if pos : 0 < Q then device tr (D1Access.chronological tr) n pos k x
  else ⟨D1Access.Directory.empty Q M,D1Access.Site.start Q M P W,D1Access.Wallet.blank Q S⟩

def coreAt (le : n ≤ Q) (k : ℕ) (x : Fin M) :=
  if pos : 0 < Q then stock tr (D1Access.chronological tr) le pos k x
  else (indexAt tr n k x).indexCells + 5 + (state tr le x).cells +
    2 + (known tr n x).card + (invitees (tr.base n).state.hist x).card +
    (front tr n x).top.count

def need (n k : ℕ) (x : Fin M) :=
  D1Access.indexSpace Q M + 20 + 14*(arrived tr n x).card +
    parentsCount tr n (inbox tr n x) + activeSlots tr n k x

theorem direct_index (le : n ≤ Q) (k : ℕ) (x : Fin M) :
    D1Access.Space (indexAt tr n k x) k (D1Ring.personal tr n x).card := by
  rw [indexAt]
  split
  · rename_i pos
    exact (local_state tr _ le (D1Access.canonical_schedule tr n) pos k x).indices
  have small := D1Ring.stream_history tr le x
  have empty : (D1Ring.personal tr n x).card = 0 := by omega
  rw [empty]
  constructor <;> simp [D1Access.Directory.empty,D1Access.Site.start,D1Access.Wallet.blank,
    D1Access.Device.indexCells,D1Access.indexSpace,D1Traverse.Arrays.blank,
    D1Ring.Header.width,D1Ring.empty]

theorem direct_site (le : n ≤ Q) (k : ℕ) (x : Fin M) :
    coreAt tr le k x ≤ need tr n k x := by
  rw [coreAt,need]
  split
  · rename_i pos
    have good := site tr _ le (D1Access.canonical_schedule tr n) pos k x
    rw [good.initialized]
    have bound := good.growth
    omega
  have hot := (finite_station tr le x).2
  have ids := hot.1
  have count := hot.2.1
  have top := (frontier tr le x).2.1
  have invites : (invitees (tr.base n).state.hist x).card ≤ (arrived tr n x).card :=
    invites_le.trans (arrived_card tr le x).ge
  rw [(direct_index tr le k x).total]
  omega

theorem rings (le : n ≤ Q) (k : ℕ) :
    (∑ x, activeSlots tr n k x) ≤ (D1Ring.rotations tr n).card ∧
    (D1Ring.rotations tr n).card ≤ n := by
  refine ⟨?_,D1Ring.rotations_le tr le⟩
  rw [D1Ring.rotations_card]
  exact Finset.sum_le_sum fun _ _ ↦ min_le_left _ _

theorem all_stations (le : n ≤ Q) (k : ℕ) :
    (∑ x, coreAt tr le k x) ≤ (∑ x, need tr n k x) ∧
    (∑ x, need tr n k x) ≤
      M * (D1Access.indexSpace Q M + 20 + 14*n + n*(M-1)) + n := by
  refine ⟨Finset.sum_le_sum fun x _ ↦ direct_site tr le k x,?_⟩
  let cap := D1Access.indexSpace Q M + 20 + 14*n + n*(M-1)
  have bound (x : Fin M) : need tr n k x ≤ cap + activeSlots tr n k x := by
    have le' := (hot_at tr le x).2
    have sub := (tr.base n).state.hist.sub x
    have d : parentsCount tr n (inbox tr n x) ≤ n*(M-1) :=
      (public_bound tr le sub).2.1.trans
        (Nat.mul_le_mul_right _ ((arrived_card tr le x).ge.trans le'))
    unfold need cap
    omega
  apply (Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ bound x)).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.add_le_add_left ((rings tr le k).1.trans (rings tr le k).2) _

end BeeKEMVariants.Dynamic.Space

end
