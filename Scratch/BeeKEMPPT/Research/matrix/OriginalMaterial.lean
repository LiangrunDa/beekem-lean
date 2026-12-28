import Scratch.BeeKEMPPT.Research.matrix.OriginalCoin
import Scratch.BeeKEMPPT.Research.matrix.OriginalPlay

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} (S : Setup P bits) (z : ℕ)
    (hh : 0 < h) (i : Wide.Slot q)

abbrev Front (S : Setup P bits) (z m q h : ℕ) := Earlier m q h (S.pairs z).length
abbrev Back (S : Setup P bits) (z m q h : ℕ) :=
  Later m q h (S.pairs z).length (S.coins z).length

def pool (a : Front S z m q h) : Pairs (P z) (Wide.count m q h) := pair S z ∘ a.2
def line (u : Back S z m q h) : Pairs (P z) h := pair S z ∘ u.2.1

variable (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

def plant : Trial S z m q h := late i (early i w a) (align m q h _ _ d u)

def sheet := world S z (plant S z i w a d u).1

theorem sheet_tag :
    Wide.Derived.tags (sheet S z i w a d u) i = (pair S z a.1).1 := by
  simp [Wide.Derived.tags, sheet, world, sample, plant, late, early]

theorem sheet_old (x : Address m q h) (ok : old i x) :
    (sheet S z i w a d u).1 x = pool S z a (Wide.code m q h x) := by
  rcases x with x | ⟨j,l⟩ | ⟨j,l⟩
  · rfl
  · rfl
  · have away : j ≠ i := (show j < i from ok).ne
    simp only [sheet, world, sample, plant, late, early, atFocus, away, ↓reduceIte, pool,
      Function.comp_apply, Wide.focus]

theorem sheet_prior :
    Wide.prior i (Wide.table (sheet S z i w a d u)) = Wide.prior i (oldTable (pool S z a)) := by
  funext j
  exact congrArg Prod.fst (sheet_old S z i w a d u _ (limit_old _ _))

theorem sheet_recipient (p : (P z).PK) :
    recipient i (Wide.table (sheet S z i w a d u)) p = recipient i (oldTable (pool S z a)) p := by
  simp only [recipient, Wide.lookup, sheet_prior]

theorem sheet_fresh (j : ℕ) :
    fresh S z i (plant S z i w a d u).1 j =
      pair S z (atDepth (align m q h _ _ d u) j) := by
  by_cases small : j < h <;>
    simp only [fresh, atDepth, small, ↓reduceDIte, plant, late, Wide.focus, atFocus, ↓reduceIte]

theorem sheet_root (ok : d ≤ h) :
    fresh S z i (plant S z i w a d u).1 d = pair S z u.1 := by
  rw [sheet_fresh, at_root _ ok]

theorem sheet_member (ok : d ≤ h) {j : ℕ} (small : j < d) :
    fresh S z i (plant S z i w a d u).1 j =
    line S z u ⟨j+(h-d), by omega⟩ := by
  rw [sheet_fresh, before_root _ ok small]
  rfl

def actual := Wide.tape hh (sheet S z i w a d u) i

theorem sheet_coin (ok : d ≤ h) {j : ℕ} (small : j < d)
    (k : Index m q h) (prior : old i ((Wide.code m q h).symm k)) :
    (actual S z hh i w a d u).coins (j+1) (pubs (pool S z a) k) =
    coin S z (u.2.2 (⟨j+(h-d), by omega⟩,pay i (pool S z a) k)) := by
  rw [pay_old i _ k prior, ← coins_at u ok small]
  simp only [actual, Wide.tape, Nat.add_sub_cancel, small.trans_le ok, ↓reduceDIte, sheet_recipient]
  simp only [sheet, world, sample, plant, late, ↓reduceIte, Function.comp_apply]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
