import Scratch.BeeKEMPPT.Research.matrix.OriginalCut
import Proofs.BeeKEM.Security.GeneralRosterReturned
import Proofs.BeeKEM.Security.SelectLevelsRecentWallet

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}
section
open Live.Wide.Select Live.Wide.Select.Levels
variable {P : Suite} {b : ℕ}

theorem accepted_view (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits b)
    (f : Transform (Draw P m q h) b) (k : ℕ) (x : Draw P m q h)
    (B : Wide.Player P b m) (queries : Game.QueryBound B (q+1))
    (i : Wide.Slot q) (known : P.PK → Bool)
    (initial : ∀ u, known (Wide.table x (Wide.init u)) = true)
    (nonTarget : ∀ j, j ≠ i → known (Wide.table x (Wide.focus j ⟨0,hh⟩)) = true)
    (pol : ReadTree.Policy (Bits b)) :
    let D := generate m q h hh K e
    Screen.Accept k i.val (Screen.view D f k B x pol) →
      Screen.Accept k i.val (Screen.view D f k (Screen.player known B) x pol) := by
  intro D
  refine (Screen.view_iff known D f k B x (Screen.Accept k i.val)
    (fun _ ht ↦ ht.1.2) ?_ pol).mp
  intro y score
  have valid := Timing.actual_derived D k (x,y) (fun _ ↦ false) B f
  have good : Screen.Accept k i.val ((D.derived f).game.run B k (fun _ ↦ false) (x,y)) := score
  apply (Scan.walletFor_iff_listed hh K e f k x y (fun _ ↦ false) B queries known).mp
  rw [Scan.walletFor_iff]
  intro v s leak a mem
  rcases Scan.mem_walletAddresses.mp mem with ⟨_,rfl⟩ | ⟨j,⟨seen,up,small⟩,rfl⟩
  · exact initial v
  · apply nonTarget j
    intro eq
    subst j
    exact (TracePlan.enough_row valid good leak (TracePlan.target_recent good.2.2) seen up).not_gt small

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

theorem source_result (queries : ∀ t, Game.QueryBound (A t) (q+1)) (y : Bits (bits z)) :
    result S z hh A k i (plant S z i w a d u) y =
    Wide.judge k (gate S z A k i w a (source S z hh i w a d u) y) := by
  let X := plant S z i w a d u
  let I := source S z hh i w a d u
  let known := fun p ↦ decide (p ∈ List.ofFn (pubs (pool S z a)))
  let B := client S z A i w a
  have first : ∀ x, known (Wide.table (sheet S z i w a d u) (Wide.init x)) = true :=
    fun x ↦ decide_eq_true (List.mem_ofFn.mpr ⟨Wide.code m q h (Wide.init x), rfl⟩)
  have rest : ∀ j, j ≠ i → known (Wide.table (sheet S z i w a d u) (Wide.focus j ⟨0,hh⟩)) = true := by
    intro j away
    refine decide_eq_true (List.mem_ofFn.mpr ⟨Wide.code m q h (Wide.focus j ⟨0,hh⟩), ?_⟩)
    simp only [pubs, pool, Wide.table, sheet, world, sample, plant, late, early, atFocus,
      Wide.focus, away, ↓reduceIte, Function.comp_apply]
  have ls : Screen.Lists I := by
    intro x ps
    simp [I, Data.publicInputs, Function.comp_def]
  have eq : actor S z A X.1 = B := congrArg A (local_tags S z i w a d u).symm
  unfold result read gate
  rw [eq, local_reply S z hh i w a d u]
  exact guarded_cut I B k i _ _ y (output S z hh X.1) _ (queries _)
    (other_eq S z hh i X.1) ls known (accepted_view hh (S.K z) (S.e z)
      (Wide.Derived.transform (S.enc z) (S.decode z)) k (sheet S z i w a d u) B (queries _) i
      known first rest)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
