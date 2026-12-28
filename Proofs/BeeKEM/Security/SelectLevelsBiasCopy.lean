module

public import Proofs.BeeKEM.Security.SelectLevelsBiasArray
public import Proofs.BeeKEM.Security.SelectLevelsRobustAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord value delta distance mem_delta radix)
open CoveringArray (Agrees)
open Cover (touched)
open Wallet

variable {L R d k : Nat} {i j : Slot q} {M : Mask m q} {t : Transcript (User m)}
    {v : CoveringArray.Row (Coord m q)} {u : Nat}

theorem row (active : M.row i = true) (eq : Agrees (touched i t.log) (value M) v)
    {b : User m} (le : j ≤ i) (up : Query.update b (j.val+1) ∈ t.log) :
    (Cover.mask i v).row j = M.row j := by
  rcases le.eq_or_lt with same|lt
  · subst j
    simp [Cover.mask,active]
  simp only [Cover.mask,ite_eq_right lt.ne,ite_eq_left lt]
  exact eq _ (Cover.of_update lt up)

theorem copy (active : M.row i = true) (eq : Agrees (touched i t.log) (value M) v)
    (ok : Lottery.Pins.Valid t.dag t.log k M) :
    Lottery.Pins.Valid t.dag t.log k (Cover.mask i v) := by
  constructor
  · intro j mark
    have le := Cover.prior mark
    constructor
    · intro x need
      obtain ⟨a,sent,_⟩ := need.1
      have on := (row active eq le sent).symm.trans mark
      exact (eq _ (Cover.of_initial le need.1)).trans ((ok.1 j on).1 x need)
    intro p dep
    have copy := dep
    obtain ⟨a,b,up,_,_,rot,_⟩ := copy
    have on := (row active eq le up).symm.trans mark
    exact (row active eq (dep.lt.le.trans le) rot).trans ((ok.1 j on).2 p dep)
  intro x s leak
  obtain ⟨ini,old⟩ := ok.2 x s leak
  constructor
  · intro h
    have same : (Cover.mask i v).initial x = M.initial x := eq _ (Cover.of_leak leak)
    exact ini (same.symm.trans h)
  intro a mark seen up
  exact old a ((row active eq (Cover.prior mark) up).symm.trans mark) seen up

def flip (v : CoveringArray.Row (Coord m q)) (M : Mask m q) : CoveringArray.Row (Coord m q) :=
  fun a ↦ if v a then !(value M a) else value M a

def patch (i : Slot q) (u : Nat) (v : CoveringArray.Row (Coord m q)) :=
  Cover.mask i (flip v (center (serial m q) u i))

def used (i : Slot q) (t : Transcript (User m)) (v : CoveringArray.Row (Coord m q)) :=
  (touched i t.log).filter fun a ↦ v a = true

theorem patch_active : (patch i u v).row i = true := by simp [patch,Cover.mask]

theorem obtain_patch {T : CoveringArray.Table (Coord m q) L} (cover : Covers d R T)
    (small : (touched i t.log).card ≤ d*R)
    (active : M.row i = true) (near : distance (center (serial m q) u i) M ≤ R)
    (ok : Lottery.Pins.Valid t.dag t.log k M) :
    ∃ a, (used i t (T a)).card ≤ R ∧ Lottery.Pins.Valid t.dag t.log k (patch i u (T a)) := by
  let B := center (serial m q) u i
  let diff := fun c ↦ decide (value B c ≠ value M c)
  have rare : used i t diff ⊆ delta B M := by
    intro c hc
    rw [mem_delta]
    exact of_decide_eq_true (Finset.mem_filter.mp hc).2
  obtain ⟨a,fit,le⟩ := cover.pattern (touched i t.log) diff
    ((Finset.card_le_card rare).trans near) small
  refine ⟨a,le,copy active ?_ ok⟩
  intro c hc
  change flip (T a) B c = value M c
  rw [flip,fit c hc]
  unfold diff
  cases value B c <;> cases value M c <;> decide

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Biased
