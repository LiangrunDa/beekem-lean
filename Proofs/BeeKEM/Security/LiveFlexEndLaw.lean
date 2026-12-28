module

public import Proofs.BeeKEM.Security.LiveFlexEnd

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.FlexEnd

open MeasureTheory IdealSecret
open scoped ENNReal

variable {U T : Type} {P : Suite} {m n q h : Nat}
  [MeasurableSpace P.DK] (S : Measure P.DK) [IsProbabilityMeasure S]

noncomputable abbrev worlds (n q h : Nat) : Measure (World P n q h) :=
  (cells (P := P) S q h).prod (Position.block (uniform n) (q+1))

noncomputable abbrev rowLaw (n h : Nat) : Measure (Row P n h) :=
  (Measure.pi fun _ : Fin h ↦ S).prod (uniform n)

theorem replace_preserving (n h : Nat) (i : Slot q) :
    MeasurePreserving (fun x : World P n q h × Row P n h ↦ replace i x.1 x.2)
      ((worlds S n q h).prod (rowLaw S n h)) (worlds S n q h) := by
  let r := Measure.pi fun _ : Fin h ↦ S
  exact ((FiniteRefresh.preserving (fun _ : Slot q ↦ r) i).prod
    (FiniteRefresh.preserving (fun _ : ↥(Finset.range (q+1)) ↦ uniform n) (coord i))).comp
    (Batch.Pool.regroup (cells (P := P) S q h) (Position.block (uniform n) (q+1)) r (uniform n))

variable (hh : 0 < h) (pad : Bits n) (enc : P.DK → Bits n)
    (preserve : MeasurePreserving enc S (uniform n))

include preserve in
theorem read_preserving (b : Bool) (p : Public.Root U P) :
    MeasurePreserving (fun r : Row P n h ↦ if b then enc (r.1 (level hh p)) else r.2)
      (rowLaw S n h) (uniform n) := by
  cases b with
  | true => exact preserve.comp ((measurePreserving_eval (fun _ : Fin h ↦ S)
      (level hh p)).comp measurePreserving_fst)
  | false => exact measurePreserving_snd

variable [Countable P.DK] [MeasurableSingletonClass P.DK]

theorem split (test : T → Prop) (b : Bool) (s : Public.Program U P n T)
    (go : Bits n → Public.Program U P n T) (i : Slot q) (read : Row P n h → Bits n)
    (law : MeasurePreserving read (rowLaw S n h) (uniform n))
    (step : ∀ (w : World P n q h) (r : Row P n h),
      run hh pad enc b s (replace i w r) = run hh pad enc b (go (read r)) w) :
    worlds S n q h {w | test (run hh pad enc b s w)} =
      ∫⁻ z, worlds S n q h {w | test (run hh pad enc b (go z) w)} ∂uniform n := by
  let E : Set (World P n q h × Bits n) :=
    {x | test (run hh pad enc b (go x.2) x.1)}
  have meas := (Set.to_countable E).measurableSet
  have move := (MeasurePreserving.id (worlds S n q h)).prod law
  rw [← (replace_preserving S n h i).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  refine Eq.trans ?_ ((move.measure_preimage meas.nullMeasurableSet).trans
    (Measure.prod_apply_symm meas))
  apply congrArg _
  ext x
  exact iff_of_eq (congrArg test (step x.1 x.2))

variable {free : Nat → Prop}

omit [MeasurableSpace P.DK] [Countable P.DK] [MeasurableSingletonClass P.DK] in
theorem tail_run (b : Bool) (w : World P n q h) (r : Row P n h)
    {p : Public.Root U P} (le : p.op ≤ q+1) {s : Public.Program U P n T}
    (once : (s.fill (fun _ ↦ pad)).Once (fun i ↦ free i ∧ i ≠ p.op - 1))
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    run hh pad enc b s (replace (Repeated.slot q p.op) w r) = run hh pad enc b s w :=
  run_off hh pad enc b w _ r once limit (fun a ↦ a.2 (Repeated.slot_val le))

include preserve

theorem reveal_step (test : T → Prop) (b : Bool) {p : Public.Root U P}
    {go : Bits n → Public.Program U P n T}
    (once : ((Public.Program.reveal p go).fill (fun _ ↦ pad)).Once free)
    (limit : (Public.Program.reveal p go).All (fun p ↦ p.op ≤ q+1)) :
    worlds S n q h {w | test (run hh pad enc b (.reveal p go) w)} =
      ∫⁻ z, worlds S n q h {w | test (run hh pad enc b (go z) w)} ∂uniform n := by
  apply split S hh pad enc test b _ go (Repeated.slot q p.op) _
    (read_preserving S hh enc preserve true p)
  intro w r
  rw [run_reveal]
  have eq : value hh enc (replace (Repeated.slot q p.op) w r).1 p =
      enc (r.1 (level hh p)) := by simp [value, replace]
  rw [eq]
  exact tail_run hh pad enc b w r limit.1 (once.2 _) (limit.2 _)

theorem ask_step (test : T → Prop) (b : Bool) {p : Public.Root U P} {j : Nat}
    {go : Bits n → Public.Program U P n T}
    (once : ((Public.Program.ask p j go).fill (fun _ ↦ pad)).Once free)
    (limit : (Public.Program.ask p j go).All (fun p ↦ p.op ≤ q+1)) :
    worlds S n q h {w | test (run hh pad enc b (.ask p j go) w)} =
      ∫⁻ z, worlds S n q h {w | test (run hh pad enc b (go z) w)} ∂uniform n := by
  apply split S hh pad enc test b _ go (Repeated.slot q p.op) _
    (read_preserving S hh enc preserve b p)
  intro w r
  rw [run_ask hh pad enc b p j go _ limit.1]
  have eq : value hh enc (replace (Repeated.slot q p.op) w r).1 p =
      enc (r.1 (level hh p)) := by simp [value, replace]
  have eq' : (replace (Repeated.slot q p.op) w r).2 (coord (Repeated.slot q p.op)) =
      r.2 := by simp [replace]
  rw [eq, eq']
  exact tail_run hh pad enc b w r limit.1 (once.2 _) (limit.2 _)

theorem same_test (test : T → Prop) {s : Public.Program U P n T}
    (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    worlds S n q h {w | test (run hh pad enc true s w)} =
      worlds S n q h {w | test (run hh pad enc false s w)} := by
  induction s generalizing free with
  | stop => rfl
  | reveal p go ih =>
    rw [reveal_step S hh pad enc preserve test true once limit,
      reveal_step S hh pad enc preserve test false once limit]
    exact lintegral_congr_ae (ae_of_all _ fun z ↦ ih z (once.2 z) (limit.2 z))
  | ask p j go ih =>
    rw [ask_step S hh pad enc preserve test true once limit,
      ask_step S hh pad enc preserve test false once limit]
    exact lintegral_congr_ae (ae_of_all _ fun z ↦ ih z (once.2 z) (limit.2 z))

omit preserve

theorem same (I : Public.Inputs (User m) P) (A : Player P n m) (k : Nat)
    (hh : 0 < h) (pad : Bits n) (enc : P.DK → Bits n) (S : Measure P.DK)
    [IsProbabilityMeasure S] (preserve : MeasurePreserving enc S (uniform n))
    (queries : Game.QueryBound A (q+1)) :
    ((cells (P := P) S q h).prod (Position.block (uniform n) (q+1))).real
      {w | Game.Accept k true (((I.tree A k).fill (value hh enc w.1)).eval
        (ReadTree.cut 0 (Position.extend w.2 pad)))} =
    ((cells (P := P) S q h).prod (Position.block (uniform n) (q+1))).real
      {w | Game.Accept k true (((I.tree A k).fill (value hh enc w.1)).eval
        (ReadTree.cut (q+1) (Position.extend w.2 pad)))} :=
  congrArg ENNReal.toReal (same_test S hh pad enc preserve (Game.Accept k true)
    (I.tree_once A k (fun _ ↦ pad)) (I.tree_all k queries))

end Proofs.BeeKEM.Security.Live.Wide.FlexEnd
