import Scratch.BeeKEMPPT.TickPassing

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree

open Live Live.Wide Live.Wide.Select
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Batch.Path (diff)
open IdealSecret SingleChallenge MeasureTheory
open scoped ENNReal

structure PassingLaw (Ω H : Type) [MeasurableSpace Ω] where
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  pass : Bool → Ω → Prop
  seen : Bool → Ω → H
  count : ∀ b, (Set.range (seen b)).Countable
  meas : ∀ b (f : H → Bool), MeasurableSet {x | pass b x ∧ f (seen b x) = true}

namespace PassingLaw

variable {Ω H : Type} [MeasurableSpace Ω] (R : PassingLaw Ω H)
noncomputable section

def event (f : H → Bool) (b : Bool) : ℝ :=
  R.μ.real {x | R.pass b x ∧ f (R.seen b x) = true}

def atom (b : Bool) (a : H) : ℝ :=
  R.μ.real {x | R.pass b x ∧ R.seen b x = a}

def delta (a : H) : ℝ := R.atom true a - R.atom false a

def l1 : ℝ := ∑' a, |R.delta a|

def score (f : H → Bool) : ℝ := diff (R.event f)

theorem event_sum (f : H → Bool) (b : Bool) :
    HasSum (fun a ↦ if f a then R.atom b a else 0) (R.event f b) := by
  classical
  have : IsProbabilityMeasure R.μ := R.prob
  let A := Set.range (R.seen b)
  have : Countable A := (R.count b).to_subtype
  let B := fun a : H ↦ {x | R.pass b x ∧ R.seen b x = a}
  let D := fun a : A ↦ if f a.val then B a.val else ∅
  have hb (a : H) : MeasurableSet (B a) := by
    simpa only [B,decide_eq_true_eq] using R.meas b (fun h ↦ decide (h = a))
  have hm (a : A) : MeasurableSet (D a) := by
    unfold D
    split
    · exact hb _
    · exact MeasurableSet.empty
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    simp only [D,B] at hx hy
    split at hx
    · split at hy
      · exact ne (Subtype.ext (hx.2.symm.trans hy.2))
      · contradiction
    · contradiction
  have union : {x | R.pass b x ∧ f (R.seen b x) = true} = ⋃ a : A, D a := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨ok,yes⟩
      refine ⟨⟨R.seen b x,x,rfl⟩,?_⟩
      simpa only [D,yes,ite_true,B,Set.mem_ofPred_eq,and_true] using ok
    · rintro ⟨a,ha⟩
      simp only [D,B] at ha
      split at ha
      · rename_i yes
        exact ⟨ha.1,ha.2.symm ▸ yes⟩
      · contradiction
  have support : Function.support (fun a ↦ if f a then R.atom b a else 0) ⊆ A := by
    intro a ha
    by_contra no
    have empty : B a = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ no ⟨x,hx.2⟩
    apply ha
    simp only [atom,show {x | R.pass b x ∧ R.seen b x = a} = ∅ from empty,measureReal_empty,
      ite_self]
  apply (hasSum_subtype_iff_of_support_subset support).mp
  rw [event,union,measureReal_def,measure_iUnion hd hm,
    ENNReal.tsum_toReal_eq (fun i ↦ measure_ne_top R.μ (D i))]
  have fin : (∑' i, R.μ (D i)) ≠ ⊤ := by
    rw [← measure_iUnion hd hm]
    exact measure_ne_top _ _
  refine (ENNReal.hasSum_toReal fin).congr_fun ?_
  intro a
  simp only [Function.comp_apply,D,B,atom,measureReal_def]
  split
  · rfl
  · simp

theorem score_sum (f : H → Bool) :
    HasSum (fun a ↦ if f a then R.delta a else 0) (R.score f) := by
  refine ((R.event_sum f true).sub (R.event_sum f false)).congr_fun ?_
  intro a
  cases f a <;> simp [delta]

def pos : H → Bool := fun a ↦ decide (0 ≤ R.delta a)

def neg : H → Bool := fun a ↦ !(R.pos a)

theorem l1_eq : R.l1 = R.score R.pos - R.score R.neg := by
  unfold l1
  apply HasSum.tsum_eq
  refine ((R.score_sum R.pos).sub (R.score_sum R.neg)).congr_fun ?_
  intro a
  by_cases h : 0 ≤ R.delta a
  · simp [neg,pos,h,abs_of_nonneg]
  · simp [neg,pos,h,abs_of_neg (lt_of_not_ge h)]

theorem total_eq : R.score (fun _ ↦ true) = R.score R.pos + R.score R.neg := by
  apply (R.score_sum _).unique
  refine ((R.score_sum R.pos).add (R.score_sum R.neg)).congr_fun ?_
  intro a
  cases h : R.pos a <;> simp [neg,h]

theorem score_bounds (f : H → Bool) :
    R.score R.neg ≤ R.score f ∧ R.score f ≤ R.score R.pos := by
  constructor
  · refine hasSum_le ?_ (R.score_sum _) (R.score_sum _)
    intro a
    by_cases h : 0 ≤ R.delta a
    · cases hf : f a <;> simp [neg,pos,h]
    · cases hf : f a <;> simp [neg,pos,h,le_of_not_ge h]
  · refine hasSum_le ?_ (R.score_sum _) (R.score_sum _)
    intro a
    by_cases h : 0 ≤ R.delta a
    · cases hf : f a <;> simp [pos,h]
    · cases hf : f a <;> simp [pos,h,le_of_not_ge h]

theorem optimal :
    IsGreatest (Set.range fun f ↦ |R.score f|)
      ((R.l1 + |R.score (fun _ ↦ true)|) / 2) := by
  rw [R.l1_eq,R.total_eq]
  constructor
  · by_cases h : 0 ≤ R.score R.pos + R.score R.neg
    · refine ⟨R.pos,?_⟩
      dsimp only
      rw [abs_of_nonneg h,abs_of_nonneg (show 0 ≤ R.score R.pos by
        linarith [(R.score_bounds R.pos).1])]
      ring
    · refine ⟨R.neg,?_⟩
      dsimp only
      rw [abs_of_neg (lt_of_not_ge h),abs_of_nonpos (show R.score R.neg ≤ 0 by
        linarith [(R.score_bounds R.neg).2])]
      ring
  · rintro _ ⟨f,rfl⟩
    obtain ⟨lo,hi⟩ := R.score_bounds f
    exact abs_le.mpr ⟨by linarith [neg_le_abs (R.score R.pos + R.score R.neg)],
      by linarith [le_abs_self (R.score R.pos + R.score R.neg)]⟩

theorem score_le (f : H → Bool) : |R.score f| ≤ R.l1 := by
  have zero : R.score (fun _ ↦ false) = 0 := by
    simp [score,diff,event]
  obtain ⟨a,b⟩ := R.score_bounds (fun _ ↦ false)
  obtain ⟨c,d⟩ := R.score_bounds f
  rw [R.l1_eq]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem l1_le {ε : ℝ≥0∞} (all : ∀ f, ENNReal.ofReal |R.score f| ≤ ε) :
    ENNReal.ofReal R.l1 ≤ ε + ε := by
  rw [R.l1_eq]
  exact (ENNReal.ofReal_le_ofReal (show R.score R.pos - R.score R.neg ≤
    |R.score R.pos| + |R.score R.neg| by
      linarith [le_abs_self (R.score R.pos),neg_le_abs (R.score R.neg)])).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (all _) (all _)))

end

end PassingLaw

section Prefix

variable {U Ω X R K H : Type} (D : SingleChallenge.Source U Ω X R K)
    (k : ℕ) (w : ℕ → Bool)

theorem trace_guess (G : Game U Ω X R) (x : Ω) (y : R) (l : List (Request U × R))
    (j : ℕ) (s : X) (a : Strategy U R) :
    (trace G k x w y l j s a).2.2 = (G.execute k x w j s a).guess := by
  induction a generalizing l j s with
  | stop => rfl
  | ask r next ih =>
    simp only [trace,Game.execute,Transcript.record,ih]

theorem observe_guess (G : Game U Ω X R) (x : Ω) (A : Game.Player U R) :
    (observe G k x w A).2.2 = (G.run A k w x).guess :=
  trace_guess k w G x _ _ _ _ _

variable {x y : Coins Ω K} {n : ℕ}

theorem replay {A : Game.Player U R} (ok : Game.QueryBound A n) (h : Before n x y) :
    D.game.run A k w x = D.game.run A k w y :=
  (D.run_prefix A k w ⟨h.1,fun i hi ↦ h.2 i (hi.trans_le (ok.challenges D.game k w x))⟩).1

theorem observe_prefix {A : Game.Player U R} (ok : Game.QueryBound A n) (h : Before n x y) :
    observe D.game k x w A = observe D.game k y w A := by
  classical
  let f : Observation U R → Bool := fun t ↦ decide (observe D.game k x w A = t)
  have same := replay D k w (test_bound A f ok) h
  rw [exact_run,exact_run] at same
  have eq := congrArg Transcript.guess same
  change f (observe D.game k x w A) = f (observe D.game k y w A) at eq
  simpa [f] using eq

variable [MeasurableSpace Ω] [MeasurableSpace K] [Countable Ω] [Countable K]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass K]

noncomputable def sourceLaw (μ : Measure (Coins Ω K)) [IsProbabilityMeasure μ] (pad : K)
    (A : Ω → Game.Player U R) (ok : ∀ y, Game.QueryBound (A y) n)
    (view : Ω → Observation U R → H) : PassingLaw (Coins Ω K) H where
  μ := μ
  prob := inferInstance
  pass b x := let t := D.game.run (A x.1) k (fun _ ↦ b) x
              BeePred t.dag k t.log
  seen b x := view x.1 (observe D.game k x (fun _ ↦ b) (A x.1))
  count b := by
    let rest (u : Ω × Position.Prefix K n) : Coins Ω K := (u.1,Position.extend u.2 pad)
    let v := fun x : Coins Ω K ↦ view x.1 (observe D.game k x (fun _ ↦ b) (A x.1))
    apply (Set.countable_range (v ∘ rest)).mono
    rintro _ ⟨x,rfl⟩
    let u := (x.1,Position.restrict n x.2)
    have eq : Before n (rest u) x := ⟨rfl,Position.read_prefix n x.2 pad⟩
    exact ⟨u,congrArg (view x.1) (observe_prefix D k _ (ok x.1) eq)⟩
  meas b f := by
    apply IdealSecret.Past.measurableSet (j := n)
    intro x y h
    simp only [Set.mem_ofPred_eq]
    rw [replay D k _ (ok x.1) h,observe_prefix D k _ (ok x.1) h,h.1]

end Prefix

section Events

variable {Ω H I : ℕ → Type} [∀ z, MeasurableSpace (Ω z)]
    (R : ∀ z : ℕ, ℕ → I z → PassingLaw (Ω z) (H z))

def AllEvents : Prop :=
  ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → ∀ i f, ENNReal.ofReal |(R z k i).score f| ≤ ε z

theorem events_iff_l1 :
    AllEvents R ↔ Together (fun z k i ↦ ENNReal.ofReal (R z k i).l1) := by
  constructor
  · rintro ⟨ε,ne,le⟩
    exact ⟨_,ne.add ne,fun z k hk i ↦ (R z k i).l1_le (le z k hk i)⟩
  · rintro ⟨ε,ne,le⟩
    exact ⟨ε,ne,fun z k hk i f ↦
      (ENNReal.ofReal_le_ofReal ((R z k i).score_le f)).trans (le z k hk i)⟩

end Events

namespace PassingLaw

open Lottery.AddressSampler (rank finite finite_preserving)
open Lottery.Retry (mean mean_const)

variable {Ω H Y : Type} [MeasurableSpace Ω] (R : PassingLaw Ω H)

noncomputable def map (u : H → Y) : PassingLaw Ω Y where
  μ := R.μ
  prob := R.prob
  pass := R.pass
  seen b x := u (R.seen b x)
  count b := by
    apply ((R.count b).image u).mono
    rintro _ ⟨x,rfl⟩
    exact ⟨R.seen b x,⟨x,rfl⟩,rfl⟩
  meas b f := R.meas b (f ∘ u)

theorem map_l1 (u : H → Y) : (R.map u).l1 ≤ R.l1 := by
  obtain ⟨f,hf⟩ := (R.map u).optimal.1
  have hi := R.optimal.2 (Set.mem_range_self (f ∘ u))
  change |R.score (f ∘ u)| = ((R.map u).l1 + |R.score (fun _ ↦ true)|) / 2 at hf
  change |R.score (f ∘ u)| ≤ (R.l1 + |R.score (fun _ ↦ true)|) / 2 at hi
  linarith

variable {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Bits n → PassingLaw Ω H)

noncomputable def mixture : PassingLaw (Bits n × Ω) (Bits n × H) where
  μ := (uniform n).prod μ
  prob := inferInstance
  pass b x := (F x.1).pass b x.2
  seen b x := (x.1,(F x.1).seen b x.2)
  count b := by
    apply (Set.countable_iUnion fun u ↦ ((F u).count b).image (Prod.mk u)).mono
    rintro _ ⟨⟨u,x⟩,rfl⟩
    exact Set.mem_iUnion.mpr ⟨u,_,⟨x,rfl⟩,rfl⟩
  meas b f := FreshTape.sections fun u ↦ (F u).meas b (fun t ↦ f (u,t))

theorem mixture_event (same : ∀ u, (F u).μ = μ) (f : Bits n × H → Bool) (b : Bool) :
    (mixture μ F).event f b =
      mean fun i ↦ (F ((rank n).symm i)).event (fun t ↦ f ((rank n).symm i,t)) b := by
  have mp : MeasurePreserving (rank n).symm (finite (Fin (2^n))) (uniform n) :=
    finite_preserving _
  have eq := mp.prod (MeasurePreserving.id μ)
  have me := (mixture μ F).meas b f
  unfold event
  change ((uniform n).prod μ).real _ = _
  rw [← eq.measureReal_preimage me.nullMeasurableSet,
    Lottery.Retry.Compile.average_prob _ (me.preimage eq.measurable)]
  apply congrArg mean
  funext i
  rw [same]
  rfl

theorem mixture_score (same : ∀ u, (F u).μ = μ) (f : Bits n × H → Bool) :
    (mixture μ F).score f =
      mean fun i ↦ (F ((rank n).symm i)).score (fun t ↦ f ((rank n).symm i,t)) := by
  have eq := funext (mixture_event μ F same f)
  rw [score,eq]
  exact Phase.diff_mean _

theorem mixture_le (same : ∀ u, (F u).μ = μ) {ε : ℝ≥0∞}
    (le : ∀ u f, ENNReal.ofReal |(F u).score f| ≤ ε) (f : Bits n × H → Bool) :
    ENNReal.ofReal |(mixture μ F).score f| ≤ ε := by
  rw [mixture_score μ F same]
  exact avg_bound (by positivity) (fun _ ↦ le _ _)

end PassingLaw

section Protocol

variable {P : ℕ → Suite} {bits m q h : ℕ → ℕ} (S : Setup P bits) (hh : ∀ z, 0 < h z)
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

abbrev MarkedRecord (P : ℕ → Suite) (bits m q : ℕ → ℕ) (z : ℕ) :=
  (Wide.Slot (q z) → (P z).PK) × Record P bits m z

noncomputable def rawLaw (z k : ℕ) (A : Unmarked P bits m q z) :
    PassingLaw (Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) (Record P bits m z) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact sourceLaw (protocol S hh m q z).controller.source k
    (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))) (S.pad z)
    (fun _ ↦ A.val) (fun _ ↦ A.property) (fun _ t ↦ t)

noncomputable def flexLaw (z k : ℕ) (T : Marked P bits m q z) :
    PassingLaw (Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z)))
      (MarkedRecord P bits m q z) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact sourceLaw ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))) k
    (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))) (S.pad z)
    (fun x ↦ T.val (Derived.tags x)) (fun x ↦ T.property (Derived.tags x))
    (fun x t ↦ (Derived.tags x,t))

noncomputable def rawL1 (m q : ℕ → ℕ) (z k : ℕ) (A : Unmarked P bits m q z) : ℝ≥0∞ :=
  ENNReal.ofReal (rawLaw S hh z k A).l1

noncomputable def flexL1 (m q : ℕ → ℕ) (z k : ℕ) (T : Marked P bits m q z) : ℝ≥0∞ :=
  ENNReal.ofReal (flexLaw S hh z k T).l1

theorem raw_guess (z k : ℕ) (A : Unmarked P bits m q z) :
    raw S hh m q z k A =
      ENNReal.ofReal |(rawLaw S hh z k A).score (fun t ↦ t.2.2)| := by
  simp only [raw,rawLaw,sourceLaw,PassingLaw.score,diff,PassingLaw.event,observe_guess]
  rfl

theorem flex_guess (z k : ℕ) (T : Marked P bits m q z) :
    flex S hh m q z k T =
      ENNReal.ofReal |(flexLaw S hh z k T).score (fun t ↦ t.2.2.2)| := by
  simp only [flex,flexLaw,sourceLaw,PassingLaw.score,diff,PassingLaw.event,observe_guess]
  rfl

theorem raw_event (z k : ℕ) (A : Unmarked P bits m q z) (f : Record P bits m z → Bool) :
    ENNReal.ofReal |(rawLaw S hh z k A).score f| =
      raw S hh m q z k ⟨test A.val f,test_bound _ f A.property⟩ := by
  change ENNReal.ofReal |diff (passing (protocol S hh m q z).controller.source.game
    (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))) k
    (fun _ ↦ A.val) (fun _ ↦ f))| = _
  simp only [diff,tested]
  rfl

theorem flex_event (z k : ℕ) (T : Marked P bits m q z) (f : MarkedRecord P bits m q z → Bool) :
    ENNReal.ofReal |(flexLaw S hh z k T).score f| =
      flex S hh m q z k ⟨fun ids ↦ test (T.val ids) (fun t ↦ f (ids,t)),
        fun ids ↦ test_bound _ _ (T.property ids)⟩ := by
  change ENNReal.ofReal |diff (passing ((protocol S hh m q z).derived
    (Derived.transform (S.enc z) (S.decode z))).game
    (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))) k
    (fun ω ↦ T.val (Derived.tags ω.1)) (fun ω t ↦ f (Derived.tags ω.1,t)))| = _
  simp only [diff,tested]
  rfl

theorem raw_events_iff :
    AllEvents (rawLaw (m := m) (q := q) S hh) ↔ Together (raw S hh m q) := by
  constructor
  · rintro ⟨ε,ne,le⟩
    refine ⟨ε,ne,fun z k hk A ↦ ?_⟩
    rw [raw_guess]
    exact le z k hk A _
  · rintro ⟨ε,ne,le⟩
    refine ⟨ε,ne,fun z k hk A f ↦ ?_⟩
    rw [raw_event]
    exact le z k hk _

theorem flex_events_iff :
    AllEvents (flexLaw (m := m) (q := q) S hh) ↔ Together (flex S hh m q) := by
  constructor
  · rintro ⟨ε,ne,le⟩
    refine ⟨ε,ne,fun z k hk T ↦ ?_⟩
    rw [flex_guess]
    exact le z k hk T _
  · rintro ⟨ε,ne,le⟩
    refine ⟨ε,ne,fun z k hk T f ↦ ?_⟩
    rw [flex_event]
    exact le z k hk _

theorem raw_l1_iff :
    Together (rawL1 S hh m q) ↔ Together (raw S hh m q) :=
  (events_iff_l1 (rawLaw (m := m) (q := q) S hh)).symm.trans (raw_events_iff S hh)

theorem flex_l1_iff :
    Together (flexL1 S hh m q) ↔ Together (flex S hh m q) :=
  (events_iff_l1 (flexLaw (m := m) (q := q) S hh)).symm.trans (flex_events_iff S hh)

variable (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

include pm pq room small in
theorem raw_all_iff_l1 :
    RawAll hh S m q ↔ Together (rawL1 S hh m q) :=
  (raw_iff S hh pm pq room small).trans (raw_l1_iff S hh).symm

include pm pq room small in
theorem flex_all_iff_l1 :
    FlexAll hh S m q ↔ Together (flexL1 S hh m q) :=
  (flex_iff S hh pm pq room small).trans (flex_l1_iff S hh).symm

open Levels.Family Levels.Family.Disclosure.Reads Oracle
variable (ok : S.Fast) {reveal : Bool}

include room ok in
theorem static_raw_l1
    (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J)) :
    Together (rawL1 S hh m q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply (raw_l1_iff S hh).mpr
  apply (together_iff _ (fun _ ↦ ⟨fun _ ↦ .stop false,fun _ ↦ trivial⟩)).mpr
  intro A
  rw [← raw_same S hh A]
  exact ByRequest.Static.raw_ki pm pq room ok sec out (PolyBound.const 0) (cheap A)

include room ok in
theorem static_flex_l1
    (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S)) :
    Together (flexL1 S hh m q) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply (flex_l1_iff S hh).mpr
  apply (together_iff _ (fun _ ↦ ⟨fun _ _ ↦ .stop false,fun _ _ ↦ trivial⟩)).mpr
  intro T
  rw [← flex_same S hh T]
  exact ByRequest.Static.flex_ki pm pq room ok sec (PolyBound.const 0) (fast T)

open Select.Meter (Actor)

variable {σ : ℕ → Type} {r : ℕ → ℕ}

noncomputable def rawPrivate (q : ℕ → ℕ) (A : Phase.Private.Original P bits m σ r)
    (z k : ℕ) :=
  PassingLaw.mixture (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z)))
    (fun u : Bits (r z) ↦ rawLaw (q := q) (m := m) S hh z k
      ⟨(Phase.Private.read A z u).value.player (q z+1),
        (Phase.Private.read A z u).value.queryBound _⟩)

noncomputable def flexPrivate (T : Phase.Private.Tagged P bits m q σ r) (z k : ℕ) :=
  PassingLaw.mixture (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z)))
    (fun u : Bits (r z) ↦ flexLaw (q := q) (m := m) S hh z k
      ⟨Actor.select (Phase.Private.read T z u).value,
        Actor.select_queries (Phase.Private.read T z u).value⟩)

theorem raw_private_eq (q : ℕ → ℕ) (A : Phase.Private.Original P bits m σ r)
    (z k : ℕ) (b : Bool) (x : Phase.Private.Sample P bits m q h r z) :
    let t := (rawGame S hh m q r z).run (rawActor A q z) k (fun _ ↦ b) x
    (rawPrivate S hh q A z k).μ = distribution S m q h r z ∧
      ((rawPrivate S hh q A z k).pass b x ↔ BeePred t.dag k t.log) ∧
      ((rawPrivate S hh q A z k).seen b x).2.2.2 = t.guess := by
  simp only [rawGame,rawActor,Phase.Private.run]
  exact ⟨rfl,Iff.rfl,observe_guess _ _ _ _ _⟩

theorem flex_private_eq (T : Phase.Private.Tagged P bits m q σ r)
    (z k : ℕ) (b : Bool) (x : Phase.Private.Sample P bits m q h r z) :
    let t := (flexGame S hh m q r z).run (flexActor T z) k (fun _ ↦ b) x
    (flexPrivate S hh T z k).μ = distribution S m q h r z ∧
      ((flexPrivate S hh T z k).pass b x ↔ BeePred t.dag k t.log) ∧
      ((flexPrivate S hh T z k).seen b x).2.2.2.2 = t.guess := by
  simp only [flexGame,flexActor,Phase.Private.run,SingleChallenge.Source.compiled_run]
  exact ⟨rfl,Iff.rfl,observe_guess _ _ _ _ _⟩

theorem raw_private_bound (sec : Together (rawL1 S hh m q)) :
    ∃ ε, Negligible ε ∧ ∀ {τ : ℕ → Type} {t : ℕ → ℕ}
      (A : Phase.Private.Original P bits m τ t) (z k : ℕ), 1 ≤ k →
        (∀ f, ENNReal.ofReal |(rawPrivate S hh q A z k).score f| ≤ ε z) ∧
        ENNReal.ofReal (rawPrivate S hh q A z k).l1 ≤ ε z + ε z := by
  obtain ⟨ε,ne,le⟩ := (events_iff_l1 (rawLaw (m := m) (q := q) S hh)).mpr sec
  refine ⟨ε,ne,?_⟩
  intro τ t A z k hk
  have bound (f) : ENNReal.ofReal |(rawPrivate S hh q A z k).score f| ≤ ε z := by
    unfold rawPrivate
    refine PassingLaw.mixture_le _ _ ?_ ?_ f
    · exact fun _ ↦ rfl
    · exact fun _ _ ↦ le z k hk _ _
  exact ⟨bound,(rawPrivate S hh q A z k).l1_le bound⟩

theorem flex_private_bound (sec : Together (flexL1 S hh m q)) :
    ∃ ε, Negligible ε ∧ ∀ {τ : ℕ → Type} {t : ℕ → ℕ}
      (T : Phase.Private.Tagged P bits m q τ t) (z k : ℕ), 1 ≤ k →
        (∀ f, ENNReal.ofReal |(flexPrivate S hh T z k).score f| ≤ ε z) ∧
        ENNReal.ofReal (flexPrivate S hh T z k).l1 ≤ ε z + ε z := by
  obtain ⟨ε,ne,le⟩ := (events_iff_l1 (flexLaw (m := m) (q := q) S hh)).mpr sec
  refine ⟨ε,ne,?_⟩
  intro τ t T z k hk
  have bound (f) : ENNReal.ofReal |(flexPrivate S hh T z k).score f| ≤ ε z := by
    unfold flexPrivate
    refine PassingLaw.mixture_le _ _ ?_ ?_ f
    · exact fun _ ↦ rfl
    · exact fun _ _ ↦ le z k hk _ _
  exact ⟨bound,(flexPrivate S hh T z k).l1_le bound⟩

include room ok in

theorem static_raw_program
    (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J)) :
    ∃ ε, Negligible ε ∧ ∀ (W : Wire P) (r : ℕ → ℕ) (a : Machine.Program) (z k : ℕ), 1 ≤ k →
      let R := rawPrivate S hh q (Machine.raw a (channel S W m) r) z k
      (∀ f, ENNReal.ofReal |R.score f| ≤ ε z) ∧ ENNReal.ofReal R.l1 ≤ ε z + ε z := by
  obtain ⟨ε,ne,le⟩ := raw_private_bound S hh (static_raw_l1 S hh pm pq room ok sec out)
  exact ⟨ε,ne,fun W r a z k hk ↦ le (Machine.raw a (channel S W m) r) z k hk⟩

include room ok in

theorem static_flex_program
    (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S)) :
    ∃ ε, Negligible ε ∧ ∀ (W : Wire P) (r : ℕ → ℕ) (a : Machine.Program) (z k : ℕ), 1 ≤ k →
      let R := flexPrivate S hh (Machine.tagged a (channel S W m) W q r) z k
      (∀ f, ENNReal.ofReal |R.score f| ≤ ε z) ∧ ENNReal.ofReal R.l1 ≤ ε z + ε z := by
  obtain ⟨ε,ne,le⟩ := flex_private_bound S hh (static_flex_l1 S hh pm pq room ok sec)
  exact ⟨ε,ne,fun W r a z k hk ↦ le (Machine.tagged a (channel S W m) W q r) z k hk⟩

end Protocol

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.TickTree
