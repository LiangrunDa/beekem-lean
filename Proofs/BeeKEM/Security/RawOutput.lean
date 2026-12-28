module

public import Proofs.BeeKEM.Security.RawPath
public import Proofs.BeeKEM.Security.PoolRefresh
public import Proofs.BeeKEM.Security.WavePoolOutput

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch

abbrev Side (P : Suite) (W : Type) (n h N : Nat) :=
  Sample P W n h N × Pool.Extra P N

variable {P : Suite} {W : Type} {n h N : Nat}

def plug (i : Fin h) (x : Sample P W n h N) (a : Pool.Local P N) (r : Bits n) :
    Sample P W n h N :=
  (((x.1.1.1, Function.update x.1.1.2 i a), x.1.2), Function.update x.2 i r)

def reseed (i : Fin h) (u : Root.Seed P n × Side P W n h N) : Sample P W n h N :=
  plug i u.2.1 (u.1.1.2, u.2.2) u.1.2

namespace Delivery

variable (D : Delivery P W n h N) (i : Fin h)

def publicTest : Wave.PublicProgram P n (Side P W n h N) :=
  fun y s ↦
    let x := s.1
    let fake := plug i x ((y.2.1, D.fill), s.2) y.2.2
    D.observe x.1.2 x.1.1.1.2 (D.versions h fake)
      (Function.update (D.values i.val (hide x)) i y.2.2)

theorem filled (x : Sample P W n h N) (pk : P.PK) (sk : P.SK)
    (extra : Pool.Extra P N) (r z : Bits n) :
    D.versions h (plug i x ((pk, sk), extra) r) =
      D.versions h (plug i x ((pk, D.fill), extra) z) := by
  have sim : Pool.sim (plug i x ((pk, sk), extra) r).1 =
      Pool.sim (plug i x ((pk, D.fill), extra) z).1 := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    funext j
    by_cases e : j = i
    · simp [Pool.sim, plug, e]
    · simp only [Pool.sim, plug, Function.update_of_ne e]
  rw [versions, versions, Pool.finishFrames_eq, Pool.finishFrames_eq, sim]
  rfl

theorem candidate (b : Bool) (u : Root.Seed P n × Side P W n h N) :
    D.values (if b then i.val else i.val+1) (hide (reseed i u)) =
      Function.update (D.values i.val (hide u.2.1)) i (Root.candidate D.encode b u.1) := by
  funext j
  by_cases eq : j = i
  · subst j
    cases b <;> simp [values, hide, reseed, plug, Root.candidate]
  · rw [Function.update_of_ne eq]
    cases b
    · rw [D.off i _ j eq]
      simp only [Bool.false_eq_true, ↓reduceIte, values, hide, reseed, plug,
        Function.update_of_ne eq]
    · simp only [↓reduceIte, values, hide, reseed, plug, Function.update_of_ne eq]

theorem public_run (b : Bool) (u : Root.Seed P n × Side P W n h N) :
    D.publicTest i (Root.display D.encode b u.1) u.2 =
      D.phase h (if b then i.val else i.val+1) (reseed i u) := by
  rw [phase, D.candidate, reseed, D.filled i _ _ _ _ _ (Root.candidate D.encode b u.1)]
  rfl

end Delivery

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def side (n h N : Nat) : Measure (Side P W n h N) :=
  (samples S n h N).prod (Pool.extras (P := P) S.keys S.coins N)

instance (n h N : Nat) : IsProbabilityMeasure (side S n h N) := by
  unfold side
  infer_instance

theorem plug_preserving (n N : Nat) (i : Fin h) :
    MeasurePreserving (fun x : Sample P W n h N × Pool.Local P N × Bits n ↦
        plug i x.1 x.2.1 x.2.2)
      ((samples S n h N).prod ((Pool.localLaw S N).prod (uniform n))) (samples S n h N) := by
  have pts := FiniteRefresh.refresh_preserving (fun _ : Fin h ↦ Pool.localLaw S N)
    ((S.root.prod (uniform n)).prod S.side) i
  have left := (pts.prod (MeasurePreserving.id (Pool.pool S N))).comp
    (Path.Sources.exchange (Pool.own S n h N) (Pool.pool S N) (Pool.localLaw S N))
  have right := FiniteRefresh.preserving (fun _ : Fin h ↦ uniform n) i
  exact (left.prod right).comp (Pool.regroup (Pool.samples S n h N)
    (Measure.pi fun _ : Fin h ↦ uniform n) (Pool.localLaw S N) (uniform n))

theorem reseed_preserving (n N : Nat)
    (root : S.root = (S.pairs.map Prod.fst).prod S.pairs) (i : Fin h) :
    MeasurePreserving (reseed i) ((S.root.prod (uniform n)).prod (side S n h N))
      (samples S n h N) := by
  let coins := Pool.extras (P := P) S.keys S.coins N
  let μ := samples S n h N
  let ν := S.root.prod (uniform n)
  have key : MeasurePreserving Prod.snd S.root S.pairs := by
    rw [root]
    exact measurePreserving_snd
  have swap := (measurePreserving_prodAssoc μ ν coins).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id coins)).comp
      ((measurePreserving_prodAssoc ν μ coins).symm _))
  have strip := (Path.Sources.exchange S.pairs (uniform n) coins).comp
    ((key.prod (MeasurePreserving.id (uniform n))).prod (MeasurePreserving.id coins))
  exact (plug_preserving S n N i).comp (((MeasurePreserving.id μ).prod strip).comp swap)

namespace Delivery

variable (D : Delivery P W n h N)
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem public_eq (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (i : Fin h) (b : Bool) :
    Wave.outputGame S.root D.encode (side S n h N) (D.publicTest i) b =
      D.rate S h (if b then i.val else i.val+1) := by
  have mp : MeasurePreserving (Root.display D.encode b) (S.root.prod (uniform n))
      (Root.outputLaw S.root D.encode b) := ⟨measurable_of_countable _, rfl⟩
  let A := {x : Root.Output P n × Side P W n h N | D.publicTest i x.1 x.2 = true}
  let B := {x | D.phase h (if b then i.val else i.val+1) x = true}
  have pre : Prod.map (Root.display D.encode b) id ⁻¹' A = reseed i ⁻¹' B := by
    ext u
    exact iff_of_eq (congrArg (· = true) (D.public_run i b u))
  have pass := (mp.prod (MeasurePreserving.id (side S n h N))).measureReal_preimage
    (Set.to_countable A).measurableSet.nullMeasurableSet
  rw [pre] at pass
  exact pass.symm.trans ((reseed_preserving S n N root i).measureReal_preimage
    (Set.to_countable B).measurableSet.nullMeasurableSet)

theorem signed_step (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (align : D.Aligned) (i : Fin h) :
    D.prob S i.val - D.prob S (i.val+1) =
      diff (hkr (tapes S n h N) (D.nike i)) + diff (cpa (tapes S n h N) (D.se i)) +
      diff (Wave.outputGame S.root D.encode (side S n h N) (D.publicTest i)) := by
  rw [← D.signed_path S i, diff, D.public_eq S root, D.public_eq S root]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← D.isolate S align]
  ring

end Delivery

end Proofs.BeeKEM.Security.Raw
