module

public import Proofs.BeeKEM.PPT.Frontier.IntakeTotal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups)
open Live.Wide.Select.Levels.Online
open Adaptive (Listing)
open Notice (branch transform subtract_missed)

section

variable {P : Suite} {m n q h : Nat} {I : Type}
    (f : Selector P m q I)
    (hh : 0 < h) (k : Nat) (i : Wide.Slot q) (A : Derived.Tagged P n m q)
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit)
    {L : Nat} (G : I → Listing m q L) (K : Keys P) (e : P.SK ↪ Bits n)
    (F : Transform (Draw P m q h) n)

theorem difference (lim : ∀ tags, Game.QueryBound (A tags) (q+1))
    (room : Nat.clog 2 (q+2) < h) (sound : ∀ d, (G d).Sound k i)
    (C : I → Transcript (User m) → Prop)
    (ok : ∀ d t, Levels.Replay.RealLog q hh k t → Screen.Accept k i.val t →
      (C d t ↔ (G d).covered hh k i t)) :
    ENNReal.ofReal |diff (Adaptive.axisRate hh K e F k A i S
      (fun x t ↦ Screen.Accept k i.val t ∧ C (f (Derived.tags x) (initial x)) t)) -
      diff (axis f hh k i A S G K e F)| ≤
      Levels.Registration.active n (Groups.repeats S m q h) +
      Levels.Registration.active n (Groups.repeats S m q h) := by
  unfold axis
  apply Listing.rate_error
  intro b w inj
  let d := f (Derived.tags w.1) (initial w.1)
  obtain ⟨y,view,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) F k
    (A (Derived.tags w.1)) w.1 (ReadTree.cut (FlexEnd.At.cut i b) w.2)
  have same : Groups.outcome hh K e F k A i b w = Groups.transcript hh K e F k A w.1 y := view
  rw [same]
  have real : Levels.Replay.RealLog q hh k (Groups.transcript hh K e F k A w.1 y) :=
    .mk K e F w.1 y (fun _ ↦ false) (A (Derived.tags w.1)) (lim _) room inj
  refine Iff.trans ?_ ((G d).event_iff hh k i K e F w.1 inj y (fun _ ↦ false)
    (A (Derived.tags w.1)) (lim _) room (sound d)).symm
  refine ⟨fun hit ↦ (ok d _ real hit.1).mp hit.2,fun covered ↦ ?_⟩
  obtain ⟨r,test,_⟩ := id covered
  have hit := sound d r _ test
  exact ⟨hit,(ok d _ real hit).mpr covered⟩

end

open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Phase.Private (fix flexPlayer totalFlex)
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Lottery.Retry (mean)
open Select.Meter (Actor)
open Residual (magnitude Amount)
open Levels.Family (cut)

variable {P : Nat → Suite} {bits m q r s L : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {Y : Signal P m q r s}
    {G : Moving.Plans m q L (Extra.width r s)}
    {T : Phase.Private.Tagged P bits m q σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

def admits (Y : Signal P m q r s) (G : Moving.Plans m q L (Extra.width r s))
    (z k : Nat) (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z))
    (ids : Wide.Slot (q z) → (P z).PK) (pk : User (m z) → (P z).PK) :
    Transcript (User (m z)) → Prop :=
  Moving.available G z k (Extra.join r s z (a,Y z k a i ids pk)) i

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable def accepted (S : Setup P bits) (Y : Signal P m q r s)
    (G : Moving.Plans m q L (Extra.width r s))
    (U : Nat → Phase.Private.Tagged P bits m q σ r) : Amount :=
  fun z k ↦ mean fun a ↦ ∑ i : Wide.Slot (q z), diff
    (Adaptive.axisRate (pos z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer (U (clipped q z k)) a.val z) i (S.S z)
      (fun x t ↦ Screen.Accept k i.val t ∧ admits Y G z k a i (Derived.tags x) (initial x) t))

noncomputable def missed (S : Setup P bits) (Y : Signal P m q r s)
    (G : Moving.Plans m q L (Extra.width r s))
    (U : Nat → Phase.Private.Tagged P bits m q σ r) : Amount :=
  fun z k ↦ mean fun a ↦ ∑ i : Wide.Slot (q z), diff
    (Adaptive.axisRate (pos z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer (U (clipped q z k)) a.val z) i (S.S z)
      (fun x t ↦ Screen.Accept k i.val t ∧ ¬admits Y G z k a i (Derived.tags x) (initial x) t))

def Covered (S : Setup P bits) (Y : Signal P m q r s)
    (G : Moving.Plans m q L (Extra.width r s)) (T : Phase.Private.Tagged P bits m q σ r) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z + 2 → ∀ (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z)),
  ∀ᵐ x ∂draws (S.S z) (m z) (q z) (Varying.height q z), ∀ y,
    let t := Groups.transcript (Varying.positive q z) (S.K z) (S.e z) (transform S m q z) k
      (flexPlayer T a.val z) x y
    Screen.Accept k i.val t → admits Y G z k a i (Derived.tags x) (initial x) t

theorem Covered.zero (ok : Covered S Y G T) :
    ∀ z k, 1 ≤ k → cut q (missed S Y G (fun _ ↦ T)) z k = 0 := by
  intro z k hp
  let j := clipped q z k
  simp only [cut,missed,mean]
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero fun a _ ↦
    Finset.sum_eq_zero fun i _ ↦ ?_))
  have clear := ok z j (clipped_pos q z hp) (clipped_le q z k) a i
  let A := flexPlayer T a.val z
  let F := transform S m q z
  have zero (u : Bool) :
      Adaptive.axisRate (pos z) (S.K z) (S.e z) F j A i (S.S z)
        (fun x t ↦ Screen.Accept j i.val t ∧ ¬admits Y G z j a i (Derived.tags x) (initial x) t) u = 0 := by
    have fst : MeasurePreserving Prod.fst
        (law (draws (S.S z) (m z) (q z) (H z)) (uniform (bits z)))
        (draws (S.S z) (m z) (q z) (H z)) := measurePreserving_fst
    rw [Adaptive.axisRate, measureReal_def]
    refine Eq.trans (congrArg ENNReal.toReal (measure_eq_zero_iff_ae_notMem.mpr ?_))
      ENNReal.toReal_zero
    refine (fst.quasiMeasurePreserving.ae clear).mono ?_
    rintro ⟨x,y⟩ good hit
    obtain ⟨v,eq,_⟩ := Screen.simulate (fun _ ↦ true)
      (generate (m z) (q z) (H z) (pos z) (S.K z) (S.e z)) F j (A (Derived.tags x)) x
      (ReadTree.cut (FlexEnd.At.cut i u) y)
    have view : Groups.outcome (pos z) (S.K z) (S.e z) F j A i u (x,y) =
        Groups.transcript (pos z) (S.K z) (S.e z) F j A x v := eq
    exact hit.2 (view.symm ▸ good v (view ▸ hit.1))
  rw [diff,zero,zero,sub_zero]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem compare (p : Inputs S W m q r) (hk : HKR S W) :
    Residual.Close (cut q (accepted S Y G U)) (cut q (earned S Y (Moving.auto G) U)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have pq := bounded p.size.queries
  have pm := bounded p.size.members
  have low := (Records.active_sparse p hk).repeats pm pq (Varying.poly_height pq)
  refine ((low.add low).mul_poly (pq.add (PolyBound.const 1))).mono fun z k hk ↦ ?_
  apply Records.mean_bound (Phase.Private.positive r z)
  intro a i
  let j := clipped q z k
  have hp := clipped_pos q z hk
  have hc := clipped_le q z k
  exact difference (Y z j a i) (pos z) j i (flexPlayer (U (clipped q z j)) a.val z) (S.S z)
    (branch (Moving.auto G) z j a i) (S.K z) (S.e z) (transform S m q z)
    (Actor.tagged_limit (fix (U (clipped q z j)) a.val) z) (Nat.lt_succ_self _)
    (fun d ↦ (Moving.auto_sound G z j hp hc (Extra.join r s z (a,d)) i).1)
    (fun d ↦ Moving.available G z j (Extra.join r s z (a,d)) i)
    (fun d ↦ Moving.auto_iff G z j (Extra.join r s z (a,d)) i)

open Phase.Learning.BatchFit.Prune.Filtered (mean_subtract)

theorem total_diff (S : Setup P bits) (Y : Signal P m q r s)
    (G : Moving.Plans m q L (Extra.width r s)) (U : Nat → Phase.Private.Tagged P bits m q σ r)
    (z k : Nat) :
    Moving.overall (r := r) S (transform S m q) (fun t j a ↦ flexPlayer (U j) a.val t) z k -
      missed S Y G U z k = accepted S Y G U z k := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  let d := generate (m z) (q z) (H z) (pos z) (S.K z) (S.e z)
  let X := U (clipped q z k)
  unfold Moving.overall missed accepted
  rw [mean_subtract]
  apply congrArg mean
  funext a
  let A := flexPlayer X a.val z
  have eq := Screen.sum d (transform S m q z) (fun x ↦ A (Derived.tags x)) k
    (draws (S.S z) (m z) (q z) (H z)) (fun _ ↦ Actor.tagged_limit (fix X a.val) z _)
  erw [eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let minus := subtract_missed (pos z) k i (S.K z) (S.e z) (transform S m q z) A (S.S z)
    (fun x ↦ admits Y G z k a i (Derived.tags x) (initial x))
  rw [diff, diff, diff, sub_sub_sub_comm]
  exact congrArg₂ (· - ·) (minus true) (minus false)

theorem close (p : Inputs S W m q r) (hk : HKR S W)
    (ok : UniformSmall (magnitude (cut q (earned S Y (Moving.auto G) U)))) :
    Residual.Close (fun z k ↦ totalFlex pos S (U (clipped q z k)) z k)
      (cut q (missed S Y G U)) := by
  rw [← Moving.flex_total S U]
  have eq : (fun z k ↦ cut q (Moving.overall (r := r) S (transform S m q)
      (fun t j a ↦ flexPlayer (U j) a.val t)) z k - cut q (missed S Y G U) z k) =
      cut q (accepted S Y G U) :=
    funext fun z ↦ funext fun k ↦ total_diff S Y G U z (clipped q z k)
  exact Eq.mpr (congrArg (fun x ↦ UniformSmall (magnitude x)) eq) ((compare p hk).transfer ok)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Intake
