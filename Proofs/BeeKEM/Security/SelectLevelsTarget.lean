module

public import Proofs.BeeKEM.Security.SelectLevelsStart
public import Proofs.BeeKEM.Security.SelectLevelsEnd
public import Proofs.BeeKEM.Security.SelectLevelsProfileReal
public import Proofs.BeeKEM.Security.GeneralWalletReady
public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single
variable {L : Nat}

section Target

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (B : Ω → Player P n m) (k : Nat) [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : Target.Choice m q}

omit [Countable Ω] [MeasurableSingletonClass Ω] [IsProbabilityMeasure μ] in
theorem off_target (before : ∀ x, Target.Before d (B x)) {j : Slot q}
    (ne : j ≠ d.2.2.1) (b : Bool) : Screen.slice D f B k μ j.val b = 0 := by
  let c := if b then j.val else j.val+1
  have empty : Position.stage (D.derivedView f B k) (Screen.Accept k j.val) c = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x, tape⟩ hit
    obtain ⟨y, view, _⟩ := Screen.simulate (fun _ ↦ true) D f k (B x) x (ReadTree.cut c tape)
    change Screen.Accept k j.val (Screen.view D f k (B x) x (ReadTree.cut c tape)) at hit
    rw [view] at hit
    obtain ⟨u, a, ask⟩ := hit.2.1
    exact ne (Fin.ext (Nat.succ.inj
      (((before x).run D f k (x,y) (fun _ ↦ false)).index ask).2.2))
  unfold Screen.slice
  rw [empty, measureReal_empty]

theorem target_sum (part : Partition m q L) (limit : ∀ x, Game.QueryBound (B x) (q+1))
    (before : ∀ x, Target.Before d (B x)) :
    diff (fun b ↦ (law μ (uniform n)).real (D.derivedEvent f B k b)) =
      ∑ r, diff (slice D f B k μ part d.2.2.1 r) := by
  rw [Screen.sum D f B k μ limit, Finset.sum_eq_single d.2.2.1]
  · rw [diff, slice_sum D f B k μ part d.2.2.1 true, slice_sum D f B k μ part d.2.2.1 false,
      ← Finset.sum_sub_distrib]
    rfl
  · intro j _ ne
    rw [diff, off_target D f B k μ before ne, off_target D f B k μ before ne, sub_zero]
  · simp

end Target

structure Groups (m q L : Nat) where
  part : Partition m q L
  profile : Fin L → Profile m q

variable (G : Groups m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

def Groups.Covers : Prop :=
  (∀ r, h ≤ (G.profile r).keep i) ∧
    ∀ᵐ x ∂draws S m q h, ∀ y,
      let D := generate m q h hh K e
      let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
      Screen.Accept k i.val t →
        (Evidence.observe k t (HeaderLog.equalities (table x))).Valid (G.profile (G.part i t))

variable {G hh K e f k A i S} (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h)

include limit room in
theorem Groups.Covers.scope (cover : G.Covers hh K e f k A i S) (r : Fin L) :
    Scope (G.profile r) (judge G.part k i r) hh k A S K e f := by
  refine cover.2.mono fun x good y score ↦ ?_
  obtain ⟨hit, eq⟩ := (judge_iff _ _ _ _ _).mp score
  have ok := good y hit
  rw [eq] at ok
  have lim := limit (Derived.tags x)
  obtain ⟨src, free⟩ := (Evidence.actual_valid hh K e f k x y (fun _ ↦ false) _ lim room
    (HeaderLog.equalities_faithful (table x))).mp ok
  exact ⟨src.passed (allocated_derived hh K e f k x y _ _ lim room),
    listed_of_wallet _ hh K e f k x y _ _ lim free⟩

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (d : Target.Choice m q)
    (before : ∀ tags, Target.Before d (A tags))

include limit room v in
theorem slice_eq (go : Matches g e f) (cover : G.Covers hh K e f k A i S)
    (r : Fin L) (b : Bool) :
    let D := generate m q h hh K e
    slice D f (fun x ↦ A (Derived.tags x)) k (draws S m q h) G.part i r b =
      prob (G.profile r) (judge G.part k i r) hh g fill k A pad i b S 0 := by
  intro D
  have pos : ∀ t, judge G.part k i r t = true → t.guess = true :=
    fun t ht ↦ ((judge_iff _ _ _ _ t).mp ht).1.1.2
  have eq := start fill pad i go limit room pos v (cover.scope limit room r) b
  simpa only [judge_iff, FlexEnd.At.cut, slice, D] using eq

variable (G) (enc : P.DK → Bits n) (decode : Bits n → P.SK)

noncomputable def Groups.flexSum (hh : 0 < h) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (i : Slot q) (enc : P.DK → Bits n)
    (S : Sources P Unit) : ℝ :=
  ∑ r, ∑ a : Fin (i.val+1), diff (fun b ↦
    flexDelta (G.profile r) (judge G.part k i r) hh fill k A pad i (Fin.castLE i.isLt a) b enc S)

include limit room v before in
theorem flex_target (parse : Function.LeftInverse decode e)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (cover : G.Covers hh K e (Derived.transform enc decode) k A d.2.2.1 S) :
    diff (Derived.rate hh K e enc decode S A k) =
      G.flexSum hh fill k A pad d.2.2.1 enc S := by
  let D := generate m q h hh K e
  refine (target_sum D (Derived.transform enc decode) (fun x ↦ A (Derived.tags x)) k
    (draws S m q h) G.part (fun _ ↦ limit _) (fun _ ↦ before _)).trans ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [show slice D (Derived.transform enc decode) (fun x ↦ A (Derived.tags x)) k
      (draws S m q h) G.part d.2.2.1 r = _ from funext
        (slice_eq limit room (derived enc) fill pad v (derived_matches enc parse) cover r)]
  exact flex_pair _ _ hh fill k A pad _ S enc v independent uniformKey (cover.1 r) limit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
