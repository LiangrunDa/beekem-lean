module

public import Proofs.BeeKEM.Security.CommonVisibleTests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Adaptive.Prefix.Auto (OriginalGames DerivedGames)

section Event

variable (C : TagCatalogs P m q h L) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Uncovered : Exceptions P m q h :=
  fun z k ↦ {x | ∃ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
      (fun _ ↦ false) (x,y))
    Game.Accept k true t ∧ ¬ ∃ r,
      ValidMask (all (m z)) k t ((C z k (Derived.tags x)).rules r |>.run (table x))}

def Covered : Prop :=
  UniformSmall fun z k ↦ draws (S z) (m z) (q z) (h z) (Uncovered C hh K e f A z k)

end Event

variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
include v pm pq ph pl fixed small room

theorem raw_main {A : Actors P bits m} (C : PlainCatalogs P m q h L)
    (limit : ∀ z, Game.QueryBound (A z) (q z+1))
    (ok : Covered (fun z k _ ↦ C z k) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))
    (G : OriginalGames m q h L S e) (fit : G.Runs (rawTests C hh e fill pad A)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A ∧
      UniformSmall (Growth.rawExcess m q h hh K e S A) := by
  let B : Derived.Actors P bits m q := fun z _ ↦ A z
  have rare : Rare rawRoutes (branches C) hh K e S (fun _ ↦ Data.unchanged) B := by
    apply UniformSmall.mono ok
    intro z k _
    apply measure_mono
    rintro x ⟨y,hit,miss⟩
    refine ⟨y,hit,fun yes ↦ Bool.false_ne_true (miss.symm.trans ?_)⟩
    exact (((C z k).menu (table x)).chosen_iff k (all (m z)) _).mpr yes
  have sol := raw_one (hh := hh) (fill := fill) (pad := pad) (pick := pickRaw C)
    v pm pq ph pl (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ (one_mul _).symm) fixed small room
    limit (raw_valid C S B) (fun z k _ ↦ raw_choices _ _ _ ((C z k).raw_order k) (K z)) G fit
  have ki := sol.1.iff_small.mpr (residual_small _ _ _ _ _ _ _ _ rare)
  exact ⟨ki, sol.2, Growth.raw_score ⟨ki,sol.2⟩⟩

theorem flex_main {A : Derived.Actors P bits m q} (C : TagCatalogs P m q h L)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (limit : ∀ z t, Game.QueryBound (A z t) (q z+1))
    (ok : Covered C hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)
    (G : DerivedGames m q h S enc) (fit : G.Runs (flexTests C hh enc fill pad A)) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S A enc decode) := by
  have rare : Rare flexRoutes (variants C) hh K e S
      (fun z ↦ Derived.transform (enc z) (decode z)) A := by
    apply UniformSmall.mono ok
    intro z k _
    apply measure_mono
    rintro x ⟨y,hit,miss⟩
    refine ⟨y,hit,fun yes ↦ Bool.false_ne_true (miss.symm.trans ?_)⟩
    exact (((C z k (Derived.tags x)).menu (table x)).chosen_iff k (all (m z)) _).mpr yes
  have sol := flex_one (hh := hh) (fill := fill) (pad := pad) (pick := pickFlex C)
    v pm pq ph pl (fun _ ↦ Nat.zero_lt_one) (fun _ ↦ (one_mul _).symm) fixed small room
    parse limit (flex_valid C S A)
    (fun z k _ ↦ flex_choices _ _ _ (Catalog.flex_order (C z k) k) (K z)) G fit
  have ki := sol.1.iff_small.mpr (residual_small _ _ _ _ _ _ _ _ rare)
  exact ⟨ki, sol.2, Growth.flex_score ⟨ki,sol.2⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible
