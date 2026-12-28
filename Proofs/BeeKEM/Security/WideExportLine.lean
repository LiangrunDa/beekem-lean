module

public import Proofs.BeeKEM.Security.WideExportWhole

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable (hh : 0 < h) (e : P.SK ↪ Bits n) (fill : P.SK) (k : Nat) (A : Tagged P n m q)
    (enc : P.DK → Bits n)

def rowTest (decode : Bits n → P.SK) :
    Linear.Cells P (Side P n m q h) n h (count m q h) (q+1) :=
  fun j b ↦ {
    encode := e
    fill := fill
    observe := fun pool side aux _ vs z ↦
      let t := Function.update (tags side.1.1) j aux
      let vals := Function.update (output enc side.1.1) j (enc (P.share aux (decode z)))
      total k (A t) (render hh fill j pool side.1.1 vs) side.1.2 (e fill) vals b }

variable {decode : Bits n → P.SK} (parse : Function.LeftInverse decode e)

include parse

theorem row_run (K : Keys P) (j : Slot q) (b : Bool) (x : Sample P n m q h) (s c : Nat)
    (range : j.val ≤ s ∧ s ≤ j.val+1) (now : c = if j.val < s then h else 0) :
    (rowTest hh e fill k A enc decode j b).run c true x =
      full hh e fill k A enc s b (scene K j false x) := by
  change total k (A (Function.update (tags x.1.1.2.1.1) j x.1.1.1.1.1))
    (render hh fill j x.2 x.1.1.2.1.1 (given fill x c)) x.1.1.2.1.2 (e fill)
    (Function.update (output enc x.1.1.2.1.1) j
      (enc (P.share x.1.1.1.1.1 (decode (e x.1.1.1.1.2.2))))) b = _
  rw [render_eq hh K fill j x s c range now, tags_eq K, parse, updated_eq enc K]
  rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem row_step {S : Sources P Unit} {K : Keys P} (v : Two.Consistent S K)
    (j : Slot q) (b : Bool) :
    prob hh e fill k A enc S j.val b =
        (rowTest hh e fill k A enc decode j b).prob (source S n m q h) 0 true ∧
    prob hh e fill k A enc S (j.val+1) b =
        (rowTest hh e fill k A enc decode j b).prob (source S n m q h) h true := by
  have each (s c : Nat) (range : j.val ≤ s ∧ s ≤ j.val+1)
      (now : c = if j.val < s then h else 0) :
      prob hh e fill k A enc S s b =
        (rowTest hh e fill k A enc decode j b).prob (source S n m q h) c true := by
    let E := {w : Side P n m q h | full hh e fill k A enc s b w = true}
    have pre : {x | (rowTest hh e fill k A enc decode j b).run c true x = true} =
        scene K j false ⁻¹' E := by
      ext x
      exact iff_of_eq (congrArg (· = true) (row_run hh e fill k A enc parse K j b x s c range now))
    rw [Batch.Pool.Delivery.prob, pre]
    exact ((scene_preserving S v n m h j false).measureReal_preimage
      (Set.to_countable E).measurableSet.nullMeasurableSet).symm
  exact ⟨each _ _ (by omega) (by simp), each _ _ (by omega) (by simp)⟩

end Proofs.BeeKEM.Security.Live.Wide.Derived
