module

public import Proofs.BeeKEM.Security.CommonPack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {n m q h k L M : Nat}

def transcript (R : Mask m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n) (j : Slot q) (b : Bool)
    (v : Input P n m q h) : Transcript (User m) :=
  let x := v.side.1.1.1
  let src := render R hh fill j v.pool x v.frames
  let tab := rebuild R j x v.pool v.frames
  let grid := blend g R x v.side.2 j v.keys
  let T := tree ⟨R,fun _ ↦ false⟩ hh fill k pad tab (book R x) src (A v.tags) grid
  T.eval (ReadTree.cut (cut q b) (Position.extend v.side.1.1.2 pad))

variable (J : Design m q k L M) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    (A : Derived.Tagged P n m q) (pad : Bits n)
    (j : Slot q) (b : Bool) (r : Fin L) (v : Input P n m q h)

theorem observe_eq (F : Component m q) :
    observe F hh g fill k pad j b v.pool v.side (A v.tags) v.frames v.keys =
      F.test (transcript F.mask hh g fill k A pad j b v) := rfl

theorem active_eq :
    active J hh g fill A pad j b r v =
      ((J.mask r).row j && (cell J r).test
        (transcript (J.mask r) hh g fill k A pad j b v)) := rfl

theorem active_iff :
    active J hh g fill A pad j b r v = true ↔
      let t := transcript (J.mask r) hh g fill k A pad j b v
      (J.mask r).row j = true ∧ Game.Accept k true t ∧ J.ok t = true ∧ J.choose t r = true := by
  rw [active_eq,Bool.and_eq_true]
  exact and_congr Iff.rfl ((cell_iff J r _).trans and_assoc)

theorem active_chosen (yes : active J hh g fill A pad j b r v = true) :
    J.choose (transcript (J.mask r) hh g fill k A pad j b v) r = true :=
  ((active_iff J hh g fill A pad j b r v).mp yes).2.2.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
