module

public import Proofs.BeeKEM.Security.CommonPackBefore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

def endsAt (s : Slot q) : Query (User m) → Bool
  | .update _ op | .add _ _ op | .remove _ _ op => decide (op = s.val+1)
  | _ => false

def beforeRow (s : Slot q) : List (Query (User m)) → List (Query (User m))
  | [] => []
  | r :: qs => if endsAt s r then [] else r :: beforeRow s qs

def Agrees (x : Draw P m q h) : Prop :=
  ∀ a c, (x.1 a).1 = (x.1 c).1 → (x.1 a).2 = (x.1 c).2

def agrees (e : P.SK ↪ Bits n) (x : Draw P m q h) : Bool :=
  decide (∀ a c, (x.1 a).1 = (x.1 c).1 → e (x.1 a).2 = e (x.1 c).2)

theorem agrees_iff (e : P.SK ↪ Bits n) (x : Draw P m q h) :
    agrees e x = true ↔ Agrees x := by
  simp only [agrees,decide_eq_true_eq,Function.Embedding.apply_eq_iff_eq,Agrees]

theorem agrees_of_valid {K : Keys P} {x : Draw P m q h} (v : Valid K x) :
    Agrees x := by
  intro a c same
  rw [← v.1 a, ← v.1 c, same]

variable (R : Decoder P n m q h L B) (F : Test P n m q h L)

def SafeComplete : Prop :=
  ∀ j b r v, Agrees v.side.1.1.1 → F j b r v = true → R.solve j b (R.group j b r) v = some r

theorem Complete.safe (ok : Complete R F) : SafeComplete R F :=
  fun j b r v _ ↦ ok j b r v

def checked (e : P.SK ↪ Bits n) (R : Decoder P n m q h L B) : Decoder P n m q h L B where
  group := R.group
  solve j b i v := if agrees e v.side.1.1.1 then R.solve j b i v else none

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
