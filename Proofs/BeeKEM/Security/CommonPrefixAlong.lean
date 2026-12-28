module

public import Proofs.BeeKEM.Security.CommonPrefixReachable
public import Proofs.BeeKEM.Security.CommonAdaptiveCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (mark : User m → Bool) (N : Mask m q)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

def Along (j : Nat) (s : Public.State (User m) P) : Guide P n m X → Prop
  | .done _ => True
  | .ask r next =>
    let ans := actual D f x t w k j s r
    RequestOK mark (D.publicInputs x) k s r ∧
      (∀ i : Slot q, i.val < required q s r → N.row i = false) ∧
      Along (j + r.cost) ans.1 (next ans.2)

variable (hh : 0 < h) (fill : P.SK) (K : Keys P) (e : P.SK ↪ Bits n)

theorem walks_of_along (j : Nat) (s : Public.State (User m) P) (T : Guide P n m X)
    (same : N.initial = mark)
    (src : Wave.Verified ((generate m q h hh K e).publicInputs x) s.1)
    (path : Along mark N (generate m q h hh K e) f x t w k j s T) :
    Walks mark hh fill k K e f x t w N j s T := by
  induction T generalizing j s with
  | done => trivial
  | ask r next ih =>
    obtain ⟨access,rows,tail⟩ := path
    exact ⟨⟨same,rows⟩, request_permits mark hh fill r src access,
      ih _ _ _ (src.step k r) tail⟩

variable (F : Opening P n m X)

def Ready : Prop :=
  N.initial = mark ∧ Along mark N D f x t w k 0 (none,∅) (F (D.initial x))

theorem works (ok : Ready mark N (generate m q h hh K e) f x t w k F) :
    Works mark hh fill k K e f x t w F N :=
  ⟨ok.1, walks_of_along mark N f x t w k hh fill K e 0 (none,∅) _ ok.1
    (fun _ eq ↦ by cases eq) ok.2⟩

variable (g : MapKey P n) (matchKey : Matches g e f) (v : Wide.Valid K x)
include matchKey v in
theorem unique (ok : Works mark hh fill k K e f x t w F N)
    (t' : Nat → Bits n) (w' : Nat → Bool) :
    selected F (generate m q h hh K e) f x t' w' k =
      selected F (generate m q h hh K e) f x t w k := by
  have pass := (decide_iff mark hh fill g k K e f x t w F matchKey v N _).mpr ⟨rfl,ok⟩
  exact ((decide_iff mark hh fill g k K e f x t' w' F matchKey v N _).mp pass).1

include matchKey v in
theorem frozen (ok : Works mark hh fill k K e f x t w F N)
    (B : X → Continuation P n m) (t' : Nat → Bits n) (w' : Nat → Bool) :
    let D := generate m q h hh K e
    Public.visible ((D.derived f).game.run (play F B) k w' (x,t')) =
      Public.visible ((D.derived f).game.run
        (play F (fun _ ↦ B (selected F D f x t w k))) k w' (x,t')) := by
  dsimp only
  rw [play_eq F B, unique mark N f x t w k hh fill K e F g matchKey v ok t' w']

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
