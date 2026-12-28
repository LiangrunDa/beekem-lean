module

public import Proofs.BeeKEM.Security.LiveBroadcastRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open MeasureTheory Proofs.BeeKEM.Security.Batch.Path
open Common.Route (Branch Initial Tags branch Uniform Reads Full RawMatch FlexMatch)

variable {m n q h : Nat} (k : Nat)

theorem raw_match (K : Keys P) (a : User m) (pick : Choice P m) (same : ∀ p, (pick p).founder = a)
    (s : Fin 1) : RawMatch (h := h) (Common.Route.initial pick)
      (Common.Route.branch (Window.design q k) s) K (Common.Route.fromInitial (mark a) pick) := by
  have eq (keys) :
      (Common.Route.branch (Window.design q k) s (pick keys)).mask.initial = mark a :=
    congrArg mark (same keys)
  exact fun i j active _ w ↦ Common.Route.header_match (Common.Route.branch (Window.design q k) s)
    K (fun _ ↦ mark a) (fun _ ↦ pick) (fun _ ↦ eq) i j active w

theorem flex_match (K : Keys P) (a : Tags P q → User m) (pick : Named P m q)
    (same : ∀ t p, (pick t p).founder = a t) (s : Fin 1) :
    FlexMatch (h := h) (Common.Route.header pick) (Common.Route.branch (Window.design q k) s) K
      (Common.Route.fromHeader (fun t ↦ mark (a t)) pick) :=
  Common.Route.header_match _ _ _ _ (fun t p ↦ congrArg mark (same t p))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (S : Sources P Unit) (D : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) {A : Derived.Tagged P n m q}
    {B : Player P n m} {R : Branch P m q h (Window m)}

theorem reads (R : Branch P m q h (Window m)) (A : Derived.Tagged P n m q) :
    Reads R (Window.design q k) S A :=
  ae_of_all _ fun _ ↦ ⟨_, CommonRound.sound _ _ _ _ _, Public.Reads.all _⟩

def Trace (R : Branch P m q h (Window m)) (A : Derived.Tagged P n m q) :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let t := (D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y)
    Game.Accept k true (Public.visible t) →
      Range (R x).founder (R x).early (R x).more t

theorem full (queries : ∀ ids, Game.QueryBound (A ids) (q+1))
    (ok : Trace k S D f R A) : Full R (Window.design q k) D f A S := by
  refine ok.mono fun x yes y score ↦ ?_
  have span := yes y score
  exact span.chosen (queried D f x y _ k (queries _) span)
    (Timing.actual_derived D k (x,y) _ _ f) score.1

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)

theorem flex_full {pick : Named P m q} (plan : ∀ ids, Policy (pick ids) (A ids))
    (queries : ∀ ids, Game.QueryBound (A ids) (q+1)) :
    Full (Common.Route.header pick) (Window.design q k) (generate m q h hh K e) f A S :=
  ae_of_all _ fun x y ↦ (plan (Derived.tags x)).chosen (generate m q h hh K e)
    f x y (fun _ ↦ false) k (queries _)

theorem raw_full {pick : Choice P m} (plan : Policy pick B)
    (queries : Game.QueryBound B (q+1)) :
    Full (Common.Route.initial pick) (Window.design q k) (generate m q h hh K e)
      Data.unchanged (fun _ ↦ B) S :=
  flex_full k S Data.unchanged hh K e (pick := fun _ ↦ pick) (A := fun _ ↦ B)
    (fun _ ↦ plan) (fun _ ↦ queries)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
