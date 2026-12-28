module

public import Proofs.BeeKEM.PPT.Frontier.CensusShelf

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private (count flexPlayer)
open Select.Meter (Actor)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {T : Phase.Private.Tagged P bits m q σ r}

theorem fast_blank (p : Inputs S W m q r) : Fast S (blank S m q r) := by
  have size := unary_add' (unary_add' p.size.members (.const 1))
    (unary_add' p.size.queries (.const 1))
  have table := repeatTab_time size (pad_time p.size p.good)
  refine ⟨_,table.comp (ComputableInPolyTime.fst encUnary encBits),?_⟩
  intro z a
  exact tab_eq fun _ ↦ rfl

theorem client_change {Y : Shelf P m q r} (p : Inputs S W m q r)
    (client : FlexClient (channel S W m) W T) (hy : Fast S Y) :
    FlexClient (channel S W m) W (change Y T) := by
  obtain ⟨f,fast,value⟩ := hy
  have split := (ComputableInPolyTime.snd encUnary encBits).prod fast
  obtain ⟨driver,bound,time,poly,run⟩ := Tally.realizes p client split
  refine ⟨driver,bound,time,poly,?_⟩
  intro z a ids
  exact run z a (Y z a) (toss a) (Prod.ext rfl (value z a)) ids

theorem player_change (Y : Shelf P m q r) (T : Phase.Private.Tagged P bits m q σ r)
    (z : Nat) (a : Fin (count r z)) (ids : Wide.Slot (q z) → (P z).PK) :
    flexPlayer (change Y T) a.val z ids = Copies.player (Y z a) (flexPlayer T a.val z ids) := by
  simp only [flexPlayer,Actor.tagged,Phase.Private.fix_eq,Actor.select]
  exact Copies.realize (Y z a) ((T z a).value ids).value (q z+1)

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Census
