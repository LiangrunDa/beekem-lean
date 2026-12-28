module

public import Proofs.BeeKEM.Security.FocusStart
public import Proofs.BeeKEM.Security.LotteryWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Focus

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Lottery

variable {P : Suite} {n m q h k L d M : Nat}

variable (J : Tables m q k L M)

def Sound : Prop :=
  ∀ i r t, Timing.Actual t.dag t.log → Screen.Accept k i.val t →
    (J i).ok t = true → (J i).choose i t r = true →
    ((J i).mask i r).Rostered t.dag t.log ∧ ((J i).mask i r).OutsideWallet t.log k

theorem sound_of_timed (cond : ∀ i r t, Timing.Actual t.dag t.log → Screen.Accept k i.val t →
    (J i).ok t = true → (J i).choose i t r = true →
    ((J i).mask i r).Required t.dag t.log ∧ ((J i).mask i r).Timed t.dag t.log k (i.val+1)) :
    Sound J := by
  intro i r t log score ok selected
  obtain ⟨req,time⟩ := cond i r t log score ok selected
  exact ⟨req.rostered, time.outsideWallet log score.1.1 score.2.1 score.2.2⟩

variable {J} (good : Sound J) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

include good

theorem Sound.qualified (B : Player P n m) (x : Draw P m q h)
    (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Qualified J hh K e f B x := by
  intro i r y mask score
  obtain ⟨⟨sc,ok⟩,selected⟩ := (Lottery.marked (J i) i r _).mp score
  have log := Timing.actual_derived (generate m q h hh K e) k (x,y) (fun _ ↦ false) B f
  obtain ⟨roster,free⟩ := good i r (Public.visible (((generate m q h hh K e).derived f).game.run B k (fun _ ↦ false) (x,y))) log sc ok selected
  have src := sources_of_roster mask hh K e f k x y _ B limit room roster
  exact ⟨passed_of_sources mask hh K e f k x y _ B limit room src,
    listed_of_wallet mask hh K e f k x y _ B limit free⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem Sound.covered (S : Sources P Unit) (A : Derived.Tagged P n m q)
    (limit : ∀ t, Game.QueryBound (A t) (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Covered J hh K e f S A :=
  ae_of_all _ fun x ↦ good.qualified hh K e f _ x (limit _) room

omit good

section MenuChoice

variable (C : Menu m q L) (k : Nat)

def passes (i : Slot q) (t : Transcript (User m)) : Bool :=
  Scan.walletRule k i (C.mask i ((C.byWallet k).part i t)) t.dag t.log

def select (i : Slot q) : Design m q k L 1 where
  ok := passes C k i
  choose j t r := decide ((C.byWallet k).part j t = r)
  mask := C.mask
  active := C.active
  count j t _ _ := by
    have eq : (Finset.univ.filter (fun r ↦ decide ((C.byWallet k).part j t = r))) =
        {(C.byWallet k).part j t} := by ext r; simp [eq_comm]
    rw [eq, Finset.card_singleton]

theorem select_sound : Sound (select C k) := by
  intro i r t _ _ ok pick
  have eq := of_decide_eq_true pick
  change (C.byWallet k).part i t = r at eq
  subst r
  exact (Scan.walletRule_iff (i := i)).mp ok

end MenuChoice

end Proofs.BeeKEM.Security.Live.Wide.Select.Focus
