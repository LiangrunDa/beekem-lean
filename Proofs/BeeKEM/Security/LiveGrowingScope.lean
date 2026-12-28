module

public import Proofs.BeeKEM.Security.LiveGrowingSafe
public import Proofs.BeeKEM.Security.LaterStart
public import Proofs.BeeKEM.Security.RawIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open IdealSecret MeasureTheory Batch.Path

variable {U : Type} {P : Suite} {m n q h : Nat}

def cost (m r : Nat) := 13 + 4*m + m*(m+1)/2 + 2*r

theorem setup_length (a b : U) (xs : List U) :
    (setup a b xs).length = 6 + 2*xs.length + xs.length*(xs.length+1)/2 := by
  induction xs with
  | nil => simp [setup, beginAt, sent, added, Wave.sendTo]
  | cons x xs ih =>
    rw [setup, List.length_append, added, List.length_cons, Wave.sendTo, List.length_map,
      List.length_cons, List.length_cons, List.length_cons, ih, show (xs.length + 1) * (xs.length + 1 + 1) =
        xs.length * (xs.length + 1) + 2 * (xs.length + 1) by ring]
    omega

theorem length (a b : U) (xs : List U) (r : Nat) :
    (requests a b xs r).length = cost xs.length r + 1 := by
  simp only [requests, firstPhase, List.length_append, setup_length, pair, request, exchange,
    Wave.sendTo, List.length_map, steps, List.length_replicate, close, List.length_cons,
    List.length_nil, cost]
  omega

theorem bound (a b : U) (xs : List U) (r : Nat) (guess : Wave.Round.Judge U P n) :
    Game.QueryBound (player a b xs r guess) (cost xs.length r + 1) := by
  rw [← length]
  exact budget _ _

theorem cost_poly {m r : Nat → Nat} (pm : PolyBound m) (pr : PolyBound r) :
    PolyBound (fun z ↦ cost (m z) (r z)) := by
  have upper := (((PolyBound.const 13).add ((PolyBound.const 4).mul pm)).add
    (pm.mul (pm.add (PolyBound.const 1)))).add ((PolyBound.const 2).mul pr)
  obtain ⟨c, z, hc⟩ := upper
  refine ⟨c, z, fun t ht ↦ le_trans ?_ (hc t ht)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_self _ 2) _) _

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Wide.Draw P m q h) n)
    {a b : Wide.User m} {xs : List (Wide.User m)} (r : Nat)
    (guess : Wave.Round.Judge (Wide.User m) P n) (good : (a :: b :: xs).Nodup)
    (k : Nat) (x : Wide.Draw P m q h)

include good

theorem timely : Wide.Later.Timely hh K e f (player a b xs r guess) k x := by
  intro i y tr score
  obtain ⟨u, c, hit⟩ := score.2.1
  exact (derived (Wide.generate m q h hh K e) k r guess good (fun _ ↦ false) (x,y) f).cut
    hit (Nat.succ_pos _)

theorem ready (enough : cost xs.length r ≤ q) :
    Wide.Later.Ready hh K e f (player a b xs r guess) k x :=
  Wide.Later.ready_of_log hh K e f _ k x ((bound a b xs r guess).mono (Nat.succ_le_succ enough))
    (timely hh K e f r guess good k x)

theorem original_ready (enough : cost xs.length r ≤ q) :
    Wide.Later.Ready hh K e Data.unchanged (player a b xs r guess) k x :=
  ready hh K e Data.unchanged r guess good k x enough

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem scope (enc : P.DK → Bits n) (decode : Bits n → P.SK) (S : Sources P Unit)
    (judges : (Wide.Slot q → P.PK) → Wave.Round.Judge (Wide.User m) P n)
    (enough : cost xs.length r ≤ q) :
    Wide.Later.Scope hh K e enc decode S (fun t ↦ player a b xs r (judges t)) k :=
  ae_of_all _ fun draw ↦ ready hh K e _ r _ good k draw enough

end Proofs.BeeKEM.Security.Live.Growing
