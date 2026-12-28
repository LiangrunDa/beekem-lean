module

public import Proofs.BeeKEM.PPT.Frontier.ClientHost
public import Proofs.BeeKEM.PPT.Frontier.InspectCode
public import Proofs.BeeKEM.Security.LiveMultiBound

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window
open Select.Meter (Actor)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r L w : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

variable {M Q n h : Nat} {D : Suite}

def shortCounter (Q c : Nat) := if c ≤ Q+3 then c else 0

def shortRequest (Q : Nat) : Request (User M) → Request (User M)
  | .create u (_::_) => .create u [u]
  | .challenge u c => .challenge u (shortCounter Q c)
  | .reveal u c => .reveal u (shortCounter Q c)
  | .deliver u c v => .deliver u (shortCounter Q c) v
  | other => other

theorem shortRequest_cost (Q : Nat) (req : Request (User M)) :
    (shortRequest Q req).cost = req.cost := by
  cases req with
  | create u xs => cases xs <;> rfl
  | _ => rfl

theorem shortRequest_record {Y R : Type} (Q : Nat) (req : Request (User M))
    (a : Answer Y R) :
    queryCode ((shortRequest Q req).record a) = queryCode (req.record a) := by
  cases req with
  | create u xs => cases xs <;> rfl
  | _ => rfl

private theorem counter_size (Q c : Nat) : (encNat (shortCounter Q c)).length ≤ Q+3 := by
  rw [encNat_apply, Nat.size_eq_bits_len]
  refine Nat.size_le.mpr (lt_of_le_of_lt ?_ Nat.lt_two_pow_self)
  unfold shortCounter
  split <;> omega

theorem shortRequest_length (Q : Nat) (req : Request (User M)) :
    (requestCode (shortRequest Q req)).length ≤ 8*M + 2*Q + 30 := by
  cases req with
  | create u xs =>
    cases xs <;>
      simp only [shortRequest, requestCode, pair, frame, length_encProd, encBits_apply,
        encUnary_apply, List.length_replicate, List.length_nil, List.map_nil, List.map_cons,
        Cslib.Encoding.length_encList, List.length_cons, List.sum_cons, List.sum_nil] <;> omega
  | challenge u c | reveal u c | deliver u c _ =>
    have := counter_size Q c
    simp only [shortRequest, requestCode, pair, frame, length_encProd, encBits_apply,
      encUnary_apply, List.length_replicate, List.length_nil]
    omega
  | _ =>
    simp only [shortRequest, requestCode, pair, frame, length_encProd, encBits_apply,
      encUnary_apply, List.length_replicate, List.length_nil]
    omega

theorem public_sent_length (g : Public.Group (User M) D) (u : User M) :
    (g.sent u).length ≤ g.rank := by
  have sub : g.seen ⊆ Finset.range g.rank :=
    fun _ hi ↦ Finset.mem_range.mpr (lt_nextId hi)
  have card := Finset.card_le_card sub
  rw [Finset.card_range] at card
  rw [Public.Group.sent, List.length_reverse, Finset.length_sort]
  exact (Finset.card_filter_le _ _).trans card

theorem public_index_overflow (g : Public.Group (User M) D) (u : User M) (c : Nat)
    (hc : g.rank + 1 < c) : g.index u c = none := by
  have base : g.base u ≤ 1 := by unfold Public.Group.base; split <;> omega
  have sent := public_sent_length g u
  rw [Public.Group.index, ite_eq_left (by omega)]
  exact List.getElem?_eq_none (by omega)

private theorem public_fetch_miss (s : Public.State (User M) D) (u : User M) (c : Nat)
    (miss : ∀ g, s.1 = some g → g.index u c = none) :
    Public.fetch s u c = ⟨s, .inr none, 0, s.1.elim ∅ Public.Group.seen, false⟩ := by
  rcases s with ⟨_ | g, used⟩
  · simp [Public.fetch, Public.read]
  · simp [Public.fetch, Public.read, Public.Group.root, miss g rfl]

theorem shortCounter_fetch (s : Public.State (User M) D) (u : User M) (c : Nat)
    (room : Public.boundary s.1 ≤ Q+2) :
    Public.fetch s u (shortCounter Q c) = Public.fetch s u c := by
  unfold shortCounter
  split
  · rfl
  rw [public_fetch_miss s u 0 (fun _ _ ↦ by simp [Public.Group.index])]
  refine (public_fetch_miss s u c fun g eq ↦ ?_).symm
  rw [eq] at room
  change g.rank ≤ Q+2 at room
  exact public_index_overflow g u c (by omega)

theorem shortCounter_deliver (g : Public.Group (User M) D) (u : User M) (c : Nat)
    (v : User M) (room : g.rank ≤ Q+2) :
    g.deliver u (shortCounter Q c) v = g.deliver u c v := by
  unfold shortCounter
  split
  · rfl
  have zero : g.index u 0 = none := by simp [Public.Group.index]
  simp only [Public.Group.deliver, zero, public_index_overflow g u c (by omega)]

theorem shortRequest_plain (I : Public.Inputs (User M) D) (k : Nat)
    (s : Public.State (User M) D) (req : Request (User M)) (room : Public.boundary s.1 ≤ Q+2) :
    I.plain k s (shortRequest Q req) = I.plain k s req := by
  cases req with
  | create u xs => cases xs <;> rfl
  | challenge u c | reveal u c => exact shortCounter_fetch s u c room
  | deliver u c v =>
    rcases s with ⟨_ | g, used⟩
    · rfl
    change g.rank ≤ Q+2 at room
    simp only [shortRequest, Public.Inputs.plain, Public.Inputs.process,
      shortCounter_deliver g u c v room]
  | _ => rfl

section Guard

variable (R : Mask M Q) (hh : 0 < h) (fill : D.SK) (bk : Select.Book D)
    (C : Wide.Meter.Cache D M Q h) (limit : Nat) (tape : Nat → IdealSecret.Bits n)
    (value : Public.Root (User M) D → IdealSecret.Bits n)

theorem shortRequest_step (k : Nat) (s : Public.State (User M) D) (req : Request (User M))
    (room : Public.boundary s.1 ≤ Q+2) :
    (Meter.step R fill bk C hh k s (shortRequest Q req)).value =
      (Meter.step R fill bk C hh k s req).value := by
  have eq := shortRequest_plain (Meter.input R fill bk C hh) k s req room
  cases req with
  | create u xs => cases xs <;> rfl
  | challenge | reveal | deliver =>
    exact congrArg (fun a ↦ (a,true)) eq
  | _ => rfl

theorem shortRequest_session (k : Nat) (s : Public.State (User M) D) (req : Request (User M))
    (room : Public.boundary s.1 ≤ Q+2) (flag : Option Bool) :
    (Guarded.session R hh fill bk C limit tape value).call k () s (shortRequest Q req) flag =
      (Guarded.session R hh fill bk C limit tape value).call k () s req flag := by
  simp only [Guarded.session, shortRequest_step R hh fill bk C k s req room,
    Varying.Meter.reply, shortRequest_cost]

theorem HostReached.boundary {k i : Nat} {s : Public.State (User M) D}
    {log : List (Query (User M))} {win : Bool}
    (reach : HostReached (Guarded.session R hh fill bk C limit tape value) k s i log win) :
    Public.boundary s.1 ≤ log.length + 1 := by
  induction reach with
  | start => exact le_rfl
  | @after s i log win _ req ih =>
    have le := (Meter.input R fill bk C hh).plain_growth k s req
    simp only [hostCall, Guarded.session, Meter.step_value R fill bk C hh k limit tape value,
      List.length_append, List.length_singleton]
    exact le.trans (Nat.succ_le_succ ih)

end Guard

namespace Ticket

variable {t : Ticket m q r L} {f : MapKey (P t.z) (bits t.z)}
    {v : t.Scene P bits} {R : Mask (m t.z) (q t.z)}
    {s : Public.State (User (m t.z)) (P t.z)} {i : Nat} {log : List (Query (User (m t.z)))}
    {win : Bool}

theorem reached_boundary (reach : t.reached S f v R s i log win) :
    Public.boundary s.1 ≤ log.length + 1 :=
  HostReached.boundary _ _ _ _ _ _ _ _ reach

theorem shortRequest_serve (reach : t.reached S f v R s i log win)
    (le : log.length ≤ q t.z + 1) (req : Request (User (m t.z))) :
    t.serve S f v R s (shortRequest (q t.z) req) = t.serve S f v R s req := by
  unfold serve hostCall
  rw [shortRequest_cost]
  exact shortRequest_session _ _ _ _ _ _ _ _ _ _ _ ((reached_boundary reach).trans
    (Nat.succ_le_succ le)) _

theorem replaySize_lower (t : Ticket m q r L) (R : Mask (m t.z) (q t.z)) (src : Word) :
    m t.z + (q t.z + 1) ≤ replaySize (t.replay R src) := by
  simp only [replaySize, replay, replayEncoding, maskEncoding, maskBits,
    length_encProd, encBits_apply, List.length_ofFn]
  omega

end Ticket

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
