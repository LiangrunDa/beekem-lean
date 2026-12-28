module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossForward
public import Proofs.BeeKEM.Security.GeneralRecoveryObserved
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Chrono

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Wide.Select.Common.Pack
open Neighborhood (Coord value)
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {c : Coord m q}

def last (m q : Nat) := m+1+(q+1)

def address : Coord m q → Nat
  | .inl x => x.val+1
  | .inr j => m+1+(j.val+1)

theorem address_pos (c : Coord m q) : 0 < address c := by
  cases c <;> simp [address]

theorem address_le (c : Coord m q) : address c ≤ last m q := by
  cases c with
  | inl x => exact (Nat.succ_le_of_lt x.isLt).trans (Nat.le_add_right _ _)
  | inr j => exact Nat.add_le_add_left (Nat.succ_le_of_lt j.isLt) _

abbrev Bound (m q : Nat) := Fin (last m q+1)
abbrev Range (m q : Nat) := Bound m q × Bound m q
abbrev Spans (m q d : Nat) := Fin d → Range m q

def size (m q d : Nat) := 2*((last m q+1)*(last m q+1))^d

theorem positive (m q d : Nat) : 0 < size m q d := by unfold size; positivity

theorem size_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (d : Nat) :
    PolyBound (fun z ↦ size (m z) (q z) d) :=
  let w := ((pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))).add (PolyBound.const 1)
  (PolyBound.const 2).mul (BatchFit.Many.Meter.pow_poly (w.mul w) d)

abbrev Index (m q d : Nat) := Fin (size m q d)

def pack (mode : Bool) (pages : Spans m q d) : Index m q d :=
  finProdFinEquiv (finTwoEquiv.symm mode,finFunctionFinEquiv fun l ↦ finProdFinEquiv (pages l))

def parse (a : Index m q d) : Bool × Spans m q d :=
  let p : Fin 2 × Fin (((last m q+1)*(last m q+1))^d) := finProdFinEquiv.symm a
  (finTwoEquiv p.1,fun l ↦ finProdFinEquiv.symm (finFunctionFinEquiv.symm p.2 l))

theorem parse_pack (mode : Bool) (pages : Spans m q d) :
    parse (pack mode pages) = (mode,pages) := by
  simp only [parse,pack,Equiv.symm_apply_apply,Equiv.apply_symm_apply]

def contains (r : Range m q) (c : Coord m q) :=
  decide (r.1.val ≤ address c ∧ address c ≤ r.2.val)

def marked (p : Spans m q d) (c : Coord m q) :=
  (List.finRange d).any fun l ↦ contains (p l) c

def test (mode : Bool) (p : Spans m q d) (c : Coord m q) : Bool :=
  if mode then marked p c else !marked p c

theorem marked_iff {p : Spans m q d} :
    marked p c = true ↔ ∃ l, (p l).1.val ≤ address c ∧ address c ≤ (p l).2.val := by
  simp only [marked, List.any_eq_true,List.mem_finRange,true_and,contains,decide_eq_true_eq]

def bit (z : Index m q d) (c : Coord m q) := test (parse z).1 (parse z).2 c

def online (m q d : Nat) : Online m q (size m q d) :=
  ⟨fun z x ↦ bit z (.inl x),fun z i _ ↦ bit z (.inr i)⟩

def need (q : Nat) (t : Trace m) : Coord m q → Bool :=
  value (Common.least q (Common.all m) t)

def Serves (k : Nat) (t : Trace m) (v : Coord m q → Bool) : Prop :=
  ∀ c, (need q t c = true → v c = true) ∧ (v c = true → Labeling.permitted k t c = true)

theorem serves_iff (F : Feature m q W) (z : Index m q d) :
    Between F k (online m q d) z t ↔ Serves k t (bit z) := by
  have eq (c : Coord m q) :
      value ((((online m q d).planWith F.cut).selected z t)) c = bit z c := by
    cases c <;> rfl
  constructor
  · intro ok c
    refine ⟨?_,fun hit ↦ Labeling.wallet_iff_permitted.mp ok.wallet c ((eq c).trans hit)⟩
    cases c with
    | inl x => exact ok.initial x
    | inr i => exact ok.row i
  intro ok
  exact ⟨fun x ↦ (ok (.inl x)).1, fun i ↦ (ok (.inr i)).1,
    Labeling.wallet_iff_permitted.mpr fun c hit ↦ (ok c).2 ((eq c).symm.trans hit)⟩

def Fits (d q k : Nat) (t : Trace m) : Prop :=
  ∃ mode, ∃ p : Spans m q d, Serves k t (test mode p)

theorem fits_iff (F : Feature m q W) :
    (∃ z, Between F k (online m q d) z t) ↔ Fits d q k t := by
  constructor
  · rintro ⟨z,h⟩
    exact ⟨(parse z).1,(parse z).2,(serves_iff F z).mp h⟩
  rintro ⟨mode,p,h⟩
  refine ⟨pack mode p,(serves_iff F _).mpr ?_⟩
  unfold bit
  rw [parse_pack]
  exact h

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
