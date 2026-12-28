module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingRecover

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

abbrev PairCode := encProd encBits encBits

def filtered (rs : List (Word × Word)) := rs.map fun v ↦ project v.1 v.2

def evaluate (M Q anchor : ℕ) (rs : List (Word × Word)) (current : Word × Word) :=
  need Q (rebuild M Q anchor (filtered rs)) (project current.1 current.2)

@[fun_prop] theorem evaluate_time {T : Type} {e : T ↪ Word}
    {M Q anchor : T → ℕ} {rs : T → List (Word × Word)} {current : T → Word × Word}
    (hm : ComputableInPolyTime M e encUnary) (hq : ComputableInPolyTime Q e encUnary)
    (ha : ComputableInPolyTime anchor e encUnary)
    (hr : ComputableInPolyTime rs e (encList PairCode))
    (hc : ComputableInPolyTime current e PairCode) :
    ComputableInPolyTime
      (fun z ↦ evaluate (M z) (Q z) (anchor z) (rs z) (current z)) e (encList encBits) := by
  have v := ComputableInPolyTime.snd e PairCode
  have filteredTime : ComputableInPolyTime (fun z ↦ filtered (rs z)) e (encList encBits) :=
    mapWith (project_time v.fst' v.snd') id' hr
  exact access_time hm hq ha filteredTime (project_time hc.fst' hc.snd')

def seenPair (S : Setup P bits) (W : Wire P)
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (i : Fin (q z+1)) (req : Request (Fin (m z+1))) :=
  (requestCode req,left (history S W true tr (i.val+1)))

def before (S : Setup P bits) (W : Wire P)
    (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)) :
    ℕ → List (Word × Word)
  | 0 => []
  | n+1 =>
    if h : n < q z+1 then
      let i : Fin (q z+1) := ⟨n,h⟩
      match tr.cmd i with
      | .inr req => before S W tr n ++ [seenPair S W tr i req]
      | .inl _ => before S W tr n
    else before S W tr n

theorem Aligned.filtered_eq (h : Aligned I g a x y v X tr p) (n : ℕ) (le : n ≤ q z+1) :
    filtered (before S W tr n) = records tr n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (Nat.le_of_succ_le le)
    rw [before,records,dite_eq_left (show n < q z+1 from le),dite_eq_left
      (show n < q z+1 from le)]
    dsimp only
    cases cmd : tr.cmd ⟨n,le⟩ with
    | inl => exact old
    | inr req =>
      have ok := h.steps _ _ cmd
      unfold filtered at old ⊢
      rw [List.map_append,old,List.map_cons,List.map_nil,seenPair]
      simp only [update_cell cmd S W,left_pair,
        ok.project_back h.fit h.ordinary h.honest,cmd]

theorem Aligned.evaluate_eq (h : Aligned I g a x y v X tr p)
    (cmd : tr.cmd i = .inr req) :
    evaluate (m z) (q z+1) tr.anchor.val (before S W tr i.val) (seenPair S W tr i req) =
      inspect (q z+1) tr.anchor i.val (history S W true tr (i.val+1)) := by
  rw [h.inspect_eq cmd,evaluate,h.filtered_eq i.val i.isLt.le,seenPair]
  simp only [update_cell cmd S W,left_pair,
    (h.steps i req cmd).project_back h.fit h.ordinary h.honest]

variable {B : ℕ → Type} {V : Side.Family P bits m r B}
    {k : ℕ} {w : ℕ → Bool} {u : Bits (r z)} {clock : Side.Clock bits q z}
    {J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)}

theorem Match.aligned (h : Match I g a V k w u x y clock X p J) (fit : Send.fits S W p) :
    Aligned I g a x y (V z u) X (witness (W:=W) g a V k u x y X p J) p :=
  ⟨fit,rfl,rfl,fun i req cmd ↦ (h.step i req cmd).2.2⟩

end Routing
end BeeKEMVariants.Dynamic.D1Transit
