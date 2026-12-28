module

public import Proofs.BeeKEM.Security.CommonPrefixStock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

namespace Stock

variable (a : Stock P m q h)

def names : Table P m q h
  | .inl u => (a.start u).1
  | .inr (.inl (i,l)) => a.dummy i l
  | .inr (.inr (i,l)) =>
    match a.earlier i with
    | some v => (v.1 l).1
    | none => (a.start 0).1

def material (hh : 0 < h) (i : Slot q) (v : Epoch P m q h) : Material P where
  pair l := if hl : l < h then v.1 ⟨l,hl⟩ else v.2.1.2
  dummy l := dummyAt a.names i (l-1)
  coins l p := if hl : l-1 < h then (v.2.2 ⟨l-1,hl⟩).2 (recipient i a.names p)
    else (v.2.2 ⟨0,hh⟩).2 (recipient i a.names p)

end Stock

variable (mark : User m → Bool) {d : Nat} (hh : 0 < h) (x : Draw P m q h) {i : Slot q}

theorem old_name (less : i.val < d) {a : Address m q h} (ok : old i a) :
    (real mark d x).names a = table x a := by
  rcases a with u | ⟨j,l⟩ | ⟨j,l⟩
  · rfl
  · rfl
  · have hj : j.val < d := lt_trans (show j.val < i.val from ok) less
    simp only [Stock.names, real, hj, ↓reduceIte]
    rfl

theorem old_prior (less : i.val < d) :
    prior i (real mark d x).names = prior i (table x) :=
  funext fun _ ↦ old_name mark x less (limit_old _ _)

theorem old_recipient (less : i.val < d) (p : P.PK) :
    recipient i (real mark d x).names p = recipient i (table x) p := by
  simp only [recipient, Wide.lookup, old_prior mark x less]

theorem old_tape (less : i.val < d) :
    ((real mark d x).material hh i (readEpoch x i)).asTape = Wide.tape hh x i := by
  have dummy : dummyAt (real mark d x).names i = dummyAt (table x) i := by
    funext l
    unfold dummyAt
    split <;> rfl
  simp only [Material.asTape, Stock.material, Wide.tape, readEpoch, dummy,
    old_recipient mark x less]
  have names : (fun l ↦ (if hl : l < h then x.1 (focus i ⟨l,hl⟩) else (x.2 i).1.2).1) =
      fun l ↦ if hl : l < h then table x (focus i ⟨l,hl⟩) else (root x i).1 := by
    funext l
    split <;> rfl
  rw [names]

theorem old_valid {K : Keys P} (ok : Wide.Valid K x) (d : Nat) (i : Slot q) :
    ((real mark d x).material hh i (readEpoch x i)).Valid K := by
  intro l
  simp only [Stock.material, readEpoch]
  split
  · exact ok.1 _
  · exact ok.2 _

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
