module

public import Proofs.BeeKEM.PPT.Frontier.RecordBook
public import Proofs.BeeKEM.PPT.Frontier.EditTime
public import Proofs.BeeKEM.PPT.Frontier.EditList

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels

namespace Records

variable {M Q h : Nat} {A : Type} {enc : A ↪ Word}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Layers
variable {P : Nat → Suite} {bits m q r L : Nat → Nat}
    {S : Setup P bits} {W : Wire P} {G : Layers.Plans m q (Varying.height q) L r}

variable {C B : Criteria m q r}

namespace Edits

abbrev size (m q : Nat → Nat) (d z : Nat) :=
  Edits.width (m z) (q z) (Varying.height q z) d

def plan (m q r : Nat → Nat) (d : Nat) : Layers.Plans m q (Varying.height q) (size m q d) r :=
  fun z _ ↦ {
    groups _ i := ⟨fun _ _ ↦ ⟨0,positive ..⟩, sheet (Varying.height q z) d i⟩
    classify _ _ := ⟨fun _ _ ↦ ⟨⟨0,positive ..⟩,1⟩,fun _ _ ↦ rfl⟩
    deep _ i a := (deep _ d i a).ge
  }

def printed (p : Inputs S W m q r) (d : Nat) : Printed (plan m q r d) where
  rows := width_time d p.size.members p.size.queries p.size.height
  entry x :=
    let z := x.1.1.1.1
    let l := row (m z) (q z) (Varying.height q z) d x.2 x.1.2
    let n := q z + 1
    ((bitTab (m z + 1) (Edits.init (m z) (q z) (Varying.height q z) d x.2),
      bitTab n (fun j ↦ decide (0 < l j))), tab n (fun j ↦ unaryWord (l j)))
  fast := by
    let input := encProd cardEncoding encUnary
    have c := ComputableInPolyTime.fst cardEncoding encUnary
    have a := ComputableInPolyTime.snd cardEncoding encUnary
    have z := c.fst'.fst'.fst'
    have root := ComputableInPolyTime.fst input encUnary
    have j := ComputableInPolyTime.snd input encUnary
    have u := p.size.members.comp z
    have v := p.size.queries.comp z
    have h := p.size.height.comp (z.comp root)
    have user := init_time d (u.comp root) (v.comp root) h (a.comp root) j
    have level := row_time d (u.comp root) (v.comp root) h (a.comp root) (c.snd'.comp root) j
    have n := unary_add' v (.const 1)
    exact ((bitTab_time (unary_add' u (.const 1)) user).prod
      (bitTab_time n (unary_lt' (.const 0) level))).prod (tab_time n (unaryWord_time level))
  correct t a := by
    refine Prod.ext (Prod.ext (bitTab_value ?_) (bitTab_value ?_)) (tab_eq ?_)
    all_goals intro j; rfl
  pick _ := 0
  time := .const 0
  value _ _ _ := rfl

def criterion (m q r : Nat → Nat) (d : Nat) : Criteria m q r :=
  fun z k _ ↦ easy (Varying.positive q z) k d

def book (p : Inputs S W m q r) (d : Nat) : Catalogue (criterion m q r d) :=
  ⟨_,plan m q r d,printed p d,fun z k _ _ _ i x ↦ list_iff (Varying.positive q z) k d i x⟩

end Edits

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
