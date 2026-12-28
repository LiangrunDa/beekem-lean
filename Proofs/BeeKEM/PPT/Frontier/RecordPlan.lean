module

public import Proofs.BeeKEM.PPT.Frontier.RecordValid
public import Proofs.BeeKEM.PPT.Frontier.RecordChoose
public import Proofs.BeeKEM.PPT.Frontier.LayerCode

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

noncomputable def screened (G : Layers.Plans m q (Varying.height q) L r) :
    Layers.Plans m q (Varying.height q) L r :=
  fun z k ↦ {
    groups a i := screen (Varying.height q z) k ((G z k).groups a i)
    classify a i :=
      let Y := screen (Varying.height q z) k ((G z k).groups a i)
      ⟨fun j t ↦ ⟨Y.part j t,1⟩,fun _ _ ↦ rfl⟩
    deep := (G z k).deep
  }

def evaluate (u : Printed G) (x : Card × Word) (j : Nat) : Bool :=
  let z := x.1.1.1.1
  valid (m z) (q z) (Varying.height q z) x.1.1.1.2 x.2 (u.entry (x.1,j))

theorem evaluate_time (p : Inputs S W m q r) (u : Printed G) :
    ComputableInPolyTime (fun t : (Card × Word) × Nat ↦ evaluate u t.1 t.2)
      (encProd (encProd cardEncoding encBits) encUnary) encBool := by
  have a := ComputableInPolyTime.fst (encProd cardEncoding encBits) encUnary
  have j := ComputableInPolyTime.snd (encProd cardEncoding encBits) encUnary
  have z := a.fst'.fst'.fst'.fst'
  exact valid_time (p.size.members.comp z) (p.size.queries.comp z) (p.size.height.comp z)
    a.fst'.fst'.fst'.snd' a.snd' (u.fast.comp (a.fst'.prod j))

theorem evaluate_value (u : Printed G) (t : Seat m q r)
    (v : Transcript (User (m t.z))) (hb : DagBound (q t.z) v.dag) (j : Fin (L t.z)) :
    evaluate u (card t,reportCode (q t.z) v) j.val =
      approved (Varying.height q t.z) t.k ((G t.z t.k).groups t.a t.i) v j := by
  rw [Bool.eq_iff_iff,approved_iff]
  dsimp only [evaluate]
  rw [u.correct t j]
  exact valid_iff _ _ _ hb (Nat.lt_succ_self _)

def classify (u : Printed G) (x : Card × Word) : Nat :=
  choose (L x.1.1.1.1) (evaluate u x) (u.pick x)

def autoPrint (p : Inputs S W m q r) (u : Printed G) : Printed (screened G) where
  rows := u.rows
  entry := u.entry
  fast := u.fast
  correct t j := u.correct t j
  pick := classify u
  time := by
    have a := ComputableInPolyTime.fst cardEncoding encBits
    exact choose_time (u.rows.comp a.fst'.fst'.fst') (evaluate_time p u) u.time
  value t v hb := by
    rw [classify,u.value t v hb]
    exact choose_value _ (evaluate_value u t v hb)

end Records

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
