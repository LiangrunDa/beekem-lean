module

public import Proofs.BeeKEM.PPT.Frontier.BeforeEval
public import Proofs.BeeKEM.PPT.Frontier.BeforeState

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Before

variable {U : Type} {P : Suite} {n : Nat}

variable [DecidableEq U] {I J : Public.Inputs U P}

theorem recorded (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (r : Request U) :
    quiet (r.record (I.plain k s r)) = plain s.1 r := by
  cases r with
  | update u =>
    change decide ((I.process k s.1 (.update u)).op = 0) = _
    cases s.1 with
    | none => rfl
    | some g =>
      rw [plain, Public.Inputs.process]
      cases h : ((g.tree u).key u).isSome <;> simp [Public.denied,Public.Group.issue,
        Public.Group.rank, nextId]
  | _ => cases s.1 <;> rfl

theorem same (hi : I.initial = J.initial) (hc : I.compromise = J.compromise)
    (k : Nat) (s : Public.State U P) (r : Request U) (ok : plain s.1 r = true) :
    I.plain k s r = J.plain k s r := by
  apply I.plain_eq
  cases r with
  | compromise u =>
    rw [Public.Inputs.Needs,hc,Public.Inputs.retained.eq_def,Public.Inputs.retained.eq_def,hi]
  | create u xs =>
    cases s.1 <;> cases xs <;> first | trivial | exact congrFun hi _
  | add u x =>
    cases s.1
    · trivial
    · exact fun _ ↦ congrFun hi _
  | update u =>
    cases hs : s.1 with
    | none => trivial
    | some g =>
      rw [hs,plain] at ok
      exact fun h ↦ False.elim (by simp [h] at ok)
  | _ => cases s.1 <;> trivial

theorem rejected (s : Public.State U P) (old : empty s.1) (u : U) (c : Nat) :
    Public.read s u c = none := by
  cases eq : Public.read s u c with
  | none => rfl
  | some w =>
    obtain ⟨_,_,g,h,_,_,hu,_⟩ := Public.address eq
    rw [h,empty] at old
    exact Bool.noConfusion (hu.symm.trans (old _))

theorem same_response (o o' : Public.Root U P → Bits n)
    (p p' : ReadTree.Policy (Bits n)) (k : Nat) (s : Public.State U P)
    (r : Request U) (j : Nat) (old : empty s.1) :
    response o p r j (I.plain k s r) = response o' p' r j (I.plain k s r) := by
  cases r with
  | challenge u c | reveal u c =>
    simp only [response,Public.Inputs.plain,Public.fetch,rejected s old]
    rfl
  | _ => rfl

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
