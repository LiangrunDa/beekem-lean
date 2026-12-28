module

public import Proofs.BeeKEM.Security.CommonPackSlice
public import Proofs.BeeKEM.Security.CommonPackBoundary
public import Proofs.BeeKEM.Security.LiveTaggedRead
public import Proofs.BeeKEM.Security.RawIdentity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open IdealSecret SingleChallenge

variable {P : Suite} {U Ω : Type} {n m q h k : Nat}

def issued : Query U → Nat
  | .update _ e | .add _ _ e | .remove _ _ e => e
  | _ => 0

def Serial : Nat → List (Query U) → Prop
  | _, [] => True
  | d, r :: qs =>
    issued r = 0 ∧ Serial d qs ∨ issued r = d ∧ Serial (d+1) qs

theorem endsAt_iff (s : Slot q) (r : Query (User m)) :
    endsAt s r = true ↔ issued r = s.val+1 := by
  cases r <;> simp [endsAt,issued]

variable [DecidableEq U]

theorem issued_plain (I : Public.Inputs U P) (k : Nat) (st : Public.State U P)
    (r : Request U) :
    let a := I.plain k st r
    let d := Public.boundary st.1
    issued (r.record a) = 0 ∧ Public.boundary a.state.1 = d ∨
      issued (r.record a) = d ∧ Public.boundary a.state.1 = d+1 := by
  obtain ⟨st,used⟩ := st
  cases r with
  | add | remove | update =>
    cases st with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some g =>
      simp only [Public.Inputs.plain,Public.Inputs.process,Request.record,issued]
      split
      · exact Or.inr ⟨rfl,g.issue_rank _ _⟩
      · exact Or.inl ⟨rfl,rfl⟩
  | create a xs =>
    cases st <;> cases xs <;> exact Or.inl ⟨rfl,rfl⟩
  | deliver a c x =>
    cases st with
    | none => exact Or.inl ⟨rfl,rfl⟩
    | some g => exact Or.inl ⟨rfl,g.deliver_rank a c x⟩
  | _ => exact Or.inl ⟨rfl,rfl⟩

theorem serial_script (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (p : ReadTree.Policy (Bits n)) (st : Public.State U P) (j : Nat)
    (a : Strategy U (Controller.Reply n (Reply U P))) (save : Transcript U → Transcript U) :
    ∃ t, Serial (Public.boundary st.1) t.log ∧
      ((I.script k st j save a).fill out).eval p = save t := by
  induction a generalizing st j save with
  | stop b => exact ⟨⟨Public.graph st,[],b,false⟩,trivial,rfl⟩
  | ask r next ih =>
    rw [Public.Inputs.script]
    dsimp only
    obtain ⟨y,eq⟩ := Public.reading_range out p r j (I.plain k st r)
      (fun y ↦ I.script k (I.plain k st r).state (j+r.cost)
        (fun t ↦ save (t.record r (I.plain k st r))) (next y))
    obtain ⟨t,ok,step⟩ := ih y (I.plain k st r).state (j+r.cost)
      (fun t ↦ save (t.record r (I.plain k st r)))
    refine ⟨t.record r (I.plain k st r),?_,eq.trans step⟩
    rw [Transcript.record]
    dsimp only
    rw [Serial]
    rcases issued_plain I k st r with ⟨no,same⟩ | ⟨yes,more⟩
    · exact Or.inl ⟨no,same ▸ ok⟩
    · exact Or.inr ⟨yes,more ▸ ok⟩

theorem serial_tree (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (p : ReadTree.Policy (Bits n)) (A : Game.Player U (Controller.Reply n (Reply U P))) :
    Serial 1 (((I.tree A k).fill out).eval p).log := by
  obtain ⟨t,ok,eq⟩ := serial_script I k out p (none,∅) 0 (A (.inl (.ready I.initial))) id
  rw [Public.Inputs.tree,eq]
  exact ok

theorem serial_derived (D : Data U Ω P n) (f : Transform Ω n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat) (w : Nat → Bool)
    (ω : Coins Ω (Bits n)) :
    Serial 1 ((D.derived f).game.run A k w ω).log := by
  change Serial 1 (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).log
  rw [D.derived_tree]
  exact serial_tree _ _ _ _ _

theorem serial_original (D : Data U Ω P n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat) (w : Nat → Bool)
    (ω : Coins Ω (Bits n)) :
    Serial 1 (D.controller.source.game.run A k w ω).log := by
  rw [← D.original_run]
  exact serial_derived D Data.unchanged A k w ω

theorem serial_transcript (R : Mask m q) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (k : Nat) (A : Derived.Tagged P n m q) (pad : Bits n)
    (j : Slot q) (b : Bool) (v : Input P n m q h) :
    Serial 1 (transcript R hh g fill k A pad j b v).log := by
  unfold transcript tree
  exact serial_tree _ _ _ _ _

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
