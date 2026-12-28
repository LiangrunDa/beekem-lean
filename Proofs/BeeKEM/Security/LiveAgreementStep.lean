module

public import Proofs.BeeKEM.Security.LiveAgreementReply
public import Proofs.BeeKEM.Security.LiveDerivedAdapt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

abbrev Backend (U Ω : Type) [DecidableEq U] (P : Suite) :=
  Controller.State U (State U Ω P) × Nat

abbrev Response (U : Type) (P : Suite) (n : Nat) :=
  Controller.Reply n (Reply U P)

abbrev Machine (U Ω : Type) [DecidableEq U] (P : Suite) (n : Nat) :=
  Game U (Coins Ω (Bits n)) (Backend U Ω P) (Response U P n)

variable (D : Data U Ω P n)

def reading (y : Sample U P) (s : Controller.State U (State U Ω P)) (u : U) (c : Nat) :
    Option (Bits n) :=
  if (u,c) ∈ s.2 then none else (s.1.index u c).bind fun i ↦ (output y i).map D.encode

theorem read (s : Controller.State U (State U Ω P)) (u : U) (c : Nat)
    (h : Extends (D.sample s.1) y) : D.controller.read s u c = reading D y s u c := by
  rw [Controller.read,reading]
  split
  · rfl
  have eq : D.controller.index s.1 u c = s.1.index u c := rfl
  rw [Controller.lookup]
  dsimp only
  rw [eq]
  cases idx : s.1.index u c with
  | none => rfl
  | some i =>
    have src := D.resolves s.1 idx
    dsimp only [Option.bind_some]
    rw [show D.controller.sample s.1 = D.sample s.1 from rfl,ite_eq_left src,output,h.output src.1]
    rfl

variable (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))
    (st : Backend U Ω P) (b : Bool) (r : Request U)

def resulting (r : Request U) (b : Bool) : Option Bool :=
  if r.cost = 0 then none else some b

def Answered (y : Sample U P) (ans : Answer (Backend U Ω P) (Response U P n)) : Prop :=
  match r with
  | .challenge u c =>
    let root := reading D y st.1 u c
    let i := (st.1.1.index u c).getD 0
    ans.op = i ∧ ans.reply = .inr (root.map fun v ↦ if b then f ω.1 i v else ω.2 st.2) ∧
      ans.state.1 = (st.1.1,if root.isSome then insert (u,c) st.1.2 else st.1.2)
  | .reveal u c =>
    let root := reading D y st.1 u c
    let i := (st.1.1.index u c).getD 0
    ans.op = i ∧ ans.reply = .inr (root.map (f ω.1 i)) ∧
      ans.state.1 = (st.1.1,if root.isSome then insert (u,c) st.1.2 else st.1.2)
  | a => ∃ msg, ans.reply = .inl msg ∧ ans.state.1.2 = st.1.2 ∧
      Ordinary D y k st.1.1 a ans.state.1.1 msg

theorem answer (ok : Checks y) (before : Extends (D.sample st.1.1) y) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    Extends (D.sample ans.state.1.1) y → Answered D f k ω st b r y ans := by
  cases r with
  | challenge u c =>
    intro _ _
    rw [Answered]
    dsimp only
    rw [← read D st.1 u c before]
    exact ⟨by cases b <;> rfl,D.derived_challenge f k ω st u c b,by cases b <;> rfl⟩
  | reveal u c =>
    intro _ _
    rw [Answered]
    dsimp only
    rw [← read D st.1 u c before]
    exact ⟨rfl,D.derived_reveal f k ω st u c,rfl⟩
  | _ =>
    intro _ later
    exact ⟨_, rfl, rfl,transition D k st.1.1 _ ok later⟩

structure Step (y : Sample U P) (ans : Answer (Backend U Ω P) (Response U P n)) : Prop where
  start : AtState D k st.1.1 y
  progress : D.Progress st.1.1 ans.state.1.1
  stop : AtState D k ans.state.1.1 y
  cursor : ans.state.2 = st.2 + r.cost
  answer : Answered D f k ω st b r y ans
  clean : ans.autoWin = false

theorem step (ok : Checks y) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    Extends (D.sample ans.state.1.1) y → Step D f k ω st b r y ans := by
  intro ans later
  have stepEq := D.derived_step f k ω st r b
  have same : ans.state = _ := stepEq.1
  have advance : D.Progress st.1.1 ans.state.1.1 := by
    rw [same]
    exact D.call_progress _ _ _ _ _
  have early := advance.extendsSample.trans later
  refine ⟨state D k _ early ok,advance,state D k _ later ok,
    (D.derived f).advance _ _ _ _ _,answer D f k ω st b r ok early later,?_⟩
  exact stepEq.2.2.1.trans (D.call_check _ _ _ _ _ (by rw [← same]; exact later.back ok))

end Proofs.BeeKEM.Security.Live.Agreement
