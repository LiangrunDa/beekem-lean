module

public import Proofs.BeeKEM.Security.GameSandwich
public import Proofs.BeeKEM.Security.PhaseTrafficLongStage
public import Proofs.BeeKEM.Security.LiveTagged

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Stop

open Phase.Traffic.LongWindow (absence)

variable {U Ω S R V : Type} (b : Bool)

def blocks : Request U → Bool
  | .compromise _ => true
  | _ => false

def clip : Strategy U R → Strategy U R
  | .stop v => .stop v
  | .ask r next => if blocks r then .stop b else .ask r (fun y ↦ clip (next y))

def player (A : Game.Player U R) : Game.Player U R := fun y ↦ clip b (A y)

theorem only (A : Game.Player U R) : Wide.NeverCompromise (player b A) := by
  intro y
  unfold player
  induction A y with
  | stop => trivial
  | ask r next ih =>
    rw [clip]
    split
    · trivial
    · rename_i h
      exact ⟨fun _ e ↦ h (by rw [e]; rfl),ih⟩

theorem up (a : Strategy U R) : clip b (Tag.up (V := V) a) = Tag.up (clip b a) := by
  induction a with
  | stop => rfl
  | ask r next ih =>
    rw [Tag.up, clip, clip]
    split
    · rfl
    · exact congrArg (Strategy.ask r) (funext fun y ↦ ih y.2)

theorem tagged (A : V → Game.Player U R) :
    player b (Tag.compile A) = Tag.compile (fun v ↦ player b (A v)) := by
  funext ⟨v,y⟩
  cases v with
  | none => rfl
  | some v => exact up b (A v y)

variable (G : Game U Ω S R) (k : Nat) (x : Ω) (w : Nat → Bool)

def Asked (t : Transcript U) : Prop := ∃ u s, Query.compromise u s ∈ t.log

theorem asked_record (t : Transcript U) (r : Request U) (a : Answer S R) :
    Asked (t.record r a) ↔ blocks r = true ∨ Asked t := by
  constructor
  · rintro ⟨u,v,h⟩
    rcases List.mem_cons.mp h with eq | mem
    · left
      cases r <;> first | rfl | contradiction
    · exact Or.inr ⟨_,_,mem⟩
  · rintro (bad | ⟨u,v,h⟩)
    · cases r <;> first | contradiction | exact ⟨_,_,List.mem_cons_self⟩
    · exact ⟨_,_,List.mem_cons_of_mem _ h⟩

theorem result (j : Nat) (s : S) (a : Strategy U R) :
    let t := G.execute k x w j s a
    let v := G.execute k x w j s (clip b a)
    (Asked t → v.guess = b) ∧ (¬ Asked t → v = t) := by
  induction a generalizing j s with
  | stop =>
    exact ⟨fun ⟨_,_,mem⟩ ↦ by contradiction,fun _ ↦ rfl⟩
  | ask r next ih =>
    dsimp only
    rw [clip, Game.execute, asked_record]
    by_cases h : blocks r = true
    · rw [ite_eq_left h]
      exact ⟨fun _ ↦ rfl,fun no ↦ (no (.inl h)).elim⟩
    · rw [ite_eq_right h, Game.execute, or_iff_right h]
      let a := G.call k x s r (if r.cost = 0 then none else some (w j))
      have sub := ih a.reply (j+r.cost) a.state
      exact ⟨sub.1,fun no ↦ congrArg (fun t ↦ Transcript.record t r a) (sub.2 no)⟩

variable (A : Game.Player U R)

theorem yes (hit : Asked (G.run A k w x)) :
    Game.Accept k true (G.run (player b A) k w x) ↔ b = true := by
  have eq := (result b G k x w 0 (G.init k x).1 (A (G.init k x).2)).1 hit
  exact ⟨fun h ↦ eq.symm.trans h.2,fun h ↦
    ⟨fun _ _ _ _ u v mem ↦ (absence G k x w (only b A) u v mem).elim,eq.trans h⟩⟩

theorem no (miss : ¬ Asked (G.run A k w x)) :
    G.run (player b A) k w x = G.run A k w x :=
  (result b G k x w 0 (G.init k x).1 (A (G.init k x).2)).2 miss

def ideal : Set Ω := {x | Asked (G.run A k (fun _ ↦ false) x)}

theorem sandwich : G.Sandwich A (fun v ↦ player v A) k (ideal G k A) := by
  constructor <;> unfold Game.Scored
  · intro y
    by_cases h : Asked (G.run A k (fun _ ↦ true) y)
    · exact fun ok ↦ (Bool.false_ne_true ((yes false G k y _ A h).mp ok)).elim
    · rw [no false G k y _ A h]
      exact id
  · intro y
    by_cases h : Asked (G.run A k (fun _ ↦ true) y)
    · exact fun _ ↦ (yes true G k y _ A h).mpr rfl
    · rw [no true G k y _ A h]
      exact id
  · intro v y miss
    rw [no v G k y (fun _ ↦ false) A miss]

end Proofs.BeeKEM.Security.Live.Stop
