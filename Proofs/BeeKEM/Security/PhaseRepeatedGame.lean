module

public import Proofs.BeeKEM.Security.PhaseRepeatedExact

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def read : Rounds → Nat → (Nat → Bits (n+1)) → List Nat × Bool
  | .done guess, _, _ => ([],guess)
  | .again r next, j, t =>
    let y := read (next (t j 0)) (j+1) t
    (r :: y.1,y.2)

def ideal (choose : Bool → Rounds) (t : Nat → Bits (n+1)) :=
  read (choose (t 0 0 ^^ t 1 0)) 2 t

def counted (k : Nat) (y : List Nat × Bool) : Prop :=
  (∀ r ∈ y.1, 0 < k ∧ k ≤ r) ∧ y.2 = true

theorem resolve_ideal [DecidableEq U] (I : Public.Inputs U P) (out : Public.Root U P → Bits (n+1))
    (t : Nat → Bits (n+1)) (L : Rounds) (g : Public.Group U P) (j : Nat) :
    resolve I out t (fun _ ↦ false) a L g j = read L j t := by
  induction L generalizing g j with
  | done => rfl
  | again r next ih => simp only [read,resolve,Bool.false_eq_true,↓reduceIte,ih]

theorem result_ideal [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits (n+1)) (t : Nat → Bits (n+1))
    (good : (a :: b :: xs).Nodup) (choose : Bool → Rounds) (g : Public.Group U P) :
    result I k out t (fun _ ↦ false) a b xs choose g = ideal choose t := by
  obtain ⟨_,_,eq⟩ := first_flag I k out t (fun _ ↦ false) good
  rw [result,eq,resolve_ideal]
  rfl

variable {Ω : Type} [DecidableEq U] (D : Data U Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (x : Ω) (t : Nat → Bits (n+1)) (w : Nat → Bool)
    (good : (a :: b :: xs).Nodup) (choose : Bool → Rounds)

local notation "A" => actor a b xs choose
local notation "played" => Game.run (SingleChallenge.Source.game (Data.derived D f)) A k w (x,t)
local notation "I" => Data.publicInputs D x
local notation "out" => Growing.output D f x

include good

theorem executed :
    ∃ v g, Growing.Joined a b xs v (xs.length+4) g ∧
      let y := result I k out t w a b xs choose g
      Public.visible played =
        ⟨(last I a g y.1).net.dag,history a b xs g.seen y.1,y.2,false⟩ := by
  rw [← trace_eq]
  exact actor_trace I k out t w good choose

theorem score :
    ∃ v g, Growing.Joined a b xs v (xs.length+4) g ∧
      let y := result I k out t w a b xs choose g
      (Game.Accept k true played ↔ counted k y) ∧
      challengeCount (played).log = 2 + y.1.length ∧
      Concurrent (played).dag (xs.length+4) (xs.length+5) ∧
      (played).log = history a b xs g.seen y.1 := by
  obtain ⟨v,g,h,eq⟩ := executed D f k x t w good choose
  refine ⟨v,g,h,?_⟩
  have dag := congrArg Transcript.dag eq
  have log := congrArg Transcript.log eq
  have guess := congrArg Transcript.guess eq
  simp only [Public.visible] at dag log guess
  simp only [Game.Accept,counted,log,dag,guess,safe_iff I h,history_count good,concurrent I h,
    and_self]

theorem ideal_game :
    Game.Accept k true ((D.derived f).game.run A k (fun _ ↦ false) (x,t)) ↔
      counted k (ideal choose t) := by
  obtain ⟨_,g,_,eq,_,_,_⟩ := score D f k x t (fun _ ↦ false) good choose
  rwa [result_ideal _ _ _ _ good] at eq

omit good in
theorem checked {m : Nat} {a b : Wide.User m} {xs : List (Wide.User m)}
    (D : Data (Wide.User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (x : Ω) (t : Nat → Bits (n+1)) (w : Nat → Bool)
    (good : (a :: b :: xs).Nodup) (choose : Bool → Rounds) (use : Wide.Select.Common.Access m)
    (yes : Game.Accept k true ((D.derived f).game.run (actor a b xs choose) k w (x,t))) :
    check (Branch.menu m q (xs.length+5)) use k
      ((D.derived f).game.run (actor a b xs choose) k w (x,t)) = true := by
  obtain ⟨_,g,h,_,_,_,log⟩ := score D f k x t w good choose
  have real := Wide.Select.Timing.actual_derived D k (x,t) w (actor a b xs choose) f
  exact history_checked good h.secondMem log real yes.1

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
