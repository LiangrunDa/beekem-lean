module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherEval
public import Proofs.BeeKEM.Security.LiveBroadcastReplies

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

def quiet : Request U → Bool
  | .challenge .. | .reveal .. => false
  | _ => true

theorem discard (I : Public.Inputs (User m) P) (k : Nat)
    (out : Public.Root (User m) P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)
    (st : Public.State (User m) P) (j : Nat) {rs : Queue m}
    (good : ∀ y ∈ rs, quiet y = true) :
    (responses I k out t w st j rs).filterMap Broadcast.readResult = [] := by
  induction rs generalizing st j with
  | nil => rfl
  | cons y ys ih =>
    have ok := good y List.mem_cons_self
    have first : Broadcast.readResult
        (Public.responseAt out t w j y (I.plain k st y)) = none := by
      cases y <;> first | rfl | contradiction
    rw [responses, List.filterMap_cons, first]
    exact ih _ _ (fun z hz ↦ good z (List.mem_cons_of_mem y hz))

theorem finish_quiet (a : User m) (xs : List (User m)) (r : Nat) :
    ∀ y ∈ finish a xs r, quiet y = true := by
  intro y mem
  rcases List.mem_append.mp mem with h|h
  · obtain ⟨x,_,seen⟩ := List.mem_flatMap.mp h
    have eq := (List.mem_replicate.mp seen).2
    subst y
    rfl
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
  rfl

def parity (P : Suite) (n m : Nat) : Decisions P (n+1) m Bool where
  init _ := ⟨false,1⟩
  read b y := ⟨match Broadcast.readResult y with
    | none => b
    | some t => b ^^ t 0,6⟩
  extend b := ⟨b,1⟩
  guess b := ⟨b,1⟩

theorem fits (P : Suite) (n m : Nat) : (parity P n m).Fits 6 :=
  ⟨fun _ ↦ by change 1 ≤ 6; decide, fun _ _ ↦ le_rfl,
    fun _ ↦ by change 1 ≤ 6; decide, fun _ ↦ by change 1 ≤ 6; decide⟩

def tally (s : Bool) (ys : List (Bits (n+1))) : Bool :=
  ys.foldl (fun b y ↦ b ^^ y 0) s

theorem fold_parity (s : Bool) (ys : List (Answer P (n+1) m)) :
    fold (parity P n m) s ys = tally s (ys.filterMap Broadcast.readResult) := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih =>
    rw [fold, ih, List.filterMap_cons]
    cases h : Broadcast.readResult y <;> simp [parity,h,tally]

variable (B : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1)) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits (n+1)))
    (a : User m) (xs : List (User m)) (r : Nat)

def selected : Bool :=
  tally false ((replies B f k w ω (start a xs)).filterMap Broadcast.readResult)

theorem turn_eq :
    turns (parity P n m) B f k w ω a xs r = rounds r (selected B f k w ω a xs) := by
  rw [turns, state, fold_parity]
  rfl

theorem requests_eq : requests a xs r = start a xs ++ finish a xs r :=
  List.append_assoc ..

theorem vote_eq :
    vote (parity P n m) B f k w ω a xs r = selected B f k w ω a xs := by
  rw [vote, state, fold_parity, requests_eq, replies, responses_split,
    List.filterMap_append, discard _ _ _ _ _ _ _ (finish_quiet _ _ _), List.append_nil]
  rfl

theorem accept (good : (a :: xs).Nodup) :
    Game.Accept k true ((B.derived f).game.run (play (parity P n m) a xs r) k w ω) ↔
      0 < k ∧ k ≤ r+1 ∧ selected B f k w ω a xs = true := by
  rw [score _ _ _ _ _ _ _ _ _ good, turn_eq, vote_eq]
  cases selected B f k w ω a xs <;> simp [rounds]

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
