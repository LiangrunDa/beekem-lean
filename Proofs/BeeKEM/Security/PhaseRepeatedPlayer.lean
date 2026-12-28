module

public import Proofs.BeeKEM.Security.PhaseRepeatedStart

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def digit : Answer U P (n+1) → Bool
  | .inr (some z) => z 0
  | _ => false

def mix (v : Bool) (y : Answer U P (n+1)) := v ^^ digit y

def walk (next : Bool → Play U P (n+1)) : List (Request U) → Bool → Play U P (n+1)
  | [], v => next v
  | r :: rs, v => .ask r fun y ↦ walk next rs (mix v y)

inductive Rounds where
  | done (guess : Bool)
  | again (wait : Nat) (next : Bool → Rounds)

def block (a : U) (d r : Nat) : List (Request U) :=
  steps a r ++ [.compromise a] ++ request a (d+r)

def continueAt (a : U) : Rounds → Nat → Play U P (n+1)
  | .done b, _ => .stop b
  | .again r next, d => walk (fun b ↦ continueAt a (next b) (d+r+1)) (block a d r) false

def actor (a b : U) (xs : List U) (choose : Bool → Rounds) : Player U P (n+1) :=
  fun _ ↦ walk (fun z ↦ continueAt a (choose z) (xs.length+6)) (firstPhase a b xs) false

theorem walk_reads (next : Bool → Play U P (n+1)) (ok : ∀ z, Each 1 (next z))
    (rs : List (Request U)) (v : Bool) : Each 1 (walk next rs v) := by
  induction rs generalizing v with
  | nil => exact ok _
  | cons r rs ih =>
    rw [walk, Each]
    refine ⟨fun _ _ z _ ↦ ⟨{0},by simp,?_⟩,fun _ ↦ ih _⟩
    intro w same
    simp only [mix,digit,same _ (Finset.mem_singleton_self _)]

theorem continue_reads (a : U) (L : Rounds) (d : Nat) :
    Each 1 (continueAt (P := P) (n := n) a L d) := by
  induction L generalizing d with
  | done => trivial
  | again r next ih =>
    rw [continueAt]
    exact walk_reads _ (fun z ↦ ih z _) _ _

theorem reads (a b : U) (xs : List U) (choose : Bool → Rounds) :
    ReadsEach (actor (P := P) (n := n) a b xs choose) 1 :=
  fun _ ↦ walk_reads _ (fun _ ↦ continue_reads ..) _ _

def Rounds.cost : Rounds → Nat
  | .done _ => 0
  | .again r next => r+3 + max (next false).cost (next true).cost

def prefixCost (l : Nat) := 12 + 4*l + l*(l+1)/2

def budget (l : Nat) (choose : Bool → Rounds) :=
  prefixCost l + max (choose false).cost (choose true).cost

theorem walk_bound (next : Bool → Play U P (n+1)) (ok : ∀ z, (next z).Within q)
    (rs : List (Request U)) (v : Bool) : (walk next rs v).Within (rs.length+q) := by
  induction rs generalizing v with
  | nil => rw [List.length_nil,Nat.zero_add]; exact ok _
  | cons r rs ih =>
    rw [List.length_cons,Nat.succ_add]
    exact fun _ ↦ ih _

theorem continue_bound (a : U) (L : Rounds) (d : Nat) :
    (continueAt (P := P) (n := n) a L d).Within L.cost := by
  induction L generalizing d with
  | done => trivial
  | again r next ih =>
    have len : (block a d r).length = r+3 := by simp [block,steps,request]
    rw [continueAt,Rounds.cost,←len]
    exact walk_bound _ (fun z ↦ (ih z _).mono (by cases z <;> simp)) _ _

theorem prefix_length (a b : U) (xs : List U) :
    (firstPhase a b xs).length = prefixCost xs.length := by
  simp only [firstPhase, List.length_append, Growing.setup_length, pair, request, exchange,
    sendTo, List.length_map, List.length_cons, List.length_nil, prefixCost]
  omega

theorem query_bound (a b : U) (xs : List U) (choose : Bool → Rounds) :
    Game.QueryBound (actor (P := P) (n := n) a b xs choose) (budget xs.length choose) := by
  intro y
  rw [budget,← prefix_length a b]
  exact walk_bound _ (fun z ↦ (continue_bound _ (choose z) _).mono (by cases z <;> simp)) _ _

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
