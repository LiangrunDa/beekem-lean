module

public import Proofs.BeeKEM.Security.LivePair
public import Proofs.BeeKEM.Security.LiveMultiCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Fork

variable {P : Suite} {n : Nat}

abbrev History (P : Suite) (n : Nat) := List (Pair.Response P n)
abbrev Judge (P : Suite) (n : Nat) := History P n → Bool
abbrev Tail (P : Suite) (n : Nat) := History P n → Strategy Bool (Pair.Response P n)

def adaptive (tail : Tail P n) : Game.Player Bool (Pair.Response P n) :=
  fun hello ↦
    .ask (.create false []) fun create ↦
    .ask (.add false true) fun add ↦
    .ask (.deliver false 2 true) fun delivered ↦
    .ask (.update false) fun a ↦
    .ask (.update true) fun b ↦
    .ask (.deliver false 3 true) fun toB ↦
    .ask (.deliver true 1 false) fun toA ↦
    tail [hello, create, add, delivered, a, b, toB, toA]

def ReadOnly : Strategy Bool (Pair.Response P n) → Prop
  | .stop _ => True
  | .ask r next =>
    (match r with
     | .challenge .. | .reveal .. => True
     | _ => False) ∧ ∀ z, ReadOnly (next z)

def request (challenge : Bool) (u : Bool) (c : Nat) : Request Bool :=
  if challenge then .challenge u c else .reveal u c

def choices (first second guess : Judge P n) : Tail P n :=
  fun history ↦
    .ask (request (first history) false 3) fun a ↦
    .ask (request (second (history ++ [a])) true 1) fun b ↦
    .stop (guess (history ++ [a, b]))

def player (guess : Judge P n) : Game.Player Bool (Pair.Response P n) :=
  adaptive fun history ↦
    .ask (.challenge false 3) fun a ↦
    .ask (.challenge true 1) fun b ↦
    .stop (guess (history ++ [a, b]))

theorem bound (guess : Judge P n) : Game.QueryBound (player guess) 9 :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ trivial

theorem choices_bound (first second guess : Judge P n) :
    Game.QueryBound (adaptive (choices first second guess)) 9 :=
  fun _ _ _ _ _ _ _ _ _ _ ↦ trivial

variable (I : Public.Inputs Bool P) (k : Nat)

def rootA : Public.Root Bool P := ⟨false, 2, Pair.tree I⟩
def rootB : Public.Root Bool P := ⟨true, 3, Pair.tree I⟩

def roots (p : Public.Root Bool P) : Prop := p = rootA I ∨ p = rootB I

theorem priorB : (Pair.updated I).tree true = Pair.tree I := by
  have view : (Pair.updated I).inbox true = {1} := by
    change (∅ : View) ∪ {1} = _
    rw [Finset.empty_union]
  rw [Public.Group.tree, view]
  exact Pair.update_tree I

theorem read_only {a : Strategy Bool (Pair.Response P n)} (ok : ReadOnly a)
    (s : Public.State Bool P) : I.FollowsRoots k (roots I) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    refine ⟨?_, fun z ↦ ih z (ok.2 z) _⟩
    have permitted := ok.1
    cases r <;> first | contradiction | trivial

theorem multi_adaptive (tail : Tail P n) (ok : ∀ h, ReadOnly (tail h)) :
    I.Multi k (adaptive tail) (roots I) := by
  refine ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ ⟨?_, fun _ ↦ ⟨?_, fun _ ↦
    ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ read_only I k (ok _) _⟩⟩⟩⟩⟩⟩⟩
  · simp only [Pair.create_step, Pair.add_step, Pair.deliver_step]
    intro _
    left
    change Public.Root.mk false 2 ((Pair.joined I).tree false) = _
    rw [Pair.joined_tree]
    rfl
  · simp only [Pair.create_step, Pair.add_step, Pair.deliver_step, Pair.update_step]
    intro _
    right
    change Public.Root.mk true 3 ((Pair.updated I).tree true) = _
    rw [priorB]
    rfl

theorem multi_choices (first second guess : Judge P n) :
    I.Multi k (adaptive (choices first second guess)) (roots I) := by
  apply multi_adaptive
  intro h
  refine ⟨?_, fun a ↦ ⟨?_, fun _ ↦ trivial⟩⟩
  · cases first h <;> trivial
  · cases second (h ++ [a]) <;> trivial

theorem multi (guess : Judge P n) : I.Multi k (player guess) (roots I) :=
  multi_adaptive I k _ fun _ ↦ ⟨trivial, fun _ ↦ ⟨trivial, fun _ ↦ trivial⟩⟩

def log : List (Query Bool) :=
  [.create false 0, .add false true 1, .deliver false 2 true,
   .update false 2, .update true 3, .deliver false 3 true, .deliver true 1 false,
   .challenge false 3 2, .challenge true 1 3]

theorem safe (dag : DAG) : BeePred dag k log := by simp [BeePred, log]

theorem two_challenges : challengeCount log = 2 := rfl

end Proofs.BeeKEM.Security.Live.Fork
