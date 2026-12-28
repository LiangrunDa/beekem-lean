module

public import Proofs.BeeKEM.Security.GeneralGateBoth

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Gate

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n : Nat} (check : Nat → Nat → P.PK → Bool)

def Pass (op : Nat) (m : Patch P) : Prop :=
  ∀ j v, m.layers.reverse[j]? = some v → ∀ p ∈ v.boxes.map Prod.fst, check op j p = true

def inspect (op : Nat) (m : Patch P) : Bool :=
  m.layers.reverse.zipIdx.all fun z ↦ (z.1.boxes.map Prod.fst).all (check op z.2)

theorem inspect_iff (op : Nat) (m : Patch P) :
    inspect check op m = true ↔ Pass check op m := by
  simp only [inspect, Pass, List.all_eq_true, List.mem_zipIdx_iff_getElem?]
  exact ⟨fun ok j v ↦ ok (v, j), fun ok z ↦ ok z.2 z.1⟩

def pass (r : Request U) (y : Archive.Response U P n) : Bool :=
  match r with
  | .update _ =>
    match y with
    | .inl (.published _ entry) =>
      match entry.msg with
      | .update _ m _ => inspect check entry.id m
      | _ => true
    | _ => true
  | _ => true

def guard : Strategy U (Archive.Response U P n) → Strategy U (Archive.Response U P n)
  | .stop b => .stop b
  | .ask r next => .ask r fun y ↦
    if pass check r y then guard (next y) else .stop false

def player (A : Game.Player U (Archive.Response U P n)) : Game.Player U (Archive.Response U P n) :=
  fun y ↦ guard check (A y)

theorem within {a : Strategy U (Archive.Response U P n)} {q : Nat} (h : a.Within q) :
    (guard check a).Within q := by
  induction a generalizing q with
  | stop => trivial
  | ask r next ih =>
    cases q with
    | zero => contradiction
    | succ q =>
      rw [guard]
      intro y
      dsimp only
      split
      · exact ih y (h y)
      · trivial

theorem queries {A : Game.Player U (Archive.Response U P n)} {q : Nat}
    (h : Game.QueryBound A q) : Game.QueryBound (player check A) q :=
  fun y ↦ within check (h y)

theorem guard_commute (known : P.PK → Bool) (a : Strategy U (Archive.Response U P n)) :
    guard check (Screen.guard known a) = Screen.guard known (guard check a) := by
  induction a with
  | stop => rfl
  | ask r next ih =>
    rw [guard, Screen.guard, guard, Screen.guard]
    congr 1
    funext y
    split_ifs
    · exact ih y
    · rfl
    · rfl
    · rfl

theorem commute (known : P.PK → Bool) (A : Game.Player U (Archive.Response U P n)) :
    player check (Screen.player known A) = Screen.player known (player check A) :=
  funext fun y ↦ guard_commute check known (A y)

theorem pass_relay (g : Nat → Bits n → Bits n) (r : Request U)
    (b : Bool) (op : Nat) (y : Archive.Response U P n) :
    pass check r (Public.relay g r b op y) = pass check r y := by
  cases r <;> rfl

variable [DecidableEq U]

def Passed (y : Sample U P) : Prop :=
  ∀ i ∈ y.seen, ∀ u m ds, y.net.msg i = .update u m ds → Pass check i m

theorem redirect (I : Public.Inputs U P) (g : Nat → Bits n → Bits n) (k : Nat)
    (w : Nat → Bool) (s : Public.State U P) (j : Nat) (a : Strategy U (Archive.Response U P n)) :
    Public.redirect I g k w s j (guard check a) =
      guard check (Public.redirect I g k w s j a) := by
  induction a generalizing s j with
  | stop => rfl
  | ask r next ih =>
    rw [guard, Public.redirect, Public.redirect, guard]
    dsimp only
    congr 1
    funext y
    rw [pass_relay]
    split
    · exact ih _ _ _
    · rfl

theorem adapt (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (x : Ω) (w : Nat → Bool)
    (A : Game.Player U (Archive.Response U P n)) :
    D.adapt f k x w (player check A) = player check (D.adapt f k x w A) :=
  funext fun y ↦ redirect check (D.publicInputs x) (f x) k w (none, ∅) 0 (A y)

theorem follows {I : Public.Inputs U P} {a : Strategy U (Archive.Response U P n)}
    {k : Nat} {s : Public.State U P} {roots : Public.Root U P → Prop} {give : U → P.PK → Prop}
    (many : I.FollowsOpen k roots give s a) : I.FollowsOpen k roots give s (guard check a) := by
  induction a generalizing s with
  | stop => trivial
  | ask r next ih =>
    rw [guard]
    refine ⟨many.1, ?_⟩
    intro y
    dsimp only
    split
    · exact ih y (many.2 y)
    · trivial

theorem openMulti {I : Public.Inputs U P} {A : Game.Player U (Archive.Response U P n)}
    {k : Nat} {roots : Public.Root U P → Prop} {give : U → P.PK → Prop}
    (many : I.OpenMulti k A roots give) : I.OpenMulti k (player check A) roots give :=
  follows check many

theorem pass_plan_iff (op : Nat) {t : Tree U P} (ht : t.Perfect)
    (K : Keys P) (u : U) (τ : Tape P) :
    Pass check op (t.plan K u τ).path ↔
      ∀ j < t.depth, ∀ p ∈ layerPeers t u τ j, check op j p = true := by
  constructor
  · intro ok j lt p mem
    exact ok j _ (plan_layer ht K u τ lt) p
      (by simpa [Version.wrap, Function.comp_def] using mem)
  · intro ok j v index p used
    have lt := (List.getElem?_eq_some_iff.mp index).choose
    rw [List.length_reverse, Tree.plan_length ht] at lt
    obtain rfl := Option.some.inj (index.symm.trans (plan_layer ht K u τ lt))
    exact ok j lt p (by simpa [Version.wrap, Function.comp_def] using used)

theorem passed_iff (y : Sample U P) :
    Passed check y ↔ ∀ i ∈ y.seen, ∀ u τ, y.ops i = .update u τ →
      let t := y.net.materialize (y.net.dag.past i)
      ∀ j < t.depth, ∀ p ∈ layerPeers t u τ j, check i j p = true := by
  constructor
  · intro ok i hi u τ up
    apply (pass_plan_iff check i (materialize_fits _ _).perfect y.keys u τ).mp
    exact ok i hi u _ _ (by rw [(y.honest i hi).2, up, Action.send])
  · intro ok i hi u m ds sent
    rw [(y.honest i hi).2] at sent
    cases eq : y.ops i with
    | update a τ =>
      rw [eq, Action.send] at sent
      obtain ⟨rfl, rfl, rfl⟩ := Message.update.inj sent
      exact (pass_plan_iff check i (materialize_fits _ _).perfect y.keys a τ).mpr (ok i hi a τ eq)
    | _ => rw [eq] at sent; contradiction

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Gate
