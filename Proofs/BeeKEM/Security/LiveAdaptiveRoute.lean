module

public import Proofs.BeeKEM.Security.LiveBroadcastReadout

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n : Nat} {lock : U → Bool}

abbrev Choice (U : Type) (P : Suite) (n : Nat) := U → Nat → List (Response U P n) → Bool

inductive Route (lock : U → Bool) : Request U → Request U → Prop
  | same (r : Request U) : Route lock r r
  | opened (u : U) (c : Nat) (ok : lock u = false) :
      Route lock (.challenge u c) (.reveal u c)

inductive Edit (lock : U → Bool) : Query U → Query U → Prop
  | same (q : Query U) : Edit lock q q
  | opened (u : U) (c i : Nat) (ok : lock u = false) :
      Edit lock (.challenge u c i) (.reveal u c)

def choose (lock : U → Bool) (read : Choice U P n) (hist : List (Response U P n)) :
    Request U → Request U
  | .challenge u c => if lock u || read u c hist then .challenge u c else .reveal u c
  | r => r

theorem chosen (lock : U → Bool) (read : Choice U P n) (hist : List (Response U P n))
    (r : Request U) : Route lock r (choose lock read hist r) := by
  cases r <;> try exact .same _
  rw [choose]
  split
  · exact .same _
  · rename_i h
    exact .opened _ _ (by simp at h; exact h.1)

def execute (lock : U → Bool) (read : Choice U P n) (tail : Tail U P n) :
    List (Request U) → Tail U P n
  | [] => tail
  | r :: rs => fun hist ↦ .ask (choose lock read hist r) fun z ↦
      execute lock read tail rs (hist ++ [z])

theorem execute_within (lock : U → Bool) (read : Choice U P n) {tail : Tail U P n}
    {q : Nat} (limited : ∀ hs, (tail hs).Within q) (rs : List (Request U))
    (hist : List (Response U P n)) : (execute lock read tail rs hist).Within (q + rs.length) := by
  induction rs generalizing hist with
  | nil => exact limited _
  | cons r rs ih => exact fun _ ↦ ih _

section Branch

variable {Ω S A : Type} (G : Game U Ω S (Response U P n)) (k : Nat) (w : Nat → Bool) (ω : Ω)
    (lock : U → Bool) (read : Choice U P n) (select : List (Response U P n) → A)
    (tail : A → List (Request U)) (judge : Round.Judge U P n)

def after (select : List (Response U P n) → A) (tail : A → List (Request U))
    (judge : Round.Judge U P n) : Tail U P n := fun hist ↦
  perform (fun hs ↦ .stop (judge hs)) (tail (select hist)) hist

theorem freeze (st : S) (j : Nat) (rs : List (Request U)) (hs : List (Response U P n)) :
    let plan := execute lock read (after select tail judge) rs hs
    ∃ fixed prior, List.Forall₂ (Route lock) rs fixed ∧
      let path := perform (fun h ↦ .stop (judge h)) (fixed ++ tail (select prior)) hs
      G.execute k ω w j st plan = G.execute k ω w j st path ∧
      G.finish k ω w j st plan = G.finish k ω w j st path := by
  induction rs generalizing st j hs with
  | nil => exact ⟨[], hs, .nil, rfl, rfl⟩
  | cons r rs ih =>
    let req := choose lock read hs r
    let a := G.call k ω st req (if req.cost = 0 then none else some (w j))
    obtain ⟨fixed, prior, route, run, final⟩ := ih a.state (j+req.cost) (hs ++ [a.reply])
    exact ⟨req :: fixed, prior, .cons (chosen ..) route,
      congrArg (fun t : Transcript U ↦ t.record req a) run, final⟩

end Branch

section Public

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    {rs fixed : List (Request U)} {qs : List (Query U)} {s d : Public.State U P}

theorem Route.state {r y : Request U} (h : Route lock r y) (s : Public.State U P) :
    (I.plain k s r).state = (I.plain k s y).state := by
  cases h <;> rfl

theorem Route.edit {r y : Request U} (h : Route lock r y) (s : Public.State U P) :
    Edit lock (r.record (I.plain k s r)) (y.record (I.plain k s y)) := by
  cases h with
  | same => exact .same _
  | opened _ _ ok => exact .opened _ _ _ ok

theorem route_record (route : List.Forall₂ (Route lock) rs fixed) (s : Public.State U P) :
    feed I k s rs = feed I k s fixed ∧
      List.Forall₂ (Edit lock) (record I k s rs) (record I k s fixed) := by
  induction route generalizing s with
  | nil => exact ⟨rfl, .nil⟩
  | cons h _ ih =>
    simp only [feed, List.foldl_cons, record, h.state I k s]
    exact ⟨(ih _).1, .cons (h.edit I k s) (ih _).2⟩

omit [DecidableEq U] in
private theorem extended (h : List.Forall₂ (Route lock) rs fixed) (tail : List (Request U)) :
    List.Forall₂ (Route lock) (rs ++ tail) (fixed ++ tail) := by
  induction h with
  | nil =>
    induction tail with
    | nil => exact .nil
    | cons r _ ih => exact .cons (.same r) ih
  | cons first _ ih => exact .cons first ih

theorem routed (route : List.Forall₂ (Route lock) rs fixed) (tail : List (Request U))
    (trace : Run I k s (rs ++ tail) d qs) :
    ∃ ys, Run I k s (fixed ++ tail) d ys ∧ List.Forall₂ (Edit lock) qs ys := by
  obtain ⟨eq, ok⟩ := route_record I k (extended route tail) s
  rw [trace.log] at ok
  exact ⟨_, ⟨eq.symm.trans trace.state, rfl⟩, ok⟩

end Public

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
