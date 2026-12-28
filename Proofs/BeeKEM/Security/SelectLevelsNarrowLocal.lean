module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open LateKeys (History)

variable (C : Actor U (Response U P n) σ)

def Local (q c b : Nat) : Prop :=
  ∀ d v s, History C d v s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ (z : Snapshot U P) (l : List (P.PK × P.SK)), l.map Prod.fst = z.held.map Prod.fst →
      (min b z.held.length ≤ LateKeys.rotations v.log z.seen x c → l.take b = z.held.take b) →
      (C.resume s (.inl (.snapshot {z with held := l}))).value =
        (C.resume s (.inl (.snapshot z))).value

def Latest (q c : Nat) : Prop :=
  ∀ d v s, History C d v s → d < q → ∀ x, (C.move s).value = .inr (.compromise x) →
    ∀ (z : Snapshot U P) (l : List (P.PK × P.SK)), l.map Prod.fst = z.held.map Prod.fst →
      (0 < LateKeys.rotations v.log z.seen x c → l.head? = z.held.head?) →
      (C.resume s (.inl (.snapshot {z with held := l}))).value =
        (C.resume s (.inl (.snapshot z))).value

def Respects (c b : Nat) (A : Veil.Player U P n) : Prop := ∀ fill : P.SK, player fill c b A = A

variable {C} {c b : Nat} {s : σ} {v : Observe.State U} {r : Request U}

theorem Latest.local (ok : Latest C q c) : Local C q c 1 := by
  intro d v s reach lt x go z l keys same
  apply ok d v s reach lt x go z l keys
  intro pos
  simpa only [List.head?_take,one_ne_zero,ite_false] using
    congrArg List.head? (same ((min_le_left _ _).trans pos))

theorem of_public (ok : Redact.PublicOnly C q) : Local C q c b :=
  fun d _ s reach lt x go z l keys _ ↦ ok d s reach.reached lt x go z l keys

theorem kept {X Y : Type} (fill : Y) (b : Nat) (l : List (X × Y)) :
    (Redact.cover fill b l).take b = l.take b := by
  rcases le_total b l.length with le|le
  · rw [Redact.cover,List.take_append_of_le_length (by simp [le]),List.take_take,min_self]
  rw [Redact.finished _ _ _ le]

theorem Local.response (ok : Local C q c b) (reach : History C d v s)
    (lt : d < q) (go : (C.move s).value = .inr r) (fill : P.SK) (y : Response U P n) :
    (C.resume s (deliver fill c b v r y)).value = (C.resume s y).value := by
  cases r with
  | compromise x =>
    rcases y with y|y
    · cases y with
      | snapshot z =>
        rw [deliver]
        apply ok d v s reach lt x go z _ (Redact.keys _ _ _)
        intro pass
        simpa only [width,pass,ite_true] using kept fill b z.held
      | _ => rfl
    · rfl
  | _ => rfl

theorem Local.compile (ok : Local C q c b) (reach : History C d v s)
    (room : d+j ≤ q) (fill : P.SK) :
    adapt fill c b v (C.compile j s) = C.compile j s := by
  induction j generalizing d v s with
  | zero => rfl
  | succ j ih =>
    rw [Actor.compile]
    cases go : (C.move s).value with
    | inl => rfl
    | inr r =>
      dsimp only [adapt]
      congr 1
      funext y
      rw [ok.response reach (by omega) go]
      exact ih (.after reach go y) (by omega)

theorem Local.respects (ok : Local C q c b) : Respects c b (C.player q) :=
  fun fill ↦ funext fun y ↦ ok.compile (.start y) (Nat.zero_add q).le fill

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow
