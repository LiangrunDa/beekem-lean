module

public import Proofs.BeeKEM.Security.LotteryCostScript

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Script

open Cost.Exposed (AnswerTo)

variable {P : Suite} {m n q : Nat}
variable (T : TableCode m n q) (tags : Tags P q)

def interpret : Nat → State P m n q → Strategy (User m) (AnswerTo (User m) P n)
  | 0, s => .stop (Meter.Actor.final (chosen T tags s).command.move)
  | d+1, s =>
    let part := chosen T tags s
    match part.command.move with
    | .inl b => .stop b
    | .inr req => .ask req (fun y ↦ interpret d (part.next,y::s.2))

theorem compile_eq (fuel : Nat) (s : State P m n q) :
    (code T tags).compile fuel s = interpret T tags fuel s := by
  induction fuel generalizing s with
  | zero => simp only [Meter.Actor.compile, interpret, code, next_value]
  | succ d ih =>
    rw [Meter.Actor.compile, interpret]
    simp only [code, next_value] at ih ⊢
    cases (chosen T tags s).command.move <;> simp only [ih]

theorem player_eq (y : AnswerTo (User m) P n) :
    (code T tags).player (q+1) y = interpret T tags (q+1) (0,[y]) :=
  compile_eq T tags _ _

abbrev Flags (m : Nat) := Vector Bool (m+1)

variable (f : Flags m)

def permits : Command m q → Bool
  | .create u | .add _ u | .update u => f.get u
  | .compromise u => !(f.get u)
  | _ => true

def valid : Bool :=
  (List.finRange (q+2)).all fun pc ↦
    permits f (T.get pc).yes.command && permits f (T.get pc).no.command

def complies : Query (User m) → Bool
  | .create u _ | .add _ u _ | .update u _ => f.get u
  | .compromise u _ => !(f.get u)
  | _ => true

theorem complies_record {S R : Type} (a : Answer S R) {c : Command m q}
    {r : Request (User m)} (ok : permits f c = true) (step : c.move = .inr r) :
    complies f (r.record a) = true := by
  cases c <;> simp only [Command.move, Sum.inr.injEq, reduceCtorEq] at step <;>
    subst r <;> exact ok

theorem valid_chosen (ok : valid T f = true) (s : State P m n q) :
    permits f (chosen T tags s).command = true := by
  simp only [valid, List.all_eq_true, List.mem_finRange, forall_true_left, Bool.and_eq_true] at ok
  have h := ok s.1
  simp only [chosen]
  split
  · exact h.1
  · exact h.2

def Respects (t : Transcript (User m)) : Prop := ∀ a ∈ t.log, complies f a = true

variable {Ω S : Type} (G : Game (User m) Ω S (AnswerTo (User m) P n))
    (k : Nat) (w : Nat → Bool) (ω : Ω)

theorem execute (ok : valid T f = true) (j fuel : Nat) (s : State P m n q) (st : S) :
    Respects f (G.execute k ω w j st (interpret T tags fuel s)) := by
  induction fuel generalizing j s st with
  | zero => simp [interpret, Respects, Game.execute]
  | succ d ih =>
    rw [interpret]
    dsimp only
    split
    · simp [Respects, Game.execute]
    · rename_i r request
      intro a mem
      rcases List.mem_cons.mp mem with same | tail
      · subst a
        exact complies_record f _ (valid_chosen T tags f ok s) request
      · exact ih _ _ _ a tail

theorem respects (ok : valid T f = true) :
    Respects f (G.run ((code T tags).player (q+1)) k w ω) := by
  simp only [Game.run, player_eq]
  exact execute T tags f G k w ω ok _ _ _ _

def profiles (q : Nat) : Sharing.Profiles m q 2 := fun _ r ↦
  if r = 0 then ⟨Sum.elim f.get (fun _ ↦ true),fun _ ↦ none⟩
    else ⟨fun _ ↦ false, some⟩

def generator (q : Nat) := Retry.layout (profiles f q) (by decide)

def preferred (i : Slot q) : Mask m q :=
  Cover.mask i (Sum.elim f.get (fun _ ↦ true))

theorem primary (i : Slot q) (x : Fin (m+1+(q+1)) → Bool) :
    (generator f q).build i 0 x = preferred f i := rfl

variable {f} {t : Transcript (User m)}

theorem Respects.rostered (ok : Respects f t) (i : Slot q) :
    (preferred f i).Rostered t.dag t.log := by
  intro l sel
  have le : l ≤ i := Cover.prior sel
  constructor
  · intro x entered
    obtain ⟨_,_,_,yes,_⟩ := entered.1
    rcases yes with hc | ⟨_,_,_,ha⟩
    · exact ok _ hc
    · exact ok _ ha
  · intro j edge
    have lt := edge.lt.trans_le le
    simp [preferred, Cover.mask, lt.ne, lt]

theorem Respects.wallet (ok : Respects f t) (k : Nat) (i : Slot q) :
    (preferred f i).OutsideWallet t.log k := by
  intro x s leak
  have mark : f.get x = false := by simpa [complies] using ok _ leak
  constructor
  · intro yes
    exact (Bool.false_ne_true (mark.symm.trans yes)).elim
  · intro j _ _ up
    exact (Bool.false_ne_true (mark.symm.trans (ok _ up))).elim

theorem Respects.passes (ok : Respects f t) (k q : Nat) : clear q k t = true := by
  apply (clear_iff t).mpr
  intro i _
  apply (Scan.outsideWallet_iff).mp
  exact (Scan.walletClear_iff).mpr ⟨_,(generator f q).active i 0 (fun _ ↦ false),
    ok.rostered i,ok.wallet k i⟩

theorem Respects.supports (ok : Respects f t) (i : Slot q) (k : Nat) :
    (generator f q).Supports i k t 0 := by
  refine ⟨0,∅,fun _ ↦ false,by simp,fun x _ ↦ ?_⟩
  rw [primary,Scan.walletRule_iff]
  exact ⟨ok.rostered i,ok.wallet k i⟩

theorem Respects.rich (ok : Respects f t) (k q : Nat) :
    Retry.Rich (generator f q).menu k t 2 := by
  simpa using (generator f q).rich k t (d := 0) (fun i _ ↦ ok.supports i k)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Script
