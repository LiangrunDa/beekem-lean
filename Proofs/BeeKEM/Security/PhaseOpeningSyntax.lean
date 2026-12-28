module

public import Proofs.BeeKEM.Security.PhaseRenewStep
public import Proofs.BeeKEM.Security.PhaseOpeningTime

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n : Nat}

inductive Note (U : Type) where
  | invite (x : U)
  | update (x : U)
  | compromise (x : U)
  | other
  deriving DecidableEq

def note : Query U → Note U
  | .add _ b (_+1) => .invite b
  | .update a (_+1) => .update a
  | .compromise x _ => .compromise x
  | _ => .other

theorem invite {a b : U} {j : Nat} (pos : 0 < j) : note (.add a b j) = .invite b := by
  cases j
  · contradiction
  · rfl

theorem update {a : U} {j : Nat} (pos : 0 < j) : note (.update a j) = .update a := by
  cases j
  · contradiction
  · rfl

theorem updated {a : U} {r : Query U} (hit : note r = .update a) :
    ∃ j, 0 < j ∧ r = .update a j := by
  cases r with
  | update u j =>
    cases j with
    | zero => contradiction
    | succ j => exact ⟨_,Nat.succ_pos j,by rw [Note.update.inj hit]⟩
  | add _ _ j => cases j <;> contradiction
  | _ => contradiction

def label (r : Request U) (y : Archive.Response U P n) : Note U :=
  match r with
  | .add _ x => if y.elim Diary.number (fun _ ↦ 0) = 0 then .other else .invite x
  | .update x => if y.elim Diary.number (fun _ ↦ 0) = 0 then .other else .update x
  | .compromise x => .compromise x
  | _ => .other

theorem label_eq [DecidableEq U] (B : Diary.Book U) (r : Request U) (y : Archive.Response U P n) :
    label r y = note (Diary.observe B r y) := by
  cases r with
  | add | update =>
    simp only [label,Diary.observe,Request.record]
    cases y.elim Diary.number (fun _ ↦ 0) <;> rfl
  | _ => rfl

structure Split (x : U) (pre post : List (Note U)) : Prop where
  single : ∀ a, Note.compromise a ∈ pre → a = x
  first : ∀ a, Note.invite a ∉ pre
  stayed : Note.invite x ∉ post
  later : ∀ a, Note.compromise a ∉ post

def Legal (path : List (Note U)) : Prop :=
  (∀ a, Note.compromise a ∉ path) ∨
  ∃ x pre post, path = pre ++ Note.update x :: post ∧ Split x pre post

def Follows (pre : List (Note U)) : Strategy U (Archive.Response U P n) → Prop
  | .stop b => b = true → Legal pre
  | .ask r next => ∀ y, Follows (pre ++ [label r y]) (next y)

def Allowed (A : Game.Player U (Archive.Response U P n)) : Prop :=
  ∀ initial, Follows [] (A (.inl (.ready initial)))

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
  (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem Follows.trace {pre : List (Note U)} {a : Strategy U (Archive.Response U P n)}
    (ok : Follows pre a) (j : Nat) (st : Archive.Machine U Ω P) :
    let t := (D.derived f).game.execute k ω w j st a
    t.guess = true → Legal (pre ++ t.log.map note) := by
  induction a generalizing pre j st with
  | stop b => simpa only [Follows,Game.execute,List.map_nil,List.append_nil] using ok
  | ask r next ih =>
    let v := (D.derived f).game.call k ω st r (if r.cost = 0 then none else some (w j))
    have tag : label r v.reply = note (r.record v) :=
      (label_eq (Diary.book st.1.1) r v.reply).trans
        (congrArg note (Diary.step D k r f ω st (w j)).2)
    have rest := ih v.reply (ok v.reply) (j+r.cost) v.state
    simp only [Game.execute,Transcript.record,List.map_cons]
    simpa only [List.append_assoc,List.singleton_append,tag] using rest

theorem Allowed.log {A : Game.Player U (Archive.Response U P n)} (ok : Allowed A) :
    let t := (D.derived f).game.run A k w ω
    t.guess = true → Legal (t.log.map note) :=
  Follows.trace D f k w ω (ok (D.initial ω.1)) 0 ((D.derived f).game.init k ω).1

end Opening
end Proofs.BeeKEM.Security.Live.Phase
