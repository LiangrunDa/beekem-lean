module

public import Proofs.BeeKEM.Security.LiveAgreementReading

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}

variable {p v : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}
    {z z' : Bits n}

theorem via_call (r : Request U) (b : Bool) :
    D.controller.Step st.1 ((D.derived f).game.call k ω st r (resulting r b)).state.1 := by
  rw [resulting,(D.derived_step f k ω st r b).1]
  exact ⟨k,ω,st.2,r,b,rfl⟩

theorem at_frame (mem : v ∈ frames (D.derived f).game k ω w j st a) :
    Relation.ReflTransGen D.controller.Step st.1 v.before.1 := by
  induction a generalizing st j with
  | stop => contradiction
  | ask r next ih =>
    rw [frames] at mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst v
      exact .refl
    exact .head (via_call r (w j)) (ih _ rest)

theorem to_frame (part : frames (D.derived f).game k ω w j st a = pre ++ v :: tail)
    (mem : p ∈ pre) :
    Relation.ReflTransGen D.controller.Step p.answer.state.1 v.before.1 := by
  induction pre generalizing st j a with
  | nil => contradiction
  | cons head pre ih =>
    cases a with
    | stop => contradiction
    | ask r next =>
      rw [frames,List.cons_append] at part
      have rest := (List.cons.inj part).2
      rcases List.mem_cons.mp mem with first | old
      · subst p
        rw [← (List.cons.inj part).1]
        apply at_frame (f := f) (k := k) (ω := ω) (w := w) (j := j+r.cost) (a := next _)
        rw [rest]
        exact List.mem_append_right _ List.mem_cons_self
      exact ih rest old

def Fetched (D : Data U Ω P n) (v : Frame U Ω P n) : Prop :=
  ∃ u c raw, D.controller.read v.before.1 u c = some raw ∧
    v.before.1.1.index u c = some v.answer.op ∧
    (D.controller.fetch v.before.1 u c).state = v.answer.state.1

theorem fetching (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    ans.reply = .inr (some z) → Fetched D ⟨st,r,b,ans⟩ := by
  cases r with
  | challenge u c =>
    intro ans got
    have eq := (D.derived_challenge f k ω st u c b).symm.trans got
    obtain ⟨raw,read,_⟩ := Option.map_eq_some_iff.mp (Sum.inr.inj eq)
    obtain ⟨_,i,_,idx,_⟩ := Controller.read_iff.mp
      (show D.controller.read st.1 u c = some raw from read)
    refine ⟨u,c,raw,read,?_,?_⟩
    · change D.controller.index st.1.1 u c = some ans.op
      rw [show ans.op = (D.controller.index st.1.1 u c).getD 0 from by cases b <;> rfl,idx]
      rfl
    cases b <;> rfl
  | reveal u c =>
    intro ans got
    have eq := (D.derived_reveal f k ω st u c).symm.trans got
    obtain ⟨raw,read,_⟩ := Option.map_eq_some_iff.mp (Sum.inr.inj eq)
    obtain ⟨_,i,_,idx,_⟩ := Controller.read_iff.mp
      (show D.controller.read st.1 u c = some raw from read)
    refine ⟨u,c,raw,read,?_,rfl⟩
    change D.controller.index st.1.1 u c = some ((D.controller.index st.1.1 u c).getD 0)
    rw [idx]
    rfl
  | _ => intro ans got; contradiction

theorem fetched (mem : v ∈ frames (D.derived f).game k ω w j st a)
    (got : v.answer.reply = .inr (some z)) : Fetched D v := by
  induction a generalizing j st with
  | stop => contradiction
  | ask r next ih =>
    rw [frames] at mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst v
      exact fetching (D := D) (f := f) (k := k) (ω := ω) (st := st) r (w j) got
    exact ih _ rest

theorem once (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (mem : p ∈ pre) (first : p.answer.reply = .inr (some z))
    (second : v.answer.reply = .inr (some z')) : p.answer.op ≠ v.answer.op := by
  unfold journal at part
  dsimp only at part
  have past := to_frame part mem
  have left := List.mem_append_left (v :: tail) mem
  have right := List.mem_append_right pre (List.mem_cons_self (a := v) (l := tail))
  rw [← part] at left right
  obtain ⟨u,c,_,read,idx,eq⟩ := fetched left first
  obtain ⟨u',c',_,read',idx',_⟩ := fetched right second
  rw [← eq] at past
  obtain ⟨i,old,later⟩ := Data.read_once read
  obtain rfl := Option.some.inj (old.symm.trans idx)
  intro h
  rw [← h] at idx'
  have empty := ((later _ past).2.2 _ _ idx').2
  rw [empty] at read'
  contradiction

theorem raw_once (part : journal D.controller.source.game k ω w A = pre ++ v :: tail)
    (mem : p ∈ pre) (first : p.answer.reply = .inr (some z))
    (second : v.answer.reply = .inr (some z')) : p.answer.op ≠ v.answer.op := by
  rw [← D.original] at part
  exact once part mem first second

end Proofs.BeeKEM.Security.Live.Agreement
