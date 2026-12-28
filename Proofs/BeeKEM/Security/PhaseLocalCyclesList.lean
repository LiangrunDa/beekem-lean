module

public import Proofs.BeeKEM.Security.PhaseLocalCyclesDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace LocalCycles

open Growing Live.Wave Wide Wide.Select Wide.Select.Common.Pack

variable {m n k r e j o c d : Nat} {P : Suite}
    {a b x y u : User m} {xs work : List (User m)}
    {t w : Row (User m)} {rows : List (Row (User m))}
    {g : DAG} {s : View} {qs pre post : List (Query (User m))}

open IdealSecret

variable {users : List (User m)} {h : Public.Group (User m) P} {C : User m → Nat}
  {used : Finset (User m × Nat)} {msg : Observe P n m}

def exposedUser : Query (User m) → Option (User m)
  | .compromise x _ => some x
  | _ => none

def names (T : Transcript (User m)) := T.log.filterMap exposedUser

theorem start_empty (good : (a :: b :: xs).Nodup) :
    (startLog a b xs).filterMap exposedUser = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro z hz
  rcases setup_or_new hz with setup | rfl | rfl | ⟨_,rfl⟩ <;> try rfl
  have := early good _ setup
  cases z <;> first | contradiction | rfl

theorem entries_single (t : Row (User m)) (r : Nat) :
    (t.entries r).filterMap exposedUser = [t.who] := by
  have blank : (turns t.who t.op r).filterMap exposedUser = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro z mem
    obtain ⟨_,_,rfl⟩ := turns_only _ _ _ mem
    rfl
  rw [Row.entries,List.filterMap_append,blank]
  rfl

theorem listed (rows : List (Row (User m))) (r : Nat) :
    (records r rows).filterMap exposedUser = rows.map Row.who := by
  induction rows with
  | nil => rfl
  | cons t rows ih =>
    change (t.entries r ++ records r rows).filterMap _ = _
    rw [List.filterMap_append,entries_single,ih]
    rfl

theorem Reached.names_eq {T : Transcript (User m)} (all : Reached a b xs r work T) :
    names T = work := by
  obtain ⟨rows,rfl,log,track⟩ := all
  rw [names,log,history,List.filterMap_append,start_empty track.good,listed,List.nil_append]

theorem Reached.unique {ys : List (User m)} {T : Transcript (User m)}
    (h : Reached a b xs r work T) (other : Reached a b xs r ys T) : work = ys :=
  h.names_eq.symm.trans other.names_eq

def pattern (d : Nat) (who : Nat → User m) : List (User m) :=
  List.ofFn fun i : Fin d ↦ who i

theorem selected_iff (pick : Picker users n) (ys : Nat → Bits n) (who : Nat → User m) (d : Nat) :
    choices pick ys 0 d = pattern d who ↔ ∀ i < d, (pick (ys i)).val = who i := by
  simp only [choices,pattern,Nat.zero_add,List.ofFn_inj,funext_iff,Fin.forall_iff]

def Outcome (d : Nat) (who : Nat → User m) (b : Bool) (T : Transcript (User m)) : Prop :=
  names T = pattern d who ∧ T.guess = b

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (good : (a :: b :: xs).Nodup) (k r d : Nat)
    (pick : Picker (a :: b :: xs) n) (vote : Bits n → Bool)

include good

theorem outcome_iff (z : Ω) (ys : Nat → Bits n) (who : Nat → User m) (v : Bool) :
    Outcome d who v ((D.derived f).game.run (lottery a b xs r d pick vote) k
      (fun _ ↦ false) (z,ys)) ↔
    (∀ i < d, (pick (ys i)).val = who i) ∧ vote (ys d) = v := by
  obtain ⟨path,last⟩ := ideal_path k ys r d pick vote good D f z
  rw [Outcome,path.names_eq,last,selected_iff]

theorem accepted_iff (z : Ω) (ys : Nat → Bits n) :
    Game.Accept k true ((D.derived f).game.run (lottery a b xs r d pick vote) k
      (fun _ ↦ false) (z,ys)) ↔ (d = 0 ∨ 0 < k ∧ k ≤ r) ∧ vote (ys d) = true := by
  obtain ⟨path,last⟩ := ideal_path k ys r d pick vote good D f z
  rw [Game.Accept,path.safe_iff,last,←List.length_eq_zero_iff,choices,List.length_ofFn]

end LocalCycles
end Proofs.BeeKEM.Security.Live.Phase
