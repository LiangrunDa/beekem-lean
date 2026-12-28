module

public import Proofs.BeeKEM.Security.PhaseRenewLink
public import Proofs.BeeKEM.Security.PhaseRenewGate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

open Cycles Growing Live.Wave

variable {xs : List (User m)} {rs : List Nat}

def cycles (m l : Nat) : Policy m :=
  ⟨l+5,fun _ ↦ some 1⟩

theorem cycle_point (good : (a :: b :: xs).Nodup) (order : Serial 1 (history a b xs s rs))
    {pre post : List (Query (User m))} (eq : history a b xs s rs = pre ++ .update x e :: post)
    (late : (cycles m xs.length).cut < e) :
    Checkpoint (history a b xs s rs) e ↔ OpenAt (cycles m xs.length) x pre := by
  change xs.length+5 < e at late
  have up : Query.update x e ∈ history a b xs s rs := List.mem_iff_append.mpr ⟨_,_,eq⟩
  have same := history_solo good e late x up
  subst x
  have linked : Linked a (pre ++ .update a e :: post) :=
    eq ▸ Linked.history good
  cases e with
  | zero => omega
  | succ j =>
    let i : Wide.Slot j := ⟨j,Nat.lt_succ_self j⟩
    have past : beforeRow i (history a b xs s rs) = pre := by
      rw [eq] at order ⊢
      exact before_of_split order
    have ok := Rows.selected_iff (i := i) (s := s) (rs := rs) good
    change Checkpoint (history a b xs s rs) (i.val+1) ↔ _
    change xs.length+5 < i.val+1 at late
    rw [past,Rows.choose,Bool.or_eq_true,decide_eq_true_eq,or_iff_right late.not_ge,
      or_iff_right late.not_ge] at ok
    simpa only [OpenAt,cycles,reduceCtorEq,Option.some.injEq,false_or,exists_eq_left',
      linked.recent] using ok.symm

theorem cycle_periods (good : (a :: b :: xs).Nodup) (order : Serial 1 (history a b xs s rs)) :
    Periods (cycles m xs.length) (history a b xs s rs) := by
  intro pre post x e eq late
  have pair := cycle_point good order eq late
  exact ⟨pair.mp,fun ok _ _ seen ↦ ⟨e,seen,pair.mpr ok,le_rfl⟩⟩

theorem cycle_log (good : (a :: b :: xs).Nodup)
    (order : Serial 1 (history a b xs s rs)) (mem : xs.length+5 ∈ s) :
    verifyLog (cycles m xs.length) (history a b xs s rs) = true :=
  (cycle_periods good order).checked (history_arrived good mem)
    (.of_solo (history_solo good))

open IdealSecret SingleChallenge

variable {Ω : Type} {P : Suite} {n : Nat}
    (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits (n+1)))
    (good : (a :: b :: xs).Nodup) (next : Bool → Cycles.Rounds)

include good

theorem cycle_passes :
    let t := (D.derived f).game.run (Cycles.actor a b xs next) k w ω
    verify (cycles m xs.length) t.dag t.log = true := by
  obtain ⟨x,y⟩ := ω
  intro t
  have order : Serial 1 t.log := serial_derived _ _ _ _ _ _
  obtain ⟨_,g,h,_,_,_,log⟩ := Cycles.score D f k x y w good next
  apply verify_iff.mpr
  apply of_log
  change t.log = _ at log
  rw [log] at order ⊢
  exact cycle_log good order h.secondMem

theorem cycle_unchanged :
    (D.derived f).game.run (screen (cycles m xs.length) (Cycles.actor a b xs next)) k w ω =
      (D.derived f).game.run (Cycles.actor a b xs next) k w ω := by
  rw [screened,cycle_passes D f k w ω good next,Bool.and_true]

end Renew
end Proofs.BeeKEM.Security.Live.Phase
