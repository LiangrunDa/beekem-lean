module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedRead

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {Q : Nat} {P S W A : Type} (tr : Stage.Trace Q M P S W A)
    {φ : Slots M} {tape : Fin Q → Input M} {w : Network M} {msg : Input M}
    {n : Nat} {q : Fin Q}

variable {r : Request (Fin M)} {u a : Fin M} {j : Nat}

variable {l : Local M}

theorem Exact.before (ok : Exact tr l φ q.val) :
    Correct l.sites (tr.idx q).state.hist φ := by
  rw [tr.old]
  exact ok.sites

theorem Exact.push (ok : Exact tr l φ q.val)
    (src : Supplied (tr.idx q).state.hist φ msg ((tr.idx q).plan (tr.cmd q))) :
    let out := l.push (creation tr q) msg
    Exact tr out φ (q.val+1) ∧ charge l.sites msg ≤ atCost tr q := by
  have result := one tr q (ok.before tr) src
  refine ⟨⟨result.good,?_,?_⟩,result.cost⟩
  · dsimp only [Local.push,creation]
    rw [ok.homes,update_eq _ src]
    cases cmd : tr.cmd q with
    | inl bit =>
      rw [Home.cache_step,Home.advance,cmd]
      rfl
    | inr req =>
      rw [cmd] at src
      have hit := permit_source (r := req) (ok.before tr) src
      rw [← cmd]
      exact (Home.any_supply tr cmd (by rw [cmd]; exact hit)).symm
  intro x
  dsimp only [Local.push]
  rw [result.peak,ok.peak,peak_step]

theorem Exact.issue (ok : Exact tr l φ q.val)
    (hit : (tr.idx q).plan (tr.cmd q) = .publish e) :
    let g := (tr.idx q).state.hist
    let m := Input.publish e (φ e.author g.rank)
    let out := l.push (creation tr q) m
    Exact tr out φ (q.val+1) ∧
      charge l.sites m ≤ 104 * RosterTree.levels (people g e.author) + 813 := by
  let m := Input.publish e (φ e.author (tr.idx q).state.hist.rank)
  have src : Supplied (tr.idx q).state.hist φ m ((tr.idx q).plan (tr.cmd q)) := by
    rw [hit]
    rfl
  have result := ok.push tr src
  rw [atCost,hit] at result
  exact result

theorem Exact.arrive (ok : Exact tr l φ q.val)
    (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    {as : List (Item M)} (flow : Supply (tr.idx q).state.hist x i (φ x) as) :
    let m := Input.deliver x as
    let out := l.push (creation tr q) m
    Exact tr out φ (q.val+1) ∧ charge l.sites m ≤ receiveBound (tr.idx q).state.hist x i := by
  have src : Supplied (tr.idx q).state.hist φ (.deliver x as) ((tr.idx q).plan (tr.cmd q)) := by
    rw [hit]
    exact ⟨as,rfl,flow⟩
  have result := ok.push tr src
  rw [atCost,hit] at result
  exact result

end BeeKEMVariants.Dynamic.Maintained
