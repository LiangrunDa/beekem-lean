module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerSupport
public import Proofs.BeeKEM.Security.PhaseLocalCyclesSeries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide
open HeldOut (Trace)
open IdealSecret SingleChallenge
open Cost (Tick)
open Growing.All (People second guests)
open LocalCycles.Meter

namespace Roster

variable {m n k q p d r : Nat} {P : Suite} {Ω : Type}

def team (j : User m) (r d : Nat) : Team (m+1) where
  first := 0
  second := second m
  guests := (guests m).take j.val
  good := (List.Sublist.cons_cons 0 (List.Sublist.cons_cons (second m)
    (List.take_sublist j.val (guests m)))).nodup (Growing.All.distinct m)
  wait := r
  rounds := d

theorem invited (j : User m) (r d : Nat) :
    (team j r d).guests.length = j.val := by
  rw [team,List.length_take,Growing.All.size,min_eq_left (Nat.le_of_lt_succ j.isLt)]

theorem cut (j : User m) (r d : Nat) :
    LocalCycles.base (team j r d).guests = j.val + 4 := by
  rw [LocalCycles.base,invited]

theorem people (j : User m) (r d : Nat) :
    (team j r d).people = (List.finRange (m+2)).take (j.val+2) := by
  rw [←Growing.All.roster,List.take_succ_cons,List.take_succ_cons]
  rfl

theorem member {j : User m} {a : People m} :
    a ∈ (team j r d).people ↔ a.val < j.val+2 := by
  rw [people,List.mem_iff_getElem]
  constructor
  · rintro ⟨i,h,rfl⟩
    rw [List.getElem_take,List.getElem_finRange]
    simp only [List.length_take,List.length_finRange] at h
    exact (lt_min_iff.mp h).1
  intro h
  refine ⟨a.val,by rw [List.length_take,List.length_finRange]; exact lt_min h a.isLt,?_⟩
  rw [List.getElem_take,List.getElem_finRange]
  rfl

theorem limit (j : User m) (r d : Nat) :
    (team j r d).requests ≤ LocalCycles.cost m r d := by
  have le := Nat.le_of_lt_succ j.isLt
  rw [Team.requests,invited]
  refine Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 le) 9) ?_) _
  exact Nat.div_le_div_right (Nat.mul_le_mul le (Nat.succ_le_succ le))

abbrev SelectSize (P : Suite) (m : Nat) := (People m → P.PK) → Tick (User m)

def ballot (P : Suite) (n m r d : Nat) (choose : SelectSize P m) : Ballot P n (m+1) where
  start y :=
    let t : Tick (User m) := match y with
      | .inl (.ready initialKeys) => choose initialKeys
      | _ => ⟨0,1⟩
    ⟨team t.value r d,t.steps+12*(m+2)+8⟩

def fee (m p : Nat) := p+1+12*(m+2)+8

theorem fits (choose : SelectSize P m) (cheap : ∀ keys, (choose keys).steps ≤ p) :
    (ballot P n m r d choose).Fits (LocalCycles.cost m r d + 1) (fee m p) := by
  intro y
  have upper (t : Tick (User m)) (ok : t.steps ≤ p+1) :
      t.steps+12*(m+2)+8 ≤ fee m p ∧ (team t.value r d).requests ≤ LocalCycles.cost m r d + 1 :=
    ⟨Nat.add_le_add_right (Nat.add_le_add_right ok _) _,
      (limit _ _ _).trans (Nat.le_succ _)⟩
  simp only [ballot]
  split
  · next xs => exact upper _ ((cheap xs).trans (Nat.le_succ _))
  exact upper ⟨0,1⟩ (Nat.succ_le_succ (Nat.zero_le _))

theorem fee_poly {m p : Nat → Nat} (pm : PolyBound m) (pp : PolyBound p) :
    PolyBound (fun z ↦ fee (m z) (p z)) :=
  ((pp.add (PolyBound.const 1)).add ((PolyBound.const 12).mul (pm.add (PolyBound.const 2)))).add
    (PolyBound.const 8)

theorem current (choose : SelectSize P m) (D : Data (People m) Ω P (n+1)) (x : Ω) :
    (ballot P n m r d choose).team D x = team (choose (D.initial x)).value r d := rfl

end Roster

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
