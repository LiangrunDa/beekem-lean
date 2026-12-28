module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampSchedule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

open Neighborhood (Coord)
open TracePlan

namespace Backtrack

variable {i j l : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {k : Nat} {a b c : Coord m q} {x y u : User m} {r n : Nat}

def Leads (i : Slot q) (t : Transcript (User m)) (u x : User m) : Prop :=
  ∃ a b, Seen i t a ∧ Step i t a b ∧ owner t a = some u ∧ owner t b = some x

def Ranked (i : Slot q) (t : Transcript (User m)) (r : Nat) : Prop :=
  ∃ rank : User m → Nat, (∀ x, rank x ≤ r) ∧
    (∀ u x, Leads i t u x → rank u < rank x) ∧
    ∀ u x y, Leads i t u x → Leads i t u y → rank x = rank y → x = y

def OneMember (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∃ x, ∀ y, y ≠ x → SeesMember i t y

variable (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
include run up

theorem Leads.info (edge : Leads i t u x) : u ≠ x ∧ ¬ SeesMember i t x := by
  obtain ⟨a,b,_,link,au,bx⟩ := edge
  obtain ⟨_,v,y,av,by',ne,hit,_⟩ := link.data run up
  have same := Option.some.inj (au.symm.trans av)
  have eq := Option.some.inj (bx.symm.trans by')
  subst v y
  exact ⟨ne,fun sees ↦ sees_member_alert.mp sees _ hit⟩

theorem Ranked.schedule (order : Ranked i t r) : Nonempty (Schedule i t r) := by
  classical
  obtain ⟨rank,bound,lt,uniq⟩ := order
  have get (a : Coord m q) (d : Nat) :
      ∃ x, ∀ u y, owner t a = some u → Leads i t u y → rank y = d → x = y := by
    by_cases has : ∃ u x, owner t a = some u ∧ Leads i t u x ∧ rank x = d
    · obtain ⟨u,x,ha,lead,eq⟩ := has
      refine ⟨x,fun v y hv edge same ↦ ?_⟩
      obtain rfl := Option.some.inj (ha.symm.trans hv)
      exact uniq _ _ _ lead edge (eq.trans same.symm)
    exact ⟨⟨0,Nat.succ_pos _⟩,fun u y hv edge same ↦ (has ⟨u,y,hv,edge,same⟩).elim⟩
  choose read reads using get
  let stage := fun a : Coord m q ↦ ((owner t a).map rank).getD 0
  refine ⟨stage,fun n a ↦ read a n,?_,?_⟩
  · intro a
    unfold stage
    cases owner t a with
    | none => exact Nat.zero_le _
    | some x => exact bound x
  intro a b seen link
  obtain ⟨_,u,x,au,bx,_,_,eq⟩ := link.data run up
  have lead : Leads i t u x := ⟨a,b,seen,link,au,bx⟩
  simp only [stage,au,bx,Option.map_some,Option.getD_some]
  exact ⟨lt _ _ lead,by rw [reads _ _ _ _ au lead rfl]; exact eq⟩

theorem OneMember.ranked (one : OneMember i t) : Ranked i t 1 := by
  obtain ⟨a,vis⟩ := one
  have target (u x) (edge : Leads i t u x) : x = a := by
    by_contra ne
    exact (edge.info run up).2 (vis x ne)
  refine ⟨fun b ↦ if b = a then 1 else 0,fun b ↦ by by_cases eq : b = a <;> simp [eq],?_,?_⟩
  · intro u x edge
    have ne := (edge.info run up).1
    obtain rfl := target u x edge
    simp [ne]
  intro u x y first second _
  exact (target _ _ first).trans (target _ _ second).symm

theorem Ranked.card (order : Ranked i t r) :
    (reached i t).card ≤ (members i t).card * 2^r :=
  (order.schedule run up).elim Schedule.card

end Backtrack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
