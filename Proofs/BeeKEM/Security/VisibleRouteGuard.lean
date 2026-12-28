module

public import Proofs.BeeKEM.Security.VisibleRouteHidden
public import Proofs.BeeKEM.Security.SelectLevelsFoldShapeResult

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet.Guard

open ByRequest.Static
open ByRequest.Static.Shape
open Oracle
open TracePlan (Visible)
open Transfer (Condition Division Relative Includes)

variable {m q : Nat → Nat} {M : Nat}

theorem follows {t u : Transcript (User M)} (sim : Storage.Many.Follows t u)
    (vis : Visible t) : Visible u := by
  simp only [Visible,IsUpdate,← Scan.mem_leaks,← Scan.mem_updates,
    Phase.updates sim.edits,Phase.leaks sim.edits] at vis ⊢
  exact vis

theorem clear_iff (t : Transcript (User M)) :
    (HiddenClass.choose t).value = none ↔ Visible t := by
  refine ⟨HiddenClass.clear,fun vis ↦ ?_⟩
  cases eq : (HiddenClass.choose t).value with
  | none => rfl
  | some b =>
    obtain ⟨s,leak,bad⟩ := HiddenClass.selected eq
    exact (bad (vis b s leak)).elim

variable (pm : PolyBound m) (pq : PolyBound q)

def guardTest (D E : Spot.Test m q) : Spot.Test m q where
  run z k t :=
    let x := D.run z k t
    let y := E.run z k t
    let r := HiddenClass.choose t
    ⟨x.value && (y.value || r.value.isNone), x.steps + y.steps + r.steps + 4⟩
  cheap := by
    obtain ⟨_,a,x⟩ := D.cheap
    obtain ⟨_,b,y⟩ := E.cheap
    refine ⟨_,((a.add b).add (HiddenClass.poly (pq.add (PolyBound.const 1)))).add
      (PolyBound.const 4),?_⟩
    intro z k pos t len views
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (x z k pos t len views) (y z k pos t len views))
      (HiddenClass.steps len views)) _

def screen (D : Condition m q) : Condition m q where
  rule z k := ⟨fun t ↦ (D.rule z k).holds t ∧
    (((prices pm pq (fun _ ↦ 0)).rule z k).holds t ∨ Visible t),
    fun sim ok ↦ ⟨(D.rule z k).moves sim ok.1,ok.2.imp
      (((prices pm pq (fun _ ↦ 0)).rule z k).moves sim) (follows sim)⟩⟩
  test := guardTest pq D.test (prices pm pq (fun _ ↦ 0)).test
  eval := by
    intro z k t
    simp only [guardTest,Bool.and_eq_true,Bool.or_eq_true,D.eval,
      (prices pm pq (fun _ ↦ 0)).eval,Option.isNone_iff_eq_none,clear_iff]

def parts : Division (screen pm pq (fullCheck pm pq)) where
  groups := (division pm pq).groups
  part j := screen pm pq ((division pm pq).part j)
  sound := fun j d z k pos cap t atLog ok label ↦
    ⟨(division pm pq).sound j d z k pos cap t atLog ok.1 label,ok.2⟩

theorem reveal (J : ByRequest.Static.Shape.Curve m q) :
    Relative (prices pm pq (fun _ ↦ 0)) (screen pm pq (exactly pm pq J))
      (filtered (witness J)) := by
  intro z k pos cap t actual ok bad
  obtain ⟨i,hit,yes⟩ := relative pm pq J pos cap actual ok.1 bad
  exact ⟨i,hit,yes,ok.2.resolve_left bad.2⟩

def rest (m q : Nat → Nat) : Many.Test m q := fun z k i t ↦
  CountTests.denied m q z k i t ∨ ¬ Visible t

theorem inc : Includes (screen pm pq (fullCheck pm pq)) (rest m q) := by
  intro z k pos cap t actual bad
  by_cases yes : ((fullCheck pm pq).rule z k).holds t
  · have no := fun x ↦ bad.2 ⟨yes,x⟩
    obtain ⟨i,hit,_⟩ := includes (L := fun _ ↦ 0) pm pq pos cap actual
      ⟨bad.1,fun h ↦ no (.inl h)⟩
    exact ⟨i,hit,.inr (fun h ↦ no (.inr h))⟩
  obtain ⟨i,hit,deny⟩ := full_inc pm pq pos cap actual ⟨bad.1,yes⟩
  exact ⟨i,hit,.inl deny⟩

theorem sub : Transfer.Output.Sub (filtered (rest m q)) (filtered (CountTests.denied m q)) :=
  ⟨0,fun {_ _} _ _ _ {_ _} _ _ yes ↦ ⟨yes.1.resolve_right (not_not.mpr yes.2),yes.2⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads.Wallet.Guard
