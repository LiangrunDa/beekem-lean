module

public import Proofs.BeeKEM.Security.CommonCostRouteScript

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles

open Cost (Tick)
open IdealSecret Batch.Path MeasureTheory
open Select.Meter.Actor (select)
open AllowedTargets (combine)
open scoped ENNReal

variable {P : Suite} {m q n h s k : Nat} (t : Tree m q) (a : Leaves n t)

abbrev Approved (t : Tree m q) (n : Nat) := {a : Leaves n t // check t a = true}

def certify : Tick (Option (Approved t n)) :=
  let ok := audit t a
  if accepted : ok.value then
    ⟨some ⟨a,(audit_value t a).symm.trans accepted⟩,ok.steps+2⟩
  else ⟨none,ok.steps+2⟩

theorem certify_iff : (certify t a).value.isSome = true ↔ check t a = true := by
  rw [← audit_value t a]
  simp only [certify]
  split <;> simp_all

theorem unchanged (e : Approved t n) (ok : (certify t a).value = some e) : e.val = a := by
  simp only [certify] at ok
  split at ok
  · exact (congrArg Subtype.val (Option.some.inj ok)).symm
  · contradiction

theorem certify_steps : (certify t a).steps ≤ t.nodes * Cost.scanBound (q+2) 12 + 2 := by
  simp only [certify]
  split <;> exact Nat.add_le_add_right (audit_steps t a) 2

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (g : Transform (Draw P m q h) n)

theorem full (small : t.nodes ≤ s) (ok : check t a = true) :
    Full (header Prod.mk) (menus (table t small).menu (fun _ ↦ all m) k)
      (generate m q h hh K e) g (select (actor t a P)) S := by
  refine ae_of_all _ fun x y _ ↦ ?_
  let tags := Derived.tags x
  have permitted := valid_at t a ok tags
  have pass := Lottery.Script.respects (Dispatch.value tags (programs t a)) (some tags)
    (Dispatch.value tags t) (((generate m q h hh K e).derived g).game)
    k (fun _ ↦ false) (x,y) permitted
  change ((table t small).menu (tags,registry x)).chosen k (all m)
    (Public.visible (((generate m q h hh K e).derived g).game.run
      (select (actor t a P) tags) k (fun _ ↦ false) (x,y))) = true
  rw [actor_value]
  exact covered t small _ _ pass

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {hh K e S} {enc : P.DK → Bits n} {decode : Bits n → P.SK} {ε : ℝ≥0∞}

theorem guarantee (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (parse : Function.LeftInverse decode e) (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (ok : check t a = true) :
    let C := table t le_rfl
    let J := menus (C.menu (P := P)) (fun _ ↦ all m) k
    let A := select (actor t a P)
    let D := combine (Route.flexSet J (fun j ↦ fromHeader (C.mark j) Prod.mk) hh enc fill A pad)
    DerivedResult hh K e enc decode S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D (Plain.supply S n m q h)) ε := by
  let C := table t le_rfl
  have reads : ∀ᵐ x ∂draws S m q h, Public.Reads (fun a c ↦ all m a c = true)
      (select (actor t a P) (Derived.tags x)) :=
    ae_of_all _ fun _ ↦ Compile.Fixed.reads _
  simpa only [Nat.cast_one,mul_one] using
    Route.flex_header (A := select (actor t a P)) (hh := hh) C.menu (fun _ ↦ all m)
      k fill pad v room independent fixed Prod.mk C.mark (fun _ _ _ ↦ rfl) parse uniformKey
      (Select.Meter.Actor.select_queries _) reads (full t a hh K e S _ le_rfl ok)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Meter.Roles
