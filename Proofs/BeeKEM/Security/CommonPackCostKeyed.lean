module

public import Proofs.BeeKEM.Security.CommonKeyedPolicy
public import Proofs.BeeKEM.Security.CommonPackCostOnline

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter

open IdealSecret
open Cost (Tick ViewBound)
open Neighborhood (Coord)
open Select.Meter (Actor)
open Select.Meter.Actor (Code Tagged select fixed fixed_fits)
open Compile (Program Checker)

open Compile (Source AccessCode)
open Pack.Meter (Slicer binary binary_value binary_steps)
open Select.Meter.Log (fillBound fill_poly)
open Lottery.Retry (wire)
open Lottery.Retry.Compile (Entry)

variable {P : Suite} {m q h B p : Nat}

structure Routine (D : Policy P m q h B) where
  slice : Slicer D.slice
  use : AccessCode D.use
  initial : Fin B → (u : User m) → ({a : User m // a < u} → P.PK) → Tick Bool
  read : Fin B → (s : Slot q) → (User m → P.PK) →
    ({i : Slot q // i < s} → Fin h → P.PK) → List (Query (User m)) → Tick Bool
  initial_value : ∀ i u keys, (initial i u keys).value = D.initial i u keys
  read_value : ∀ i s keys prev xs, (read i s keys prev xs).value = D.read i s keys prev xs

structure Routine.Within {D : Policy P m q h B} (V : Routine D) (p : Nat) : Prop where
  slice : V.slice.Within p
  use : V.use.Within p
  initial : ∀ i u keys, (V.initial i u keys).steps ≤ p
  read : ∀ i s keys prev xs, xs.length ≤ q+1 → ViewBound xs (q+1) →
    (V.read i s keys prev xs).steps ≤ p

def build (r : Fin (Size m q B)) : Tick (Mask m q) :=
  let z : Fin B × Fin (2^(m+1+(q+1))) := finProdFinEquiv.symm r
  let a := Entry.unpack z.2
  ⟨unpack (a.value ∘ wire m q),a.steps+8⟩

theorem build_value (r : Fin (Size m q B)) : (build r).value = mask r := by
  simp only [build,Entry.unpack_value]
  rfl

def buildCost (m q : Nat) := fillBound (m+1+(q+1)) 8 + 8

theorem build_steps (r : Fin (Size m q B)) : (build r).steps ≤ buildCost m q := by
  apply Nat.add_le_add_right _ 8
  exact Cost.Path.table_steps fun _ ↦ le_rfl

def encode (i : Fin B) (M : Mask m q) : Tick (Fin (Size m q B)) :=
  let a : Coord m q → Bool := Sum.elim M.initial M.row
  let y := binary (a ∘ (wire m q).symm)
  ⟨finProdFinEquiv (i,y.value),y.steps+6⟩

theorem encode_value (i : Fin B) (M : Mask m q) :
    (encode i M).value = index i (Sum.elim M.initial M.row) := by
  simp only [encode,binary_value]
  rfl

theorem encode_steps (i : Fin B) (M : Mask m q) :
    (encode i M).steps ≤ 18*(m+1+(q+1))+4+6 :=
  Nat.add_le_add_right (binary_steps _) 6

namespace Routine

variable {D : Policy P m q h B} (V : Routine D) (T : Table P m q h)
    (k : Nat) (t : Transcript (User m)) (r : Fin (Size m q B))

def online : Pack.Meter.Routine (D.online T) where
  initial i u := V.initial i u (fun a ↦ T (init a.val))
  read i s := V.read i s (fun u ↦ T (init u)) (fun a l ↦ T (focus a.val l))
  initial_value i u := V.initial_value i u _
  read_value i s := V.read_value i s _ _

theorem online_within (limit : V.Within p) : (V.online T).Within p :=
  ⟨fun i u ↦ limit.initial i u _,fun i s ↦ limit.read i s _ _⟩

def test : Tick Bool :=
  let i := group r
  let source := (V.online T).source V.slice D.pos t
  let found := source.seek V.use k t
  let M := source.build i
  let selected := encode i M.value
  ⟨decide (found.value = some i) && decide (r = selected.value),
    found.steps+4+M.steps+selected.steps+10⟩

theorem test_value :
    (V.test T k t r).value = ((D.design T k).ok t && (D.design T k).choose t r) := by
  simp only [test,Source.seek_eq,Source.correct,encode_value,Bool.and_assoc]
  let i := (D.plan T).first D.pos k D.use t
  change ((D.design T k).ok t && (decide (i = group r) && decide (r = D.label T (group r) t))) =
    ((D.design T k).ok t && decide (r = D.label T i t))
  apply congrArg (fun b ↦ (D.design T k).ok t && b)
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨e,hit⟩
    rw [e]
    exact hit
  intro hit
  have eq : group r = i := (congrArg group hit).trans (D.group_label T i t)
  exact ⟨eq.symm,eq.symm ▸ hit⟩

def testCost (m q B p : Nat) :=
  let a := Pack.Meter.Routine.maskCost m q p p
  Source.price m q B a p + a + (18*(m+1+(q+1))+4+6) + 10

theorem test_steps (limit : V.Within p) (len : t.log.length ≤ q+1) (ok : ViewBound t.log (q+1)) :
    (V.test T k t r).steps ≤ testCost m q B p := by
  have src := (V.online T).source_within V.slice D.pos t (V.online_within T limit)
    limit.slice len ok
  have seek := ((V.online T).source V.slice D.pos t).seek_steps V.use k t src limit.use len ok
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add seek (src (group r)))
    (encode_steps _ _)) 10

def program : Program (D.design T k) where
  build := build
  test r tr := V.test T k tr r
  build_value := build_value
  test_value r tr := V.test_value T k tr r

def price (m q B p : Nat) := buildCost m q + testCost m q B p

theorem program_within (limit : V.Within p) :
    (V.program T k).Within (price m q B p) where
  build r := (build_steps r).trans (Nat.le_add_right _ _)
  test r t len ok := (V.test_steps T k t r limit len ok).trans (Nat.le_add_left _ _)

theorem price_poly {m q B p : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B) (pp : PolyBound p) :
    PolyBound (fun z ↦ price (m z) (q z) (B z) (p z)) :=
  let w := (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))
  let load := (fill_poly w (PolyBound.const 8)).add (PolyBound.const 8)
  let mask := Source.cache_poly pm pq ((pp.add pp).add (PolyBound.const 3))
  let pick := Source.price_poly pm pq pb mask pp
  let out := (((PolyBound.const 18).mul w).add (PolyBound.const 4)).add (PolyBound.const 6)
  load.add (((pick.add mask).add out).add (PolyBound.const 10))

end Routine

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed.Meter
