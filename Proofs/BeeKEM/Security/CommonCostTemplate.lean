module

public import Proofs.BeeKEM.Security.CommonIntervalTemplate
public import Proofs.BeeKEM.Security.CommonCostCatalog
public import Proofs.BeeKEM.Security.LotteryCostRetryGenerator

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open Cost (Tick)
open Cost.Path (table_steps table_value)
open Lottery (Short)
open Lottery.Retry.Compile.Entry (unpack unpack_value)

structure TemplateCode {m q L w : Nat} (F : Template m q L w) where
  build : Fin L → (Fin w → Bool) → Tick (Mask m q)
  correct : ∀ j x, (build j x).value = F.build j x

namespace TemplateCode

abbrev fee := Lottery.Retry.Compile.Entry.price

section Single

variable {m q L w p : Nat} {F : Template m q L w} (V : TemplateCode F)

def Within (p : Nat) := ∀ j x, (V.build j x).steps ≤ p

def run (r : Fin (L*2^w)) : Tick (Mask m q) :=
  let z := finProdFinEquiv.symm r
  let x := unpack z.2
  let y := V.build z.1 x.value
  ⟨y.value,x.steps + y.steps + 8⟩

theorem run_value (r : Fin (L*2^w)) : (V.run r).value = F.menu.mask r := by
  simp only [run, V.correct, unpack_value, Template.menu]

def source : Source F.menu where
  build := V.run
  correct := V.run_value

theorem source_within (cost : V.Within p) : V.source.Within (fee w p) := by
  intro r
  apply Nat.add_le_add_right _ 8
  exact Nat.add_le_add (table_steps fun _ ↦ le_rfl) (cost _ _)

variable (first : Fin L → (Fin w → Bool) → User m → Tick Bool)
    (later : Fin L → (Fin w → Bool) → Slot q → Tick Bool)

def cache (init : ∀ j x a, (first j x a).value = (F.build j x).initial a)
    (rows : ∀ j x i, (later j x i).value = (F.build j x).row i) : TemplateCode F where
  build j x :=
    let a := Cost.Path.table (first j x)
    let b := Cost.Path.table (later j x)
    ⟨⟨a.value,b.value⟩,a.steps + b.steps + 3⟩
  correct _ _ := by simp only [table_value,init,rows]

theorem cache_within (init : ∀ j x a, (first j x a).value = (F.build j x).initial a)
    (rows : ∀ j x i, (later j x i).value = (F.build j x).row i)
    (a : ∀ j x i, (first j x i).steps ≤ p) (b : ∀ j x i, (later j x i).steps ≤ p) :
    (cache first later init rows).Within (Source.cache m q p) :=
  fun j x ↦ Nat.add_le_add_right (Nat.add_le_add (table_steps (a j x)) (table_steps (b j x))) 3

end Single

variable {m q L w p : Nat → Nat} {F : ∀ z : Nat, Nat → Template (m z) (q z) (L z) (w z)}
    (V : ∀ z k, TemplateCode (F z k))

def builders : Builders (fun z k ↦ (F z k).menu) :=
  fun z k ↦ (V z k).source

theorem bounded (time : ∀ z k, 1 ≤ k → (V z k).Within (p z)) :
    BuildTime (builders V) (fun z ↦ fee (w z) (p z)) :=
  fun z k hk ↦ (V z k).source_within (time z k hk)

theorem budget (pw : PolyBound w) (pp : PolyBound p) :
    PolyBound (fun z ↦ fee (w z) (p z)) :=
  Lottery.Retry.Compile.Entry.price_poly pw pp

theorem short (pl : Short L) (pw : PolyBound w) : Short (fun z ↦ L z * 2^w z) :=
  pl.mul (Lottery.short_pow pw)

end TemplateCode

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
