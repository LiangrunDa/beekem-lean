module

public import Proofs.BeeKEM.Security.CommonVisibleCompiler
public import Proofs.BeeKEM.Security.CommonCostVisiblePolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute

open IdealSecret
open Cost (Tick)
open Cost.Path (table_value table_steps)
open Compile (Source)
open Route.Meter (Picker ignoreTag rawPicker)
open scoped ENNReal

variable {I : Nat → Type} {P : Nat → Suite} {m q h L s u : Nat → Nat}

variable (C : PlainSheets I m q h L s) (D : TagSheets I m q h L s)
    (T : ∀ z, Tests (P z) (I z))
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pl : PolyBound L) (ps : PolyBound s) (pu : PolyBound u)
    (ok : ∀ z, Cheap (T z) (u z))

include pm pq ph pl ps pu ok

theorem rawBudget :
    Meter.RawBudget (pick := pickRaw (plain C T)) (plainPrograms C T) (plainChoice C T) :=
  ⟨pl.clog_two, ⟨_, check_poly pm pq ps pu pl, plain_programs C T ok⟩,
    ⟨_, plain_poly pm pq ph ps pu, fun z k _ ↦ plain_choice C T ok z k⟩⟩

theorem flexBudget :
    Meter.FlexBudget (tag := pickFlex (tagged D T)) (tagPrograms D T) (tagChoice D T) :=
  ⟨pl.clog_two, ⟨_, check_poly pm pq ps pu pl, tag_programs D T ok⟩,
    ⟨_, tag_poly pm pq ph ps pu, fun z k _ ↦ tag_choice D T ok z k⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Visible.Compute
