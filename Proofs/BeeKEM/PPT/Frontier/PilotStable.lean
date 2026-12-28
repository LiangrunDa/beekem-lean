module

public import Proofs.BeeKEM.PPT.Frontier.PilotLookup
public import Proofs.BeeKEM.PPT.Frontier.PilotMachine
public import Proofs.BeeKEM.PPT.Frontier.PilotSync

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Pilot

variable {P : Suite} {n m q h : Nat}
    {ids : Wide.Slot q → P.PK} {pk : User m → P.PK} {sk sk' : User m → P.SK}
    {hh : 0 < h} {x : Draw P m q h}

open Training (blank)
open Adaptive (bridge)

open Adaptive (LocalKey Link)
variable {u : User m} {F : Mask m q} {k : Nat}

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (pad : Bits n)
    (ids : Wide.Slot q → P.PK) (pk : User m → P.PK) (sk sk' : User m → P.SK)
    (x : Draw P m q h)

local notation "D" => runner hh g fill pad (graft ids pk sk x)
local notation "E" => runner hh g fill pad (graft ids pk sk' x)

theorem local_lookup (inj : Function.Injective (Wide.table (graft ids pk sk x)))
    (eq : ∀ v, v ≠ u → sk v = sk' v) (on : F.initial u = true)
    {s : GroupAt m P} {j : User m} {p : P.PK} (key : LocalKey F (D).input s j p) :
    Select.lookup fill (Select.book (blank m q).leaves (graft ids pk sk x)) p =
    Select.lookup fill (Select.book (blank m q).leaves (graft ids pk sk' x)) p := by
  rcases key with ⟨off,rfl⟩|⟨d,t,_,_,_,rfl⟩
  · have ne : Wide.init (q := q) (h := h) j ≠ Wide.init u := by
      intro bad
      obtain rfl : j = u := Sum.inl.inj bad
      simp [off] at on
    exact lookup_same fill inj eq (Wide.init j) ne rfl
  exact lookup_same fill inj eq (Wide.focus (Repeated.slot q d) ⟨0,hh⟩) (by simp [Wide.focus,Wide.init]) rfl

theorem link (inj : Function.Injective (Wide.table (graft ids pk sk x)))
    (eq : ∀ v, v ≠ u → sk v = sk' v) (on : F.initial u = true)
    {qs : List (Query (User m))} (safe : F.OutsideWallet qs k) :
    Link (q+2) k qs D E := by
  have common := common hh g fill pad ids pk sk sk' x
  refine ⟨common,?_⟩
  intro s le auth story j leak
  constructor
  · have first : (D).input.initial = (E).input.initial := common.initial
    have same : (E).input.retained s k j = (D).input.retained s k j := by
      simp only [Public.Inputs.retained,first]
    change (D).input.compromise j ((D).input.retained s k j) =
      (E).input.compromise j ((E).input.retained s k j)
    rw [same]
    apply List.map_congr_left
    intro p mem
    exact congrArg (Prod.mk p) (local_lookup hh g fill pad ids pk sk sk' x inj eq on
      (story.retained auth safe leak le mem))
  rw [same_has hh g fill pad ids pk sk sk' x]

theorem stable (inj : Function.Injective (Wide.table (graft ids pk sk x)))
    (eq : ∀ v, v ≠ u → sk v = sk' v)
    (A : Derived.Tagged P n m q) (lim : ∀ tags, Game.QueryBound (A tags) (q+1))
    (k cut : Nat) (coins : Nat → Bits n) :
    let obs (s : User m → P.SK) := (Levels.firstTree (blank m q) hh g fill k A pad
      (graft ids pk s x)).eval (ReadTree.cut cut coins)
    (Training.allowed q k (obs sk)).initial u = true → obs sk = obs sk' := by
  intro obs on
  have safe := Training.allowed_safe q k (obs sk)
  dsimp only [obs] at safe on ⊢
  rw [first_run] at safe on
  rw [first_run,first_run]
  exact link_run (A ids (.inl (.ready pk))) (lim _ _) (link hh g fill pad ids pk sk sk' x inj eq on safe)

end Pilot

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
