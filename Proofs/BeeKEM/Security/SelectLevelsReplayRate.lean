module

public import Proofs.BeeKEM.Security.SelectLevelsReplayAccount

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)
namespace Directory

open Groups Phase.Private.Single

variable {L W : Nat} (C : Directory m q h L W) (hh : 0 < h)
    (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def loss : ℝ≥0∞ := draws S m q h {x | C.Missing x}

noncomputable def rate :=
  originalRate hh K e f k A S (fun _ ↦ C.rejected hh k i)

theorem loss_le (listed : ∃ b, C.models b = Evidence.separate m q h) :
    C.loss S ≤ repeats S m q h := by
  obtain ⟨b,hb⟩ := listed
  refine measure_mono fun x missing inj ↦ missing ⟨b,hb.trans ?_⟩
  funext a c
  exact Bool.eq_iff_iff.mpr (by simp [Evidence.separate,HeaderLog.equalities,inj.eq_iff])

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))

include limit room locked

local notation "μ" => law (draws S m q h) (uniform n)
local notation "miss" => Groups.missedRate (groups C hh k) hh K e f k A i S
local notation "ref" => rate C hh K e f k A i S

theorem interval (b : Bool) : ref b ≤ miss b ∧ miss b - ref b ≤ (C.loss S).toReal := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  let D := generate m q h hh K e
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  let low := fun (_ : Draw P m q h) ↦ C.rejected hh k i
  let high := (C.groups hh k).omitted (P := P) hh k i
  have sub : Endpoint.actual D f B k low b ⊆ Endpoint.actual D f B k high b :=
    fun w ↦ (C.account hh K e f k i w.1 w.2 (fun _ ↦ b) (B w.1) (limit _) room).1
  refine ⟨measureReal_mono sub,?_⟩
  unfold rate originalRate
  rw [← measureReal_sdiff sub (Endpoint.measurable D f B k low b)]
  let bad := {x : Draw P m q h | C.Missing x}
  have eq : (μ).real (bad ×ˢ Set.univ) = (C.loss S).toReal := by
    rw [Measure.real,law,Measure.prod_prod,measure_univ,mul_one]
    rfl
  refine le_trans (measureReal_mono ?_) eq.le
  rintro w ⟨a,no⟩
  have h := (C.account hh K e f k i w.1 w.2 (fun _ ↦ b) (B w.1) (limit _) room).2 a
  exact ⟨(h.resolve_left no).1,Set.mem_univ _⟩

theorem error_le : ENNReal.ofReal |diff miss - diff ref| ≤ C.loss S := by
  obtain ⟨lt,ut⟩ := C.interval hh K e f k A i S limit room locked true
  obtain ⟨lf,uf⟩ := C.interval hh K e f k A i S limit room locked false
  refine (ENNReal.ofReal_le_ofReal ?_).trans (ENNReal.ofReal_toReal_le)
  rw [diff,diff,abs_sub_le_iff]
  constructor <;> linarith only [lt,ut,lf,uf]

end Directory

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
