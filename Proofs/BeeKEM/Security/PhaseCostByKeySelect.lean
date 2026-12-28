module

public import Proofs.BeeKEM.Security.PhaseCostByKeyFamily
public import Proofs.BeeKEM.Security.PhaseCostGroupedPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Cost (Tick)
open Lottery (Short)

open Phase.Auto (Cuts serial)
open Grouped.Meter (Selectors Reader Schedules Timely Record Records history readPrefix
  readPrefix_fast record_serial index first first_fast Ticket full readAll readAll_fast)

section AtOne

variable {P : Suite} {m q h B p r : Nat}

theorem routine_mono {D : Policy P m q h B} {V : Routine D}
    (ok : V.Within p) (le : p ≤ r) : V.Within r :=
  ⟨fun s xs len views ↦ (ok.slice s xs len views).trans le,
    fun a c ↦ (ok.use a c).trans le,
    fun i a keys ↦ (ok.initial i a keys).trans le,
    fun i s keys prev xs len views ↦ (ok.read i s keys prev xs len views).trans le⟩

theorem builder_mono {D : Policy.Family P m q h B} {V : Builder D}
    (ok : Builder.Within V p) (le : p ≤ r) : Builder.Within V r :=
  fun t ↦ ⟨(ok t).1.trans le,routine_mono (ok t).2 le⟩

end AtOne

variable {P : Nat → Suite} {X : Nat → Type} {bits m q h N B : Nat → Nat}
    {J : Cuts q N} {f : Selectors bits q N X}

namespace PlainChoice

abbrev Choices (P : Nat → Suite) (X : Nat → Type) (m q h B : Nat → Nat) :=
  ∀ z, Nat → X z → Policy (P z) (m z) (q z) (h z) (B z)

abbrev Programs (D : Choices P X m q h B) :=
  ∀ z k x, Tick (Routine (D z k x))

section AtOne

variable {S : Suite} {a c g b p : Nat} {D E : Policy S a c g b}

def transfer (eq : D = E) (V : Routine D) : Routine E := eq ▸ V

theorem transfer_within (eq : D = E) {V : Routine D} (ok : Routine.Within V p) :
    Routine.Within (transfer eq V) p := by
  subst E
  exact ok

end AtOne

variable {D : Choices P X m q h B}

def Ready (V : Programs D) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ x,
    (V z k x).steps ≤ p z ∧ Routine.Within (V z k x).value (p z)

def project (D : Choices P X m q h B) (f : Selectors bits q N X) :
    ByKey.Original P bits m q h N B := fun z k d ↦ D z k (f z d)

def select (V : Programs D) (E : Reader f) : RawGenerators (project D f) :=
  fun z k d ↦
    let x := E.read z d
    let a := V z k x.value
    ⟨transfer (congrArg (D z k) (E.correct z d)) a.value,x.steps+a.steps+3⟩

theorem select_fast (V : Programs D) (E : Reader f) (ok : Ready V) (load : E.Fast) :
    RawFast (select V E) := by
  obtain ⟨p,pp,cheap⟩ := ok
  obtain ⟨r,pr,cost⟩ := load
  refine ⟨_,(pr.add pp).add (PolyBound.const 3),?_⟩
  intro z k hk d
  obtain ⟨init,fee⟩ := cheap z k hk (E.read z d).value
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (cost z d) init) 3,
    transfer_within _ (routine_mono fee ((Nat.le_add_left _ (r z)).trans (Nat.le_add_right _ 3)))⟩

theorem byIndex_fast (bits : Nat → Nat)
    {A : Choices P (fun z ↦ Fin (N z)) m q h B}
    (V : Programs A) (ok : Ready V) : RawFast (select V (Grouped.Meter.first bits q N)) :=
  select_fast V (Grouped.Meter.first bits q N) ok (first_fast bits q N)

theorem byPrefix_fast {A : Choices P (Records bits J) m q h B}
    (V : Programs A) (R : Schedules J) (pn : PolyBound bits) (pq : PolyBound q)
    (ok : Ready V) (load : Timely R) : RawFast (select V (readPrefix bits R)) :=
  select_fast V (readPrefix bits R) ok (readPrefix_fast pn pq R load)

theorem byTicket_fast {A : Choices P (Ticket bits q N) m q h B}
    (V : Programs A) (pn : PolyBound bits) (pq : PolyBound q) (ok : Ready V) :
    RawFast (select V (readAll bits q N)) :=
  select_fast V (readAll bits q N) ok (readAll_fast pn pq N)

theorem project_serial (A : Choices P (Records bits J) m q h B)
    (z k : Nat) (i : Fin (N z)) (p : Fin ((J z).left i) → Bits (bits z))
    (s : Fin (q z+1) → Bits (bits z)) :
    project A (history bits J) z k (serial i (overwrite s p)) = A z k ⟨i,p⟩ := by
  simp only [project,history,record_serial]

end PlainChoice

namespace TagChoice

abbrev Choices (P : Nat → Suite) (X : Nat → Type) (m q h B : Nat → Nat) :=
  ∀ z, Nat → X z → Policy.Family (P z) (m z) (q z) (h z) (B z)

abbrev Programs (D : Choices P X m q h B) :=
  ∀ z k x, Tick (Builder (D z k x))

section AtOne

variable {S : Suite} {a c g b p : Nat} {D E : Policy.Family S a c g b}

def transfer (eq : D = E) (V : Builder D) : Builder E := eq ▸ V

theorem transfer_within (eq : D = E) {V : Builder D} (ok : Builder.Within V p) :
    Builder.Within (transfer eq V) p := by
  subst E
  exact ok

end AtOne

variable {D : Choices P X m q h B}

def Ready (V : Programs D) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ x,
    (V z k x).steps ≤ p z ∧ Builder.Within (V z k x).value (p z)

def project (D : Choices P X m q h B) (f : Selectors bits q N X) :
    ByKey.Tagged P bits m q h N B := fun z k d ↦ D z k (f z d)

def select (V : Programs D) (E : Reader f) : FlexGenerators (project D f) :=
  fun z k d ↦
    let x := E.read z d
    let a := V z k x.value
    ⟨transfer (congrArg (D z k) (E.correct z d)) a.value,x.steps+a.steps+3⟩

theorem select_fast (V : Programs D) (E : Reader f) (ok : Ready V) (load : E.Fast) :
    FlexFast (select V E) := by
  obtain ⟨p,pp,cheap⟩ := ok
  obtain ⟨r,pr,cost⟩ := load
  refine ⟨_,(pr.add pp).add (PolyBound.const 3),?_⟩
  intro z k hk d
  obtain ⟨init,fee⟩ := cheap z k hk (E.read z d).value
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (cost z d) init) 3,
    transfer_within _ (builder_mono fee ((Nat.le_add_left _ (r z)).trans (Nat.le_add_right _ 3)))⟩

theorem byIndex_fast (bits : Nat → Nat)
    {A : Choices P (fun z ↦ Fin (N z)) m q h B}
    (V : Programs A) (ok : Ready V) : FlexFast (select V (Grouped.Meter.first bits q N)) :=
  select_fast V (Grouped.Meter.first bits q N) ok (first_fast bits q N)

theorem byPrefix_fast {A : Choices P (Records bits J) m q h B}
    (V : Programs A) (R : Schedules J) (pn : PolyBound bits) (pq : PolyBound q)
    (ok : Ready V) (load : Timely R) : FlexFast (select V (readPrefix bits R)) :=
  select_fast V (readPrefix bits R) ok (readPrefix_fast pn pq R load)

theorem byTicket_fast {A : Choices P (Ticket bits q N) m q h B}
    (V : Programs A) (pn : PolyBound bits) (pq : PolyBound q) (ok : Ready V) :
    FlexFast (select V (readAll bits q N)) :=
  select_fast V (readAll bits q N) ok (readAll_fast pn pq N)

theorem project_serial (A : Choices P (Records bits J) m q h B)
    (z k : Nat) (i : Fin (N z)) (p : Fin ((J z).left i) → Bits (bits z))
    (s : Fin (q z+1) → Bits (bits z)) :
    project A (history bits J) z k (serial i (overwrite s p)) = A z k ⟨i,p⟩ := by
  simp only [project,history,record_serial]

end TagChoice

end Proofs.BeeKEM.Security.Live.Phase.ByKey.Meter
