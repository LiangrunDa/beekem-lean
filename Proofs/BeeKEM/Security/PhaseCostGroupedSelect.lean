module

public import Proofs.BeeKEM.Security.PhaseCostGroupedFamily
public import Proofs.BeeKEM.Security.CommonPackCostRules

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Grouped.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Meter (UnitCode)
open Cost (Tick)
open Lottery (Short)

open Phase.Meter (readTicket ticket_value ticket_steps read_poly)

abbrev Choices (X : Nat → Type) (m q B : Nat → Nat) :=
  ∀ z, Nat → X z → Pack.Block (m z) (q z) (B z)

abbrev Builders {X : Nat → Type} {m q B : Nat → Nat} (F : Choices X m q B) :=
  ∀ z k x, Tick (UnitCode (F z k x))

abbrev Selectors (bits q N : Nat → Nat) (X : Nat → Type) :=
  ∀ z, Seed (bits z) (N z) (q z+1) → X z

structure Reader {bits q N : Nat → Nat} {X : Nat → Type} (f : Selectors bits q N X) where
  read : ∀ z, Seed (bits z) (N z) (q z+1) → Tick (X z)
  correct : ∀ z d, (read z d).value = f z d

variable {X : Nat → Type} {bits m q N B : Nat → Nat}
    {F : Choices X m q B} {f : Selectors bits q N X}

def Ready (V : Builders F) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ x,
    (V z k x).steps ≤ p z ∧ (V z k x).value.Within (p z)

def Reader.Fast (E : Reader f) : Prop :=
  ∃ p, PolyBound p ∧ ∀ z d, (E.read z d).steps ≤ p z

def transfer {m q B : Nat} {D E : Pack.Block m q B} (h : D = E) (V : UnitCode D) :
    UnitCode E := h ▸ V

theorem transfer_within {m q B p : Nat} {D E : Pack.Block m q B}
    (h : D = E) {V : UnitCode D} (ok : V.Within p) :
    (transfer h V).Within p := by
  subst E
  exact ok

theorem mono {m q B p r : Nat} {D : Pack.Block m q B} {V : UnitCode D}
    (ok : V.Within p) (le : p ≤ r) : V.Within r :=
  ⟨⟨fun i a ↦ (ok.table.initial i a).trans le,
    fun i s xs len views ↦ (ok.table.read i s xs len views).trans le⟩,
    fun s xs len views ↦ (ok.slice s xs len views).trans le,
    fun a c ↦ (ok.use a c).trans le⟩

def specialize (F : Choices X m q B) (f : Selectors bits q N X) : Scheme bits m q N B :=
  fun z k d ↦ F z k (f z d)

def select (V : Builders F) (E : Reader f) : Generators (specialize F f) :=
  fun z k d ↦
    let x := E.read z d
    let a := V z k x.value
    ⟨transfer (congrArg (F z k) (E.correct z d)) a.value,x.steps+a.steps+3⟩

theorem select_fast (V : Builders F) (E : Reader f) (ok : Ready V) (load : E.Fast) :
    Fast (select V E) := by
  obtain ⟨p,pp,cheap⟩ := ok
  obtain ⟨r,pr,cost⟩ := load
  refine ⟨_,(pr.add pp).add (PolyBound.const 3),?_⟩
  intro z k hk d
  obtain ⟨init,fee⟩ := cheap z k hk (E.read z d).value
  exact ⟨Nat.add_le_add_right (Nat.add_le_add (cost z d) init) 3,
    transfer_within _ (mono fee ((Nat.le_add_left _ (r z)).trans (Nat.le_add_right _ 3)))⟩

abbrev IndexChoices (m q N B : Nat → Nat) := Choices (fun z ↦ Fin (N z)) m q B

def index (bits q N : Nat → Nat) : Selectors bits q N (fun z ↦ Fin (N z)) :=
  fun z d ↦ (ticket (bits z) (N z) (q z+1) d).1

def first (bits q N : Nat → Nat) : Reader (index bits q N) where
  read z d :=
    let a : Fin (N z) × Fin (2^(bits z*(q z+1))) := finProdFinEquiv.symm d
    ⟨a.1,5⟩
  correct z d := (ticket_first (bits z) (N z) (q z+1) d).symm

theorem first_fast (bits q N : Nat → Nat) : (first bits q N).Fast :=
  ⟨_,PolyBound.const 5,fun _ _ ↦ le_rfl⟩

def byIndex (bits : Nat → Nat) {D : IndexChoices m q N B} (V : Builders D) :
    Generators (specialize D (index bits q N)) :=
  select V (first bits q N)

theorem byIndex_fast (bits : Nat → Nat) {D : IndexChoices m q N B}
    (V : Builders D) (ok : Ready V) : Fast (byIndex bits V) :=
  select_fast V (first bits q N) ok (first_fast bits q N)

abbrev Ticket (bits q N : Nat → Nat) (z : Nat) :=
  Fin (N z) × (Fin (q z+1) → Bits (bits z))

def full (bits q N : Nat → Nat) : Selectors bits q N (Ticket bits q N) :=
  fun z ↦ ticket (bits z) (N z) (q z+1)

def readAll (bits q N : Nat → Nat) : Reader (full bits q N) where
  read z := readTicket (bits z) (N z) (q z+1)
  correct _ := ticket_value

theorem readAll_fast (pn : PolyBound bits) (pq : PolyBound q) (N : Nat → Nat) :
    (readAll bits q N).Fast :=
  ⟨_,read_poly pn (pq.add (PolyBound.const 1)),fun _ ↦ ticket_steps⟩

def byTicket {D : Choices (Ticket bits q N) m q B} (V : Builders D) :
    Generators (specialize D (full bits q N)) :=
  select V (readAll bits q N)

theorem byTicket_fast {D : Choices (Ticket bits q N) m q B}
    (V : Builders D) (pn : PolyBound bits) (pq : PolyBound q) (ok : Ready V) :
    Fast (byTicket V) :=
  select_fast V (readAll bits q N) ok (readAll_fast pn pq N)

section Constant

open Pack.Meter (Bundle)

variable {D : Pack.Online.Schedule m q B}

def fixed (bits N : Nat → Nat) (D : Pack.Online.Schedule m q B) : Scheme bits m q N B :=
  fun z k _ ↦ ⟨D.pos z,D.table z k,D.slice z k,D.causal z k,D.use z k⟩

def constant (bits N : Nat → Nat) (V : Bundle D) : Generators (fixed bits N D) :=
  fun z k _ ↦ ⟨⟨V.table z k,V.slice z k,V.use z k⟩,0⟩

theorem constant_fast (bits N : Nat → Nat) (V : Bundle D) (ok : V.Cheap) :
    Fast (constant bits N V) := by
  obtain ⟨p,pp,table⟩ := ok.table
  obtain ⟨r,pr,slice⟩ := ok.slice
  obtain ⟨a,pa,use⟩ := ok.use
  refine ⟨_,(pp.add pr).add pa,?_⟩
  intro z k hk d
  have lp : p z ≤ p z + r z + a z := by omega
  have lr : r z ≤ p z + r z + a z := by omega
  exact ⟨Nat.zero_le _,⟨⟨fun i x ↦ ((table z k hk).initial i x).trans lp,
    fun i s xs len views ↦ ((table z k hk).read i s xs len views).trans lp⟩,
    fun s xs len views ↦ (slice z k hk s xs len views).trans lr,
    fun x c ↦ (use z k hk x c).trans (Nat.le_add_left _ _)⟩⟩

end Constant

end Proofs.BeeKEM.Security.Live.Phase.Grouped.Meter
