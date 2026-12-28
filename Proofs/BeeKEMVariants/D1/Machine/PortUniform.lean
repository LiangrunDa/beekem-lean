module

public import Proofs.BeeKEMVariants.D1.Machine.Port
public import Proofs.BeeKEM.PPT.Frontier.MachineMatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Port
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret (Bits)
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open PPT PPT.Frontier PPT.Frontier.Fields
open Stage (Entry Held Patch Reply Snapshot Client)
open Variants.C1 (Event)

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {M z n : ℕ}

def asActor {K S W A : Type} (c : Client M K S W A) : Actor (Fin M) (Reply M K S W) A where
  boot _ := ⟨c.init,1⟩
  move st := ⟨c.move st,1⟩
  resume st y := ⟨c.react st y,1⟩

abbrev Family (P : ℕ → Suite) (bits m r : ℕ → ℕ) (A : ℕ → Type) :=
  ∀ z, Bits (r z) → Client (m z+1) (P z).PK (P z).SK (Bits (bits z)) (A z)

def Uniform (S : Setup P bits) (W : Wire P) (m q r : ℕ → ℕ) {A : ℕ → Type}
    (C : Family P bits m r A) : Prop :=
  ∃ (D : Driver) (bound : ℕ → ℕ), D.Time ∧ PolynomiallyBounded bound ∧
    ∀ z t, ∃ e : A z → Word, Acts D (asActor (C z t)) requestCode
      (fun _ ↦ bootWord z (List.ofFn t)) (replyCode S W z) e (q z+1) bound

def family (S : Setup P bits) (W : Wire P) (m r : ℕ → ℕ) (a : Machine.Program) :
    Family P bits m r (fun _ ↦ Machine.Cell) :=
  fun z t ↦ client S W a z (m z) (List.ofFn t)

theorem client_acts (S : Setup P bits) (W : Wire P) (a : Machine.Program)
    (m : ℕ → ℕ) (z : ℕ) (t : Word) (d : ℕ) :
    Acts (Machine.drive a m) (asActor (client S W a z (m z) t)) requestCode
      (fun _ ↦ bootWord z t) (replyCode S W z) (Machine.memory z) d (Machine.space a) := by
  refine ⟨fun _ ↦ boot_eq S W a m z t,fun _ s _ _ ↦ move_eq S W a m z t s,
    fun _ s _ _ _ _ y ↦ react_eq S W a m z t s y,?_⟩
  intro n i s live le
  clear le
  apply Machine.size (a := a) (M := m z) (start := fun _ ↦ bootWord z t)
    (reply := replyCode S W z) live
  induction live with
  | boot y le => exact (Machine.start_le t [] ready).trans le
  | after _ _ _ _ ih => exact ih

theorem family_uniform (S : Setup P bits) (W : Wire P) (a : Machine.Program)
    (hm : ComputableInPolyTime m encUnary encUnary) :
    Uniform S W m q r (family S W m r a) :=
  ⟨Machine.drive a m,Machine.space a,Machine.drive_time a hm,Machine.space_poly a,
    fun z t ↦ ⟨Machine.memory z,client_acts S W a m z (List.ofFn t) (q z+1)⟩⟩

theorem represents {A : ℕ → Type} {C : Family P bits m r A}
    {S : Setup P bits} {W : Wire P} (ok : Uniform S W m q r C) :
    ∃ a : Machine.Program, ∀ z t,
      (asActor (family S W m r a z t)).player (q z+1) =
      (asActor (C z t)).player (q z+1) := by
  obtain ⟨D,bound,time,poly,acts⟩ := ok
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp poly
  let a : Machine.Program := ⟨D,time,c,d⟩
  refine ⟨a,fun z t ↦ ?_⟩
  obtain ⟨e,live⟩ := acts z t
  exact Machine.represents (a := a) live le

end BeeKEMVariants.Dynamic.D1Port
