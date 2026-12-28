module

public import Proofs.BeeKEM.PPT.Frontier.MachineDrive
public import Proofs.BeeKEM.PPT.Frontier.MachineCommand

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Phase.Private Phase.Private.Window

namespace Machine

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {M n i z : Nat} {A : Type} {enc : A ↪ Word}

open Inspect (qTag qTag_time)

theorem drive_time (a : Program) (hm : ComputableInPolyTime m encUnary encUnary) :
    (drive a m).Time where
  boot := memory_time a (qTag_time id') length_bits a.fast.boot
  move := by
    have s := ComputableInPolyTime.id' (encIn := encBits)
    have tag := (left_time (right_time s)).decide_eq' (.const [true])
    have v := a.fast.move.comp (right_time (right_time (right_time s)))
    exact tag.ite_decide (parse_time (hm.comp (qTag_time s)) v) (.const (true,false,[]))
  resume := by
    have s := ComputableInPolyTime.fst encBits encBits
    have y := ComputableInPolyTime.snd encBits encBits
    have tag := (left_time (right_time s)).decide_eq' (.const [true])
    have old := right_time (right_time s)
    have lim := unary_max.comp ((qTag_time old).prod (length_bits.comp y))
    have w := a.fast.resume.comp ((right_time old).prod y)
    have z := qTag_time s
    have convertZ : ComputableInPolyTime encUnary encUnary encBits := of_eq fun _ ↦ rfl
    exact tag.ite_decide (memory_time a z lim w)
      (pair_time (convertZ.comp z) (.const absent))

variable {ch : Channel P bits m}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (std : ∀ z, ch.request z = requestCode)
include hm std

theorem raw_client (a : Program) (q r : Nat → Nat) :
    RawClient ch q (raw a ch r) := by
  refine ⟨drive a m,space a,drive_time a hm,space_poly a,?_⟩
  intro z t
  rw [std]
  exact ⟨memory z,acts a m z (toss t) [] (ch.response z) (q z+1)⟩

theorem tagged_client (a : Program) (W : Wire P) (q r : Nat → Nat) :
    FlexClient ch W (tagged a ch W q r) := by
  refine ⟨drive a m,space a,drive_time a hm,space_poly a,?_⟩
  intro z t ids
  rw [std]
  exact ⟨memory z,acts a m z (toss t) (publicCode W z ids) (ch.response z) (q z+1)⟩

end Machine

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
