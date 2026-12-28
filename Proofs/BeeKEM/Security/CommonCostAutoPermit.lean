module

public import Proofs.BeeKEM.Security.CommonCostAutoFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter

open IdealSecret Batch.Path
open Compile (OriginalTests DerivedTests)
open Lottery (RawPolicy FlexPolicy)
open Select.Meter.Actor (DerivedCode originals)
open Census.Meter (RawCert FlexCert)

abbrev RawPermit (P : Nat → Suite) (bits m q L : Nat → Nat) :=
  ∀ X, PlainKit P X bits m q L → Prop

abbrev FlexPermit (P : Nat → Suite) (bits m q L : Nat → Nat) :=
  ∀ X, TaggedKit P X bits m q L → Prop

variable {P : Nat → Suite} {X σ : Nat → Type} {bits m q h L : Nat → Nat}

def rawClass (hh : ∀ z, 0 < h z) (W : RawPermit P bits m q L)
    (Y : RawPolicy P bits m σ) :
    Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun E V ↦ ∃ X, ∃ B : PlainKit P X bits m q L, W X B ∧ Fast B ∧
    ∃ e fill pad A, Y.base e fill pad ∧ RawPolicy.Allowed Y q A ∧
      RawCert (menus B) (qualifiers m) (rawSelect B hh e fill A) Y E V

def flexClass (hh : ∀ z, 0 < h z) (W : FlexPermit P bits m q L)
    (Y : FlexPolicy P bits m q σ) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun E V ↦ ∃ X, ∃ C : TaggedKit P X bits m q L, W X C ∧ Fast C ∧
    ∃ enc fill pad D, Y.base enc fill pad ∧ FlexPolicy.Allowed Y D ∧
      FlexCert (menus C) (qualifiers m) (flexSelect C hh enc fill D) Y E V

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

abbrev RawGames (hh : ∀ z, 0 < h z) (W : RawPermit P bits m q L)
    (Y : RawPolicy P bits m σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  OriginalTests S len (rawClass hh W Y) Y.unit e

abbrev FlexGames (hh : ∀ z, 0 < h z) (W : FlexPermit P bits m q L)
    (Y : FlexPolicy P bits m q σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  DerivedTests S len (flexClass hh W Y) Y.unit enc

section OriginalOutput

variable {W : RawPermit P bits m q L} {Y : RawPolicy P bits m σ}
    {A : Select.Meter.Actor.Original P bits m σ} {B : PlainKit P X bits m q L}

def rawGames (G : RawGames hh W Y S len e) : OriginalGames m q h L S e where
  len := len
  fastH := OriginalTests.Key (rawClass hh W Y) Y.unit
  fastE := OriginalTests.Cipher (rawClass hh W Y) Y.unit
  fastO := OriginalTests.Output (rawClass hh W Y) Y.unit
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se
  output := G.output

theorem raw_accepts (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (G : RawGames hh W Y S len e) (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A)
    (admit : W X B) (fast : Fast B) :
    (rawGames G).Accepts (rawTests (scheme B) hh e fill pad (originals q A)) := by
  obtain ⟨u,pu,price⟩ := actor.2
  have ok := raw_ready B hh e fill A pm pq ph pl fast pu price
  have tested := Census.Meter.raw_permits hh e fill pad pm pq ph ok (qualify m q) Y A base actor
  dsimp only at tested
  have same := raw_agree B hh e fill A
  rw [same.score hh e fill pad (originals q A),
    same.probe (everyone m) hh e fill pad (originals q A)] at tested
  obtain ⟨a,b,c,d,f,g⟩ := tested
  have sub : ∀ E V, RawCert (menus B) (qualifiers m) (rawSelect B hh e fill A) Y E V →
      rawClass hh W Y E V :=
    fun _ _ x ↦ ⟨X,B,admit,fast,e,fill,pad,A,base,actor,x⟩
  constructor
  · rintro (_ | _)
    · exact OriginalTests.include_cert sub a
    · exact OriginalTests.include_cert sub d
  · rintro (_ | _)
    · exact OriginalTests.include_cert sub b
    · exact OriginalTests.include_cert sub f
  · rintro (_ | _)
    · exact OriginalTests.include_cert sub c
    · exact OriginalTests.include_cert sub g

end OriginalOutput

section DerivedOutput

variable {W : FlexPermit P bits m q L} {Y : FlexPolicy P bits m q σ}
    {D : DerivedCode P bits m q σ} {C : TaggedKit P X bits m q L}

def flexGames (G : FlexGames hh W Y S len enc) : DerivedGames m q h S enc where
  len := len
  fastH := DerivedTests.Key (flexClass hh W Y) Y.unit
  fastE := DerivedTests.Cipher (flexClass hh W Y) Y.unit
  uniformKey := G.uniformKey
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se

theorem flex_accepts (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (G : FlexGames hh W Y S len enc) (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y D)
    (admit : W X C) (fast : Fast C) :
    (flexGames G).Accepts (flexTests (scheme C) hh enc fill pad (Select.Meter.Actor.tagged D)) := by
  obtain ⟨u,pu,price⟩ := actor.2
  have ok := flex_ready C hh enc fill D pm pq ph pl fast pu price
  have tested := Census.Meter.flex_permits hh enc fill pad pm pq ph ok (qualify m q) Y D base actor
  dsimp only at tested
  have same := flex_agree C hh enc fill D
  rw [same.score hh enc fill pad (Select.Meter.Actor.tagged D),
    same.probe (everyone m) hh enc fill pad (Select.Meter.Actor.tagged D)] at tested
  obtain ⟨a,b,d,f⟩ := tested
  have sub : ∀ E V, FlexCert (menus C) (qualifiers m) (flexSelect C hh enc fill D) Y E V →
      flexClass hh W Y E V :=
    fun _ _ x ↦ ⟨X,C,admit,fast,enc,fill,pad,D,base,actor,x⟩
  constructor
  · rintro (_ | _)
    · exact DerivedTests.include_cert sub a
    · exact DerivedTests.include_cert sub d
  · rintro (_ | _)
    · exact DerivedTests.include_cert sub b
    · exact DerivedTests.include_cert sub f

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter
