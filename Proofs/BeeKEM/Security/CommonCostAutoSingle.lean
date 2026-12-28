module

public import Proofs.BeeKEM.Security.CommonCostAutoPermit
public import Proofs.BeeKEM.Security.CommonAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter

open IdealSecret Batch.Path
open Compile (OriginalTests DerivedTests)
open Lottery (RawPolicy FlexPolicy)
open Select.Meter.Actor (DerivedCode originals)
open Route.Meter (RawCert FlexCert)

variable {P : Nat → Suite} {X σ : Nat → Type} {bits m q h L : Nat → Nat}

def rawOnly (hh : ∀ z, 0 < h z) (W : RawPermit P bits m q L)
    (Y : RawPolicy P bits m σ) :
    Compile.Original.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun E V ↦ ∃ X, ∃ B : PlainKit P X bits m q L, W X B ∧ Fast B ∧
    ∃ e fill pad A, Y.base e fill pad ∧ RawPolicy.Allowed Y q A ∧
      RawCert (menus B) (rawSelect B hh e fill A) Y E V

def flexOnly (hh : ∀ z, 0 < h z) (W : FlexPermit P bits m q L)
    (Y : FlexPolicy P bits m q σ) :
    Flex.Machine.Certificate P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * budget q z) :=
  fun E V ↦ ∃ X, ∃ C : TaggedKit P X bits m q L, W X C ∧ Fast C ∧
    ∃ enc fill pad D, Y.base enc fill pad ∧ FlexPolicy.Allowed Y D ∧
      FlexCert (menus C) (flexSelect C hh enc fill D) Y E V

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}

abbrev RawSingle (hh : ∀ z, 0 < h z) (W : RawPermit P bits m q L)
    (Y : RawPolicy P bits m σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :=
  OriginalTests S len (rawOnly hh W Y) Y.unit e

abbrev FlexSingle (hh : ∀ z, 0 < h z) (W : FlexPermit P bits m q L)
    (Y : FlexPolicy P bits m q σ) (S : ∀ z, Sources (P z) Unit)
    (len : ∀ z, (P z).SK → Nat) (enc : ∀ z, (P z).DK → Bits (bits z)) :=
  DerivedTests S len (flexOnly hh W Y) Y.unit enc

section OriginalOutput

variable {W : RawPermit P bits m q L} {Y : RawPolicy P bits m σ}
    {A : Select.Meter.Actor.Original P bits m σ} {B : PlainKit P X bits m q L}

def rawSingle (G : RawSingle hh W Y S len e) : OriginalGames m q h L S e where
  len := len
  fastH := OriginalTests.Key (rawOnly hh W Y) Y.unit
  fastE := OriginalTests.Cipher (rawOnly hh W Y) Y.unit
  fastO := OriginalTests.Output (rawOnly hh W Y) Y.unit
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se
  output := G.output

theorem raw_runs (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (G : RawSingle hh W Y S len e) (base : Y.base e fill pad) (actor : RawPolicy.Allowed Y q A)
    (admit : W X B) (fast : Fast B) :
    (rawSingle G).Runs (rawTests (scheme B) hh e fill pad (originals q A) false) := by
  obtain ⟨u,pu,price⟩ := actor.2
  have ok := raw_ready B hh e fill A pm pq ph pl fast pu price
  have tested := Route.Meter.raw_permits hh e fill pad pm pq ph ok Y A base actor
  dsimp only at tested
  have same := raw_agree B hh e fill A
  rw [same.score hh e fill pad (originals q A)] at tested
  obtain ⟨a,b,c⟩ := tested
  have sub : ∀ E V, RawCert (menus B) (rawSelect B hh e fill A) Y E V →
      rawOnly hh W Y E V :=
    fun _ _ x ↦ ⟨X,B,admit,fast,e,fill,pad,A,base,actor,x⟩
  exact ⟨OriginalTests.include_cert sub a,OriginalTests.include_cert sub b,
    OriginalTests.include_cert sub c⟩

theorem RawGames.single (G : RawGames hh W Y S len e) : RawSingle hh W Y S len e := by
  apply G.restrict
  rintro E V ⟨X,B,admit,fast,e,fill,pad,A,base,actor,code⟩
  exact ⟨X,B,admit,fast,e,fill,pad,A,base,actor,.score code⟩

end OriginalOutput

section DerivedOutput

variable {W : FlexPermit P bits m q L} {Y : FlexPolicy P bits m q σ}
    {D : DerivedCode P bits m q σ} {C : TaggedKit P X bits m q L}

def flexSingle (G : FlexSingle hh W Y S len enc) : DerivedGames m q h S enc where
  len := len
  fastH := DerivedTests.Key (flexOnly hh W Y) Y.unit
  fastE := DerivedTests.Cipher (flexOnly hh W Y) Y.unit
  uniformKey := G.uniformKey
  independent := G.independent
  lengths := G.lengths
  nike := G.nike
  se := G.se

theorem flex_runs (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (G : FlexSingle hh W Y S len enc) (base : Y.base enc fill pad) (actor : FlexPolicy.Allowed Y D)
    (admit : W X C) (fast : Fast C) :
    (flexSingle G).Runs (flexTests (scheme C) hh enc fill pad (Select.Meter.Actor.tagged D) false) := by
  obtain ⟨u,pu,price⟩ := actor.2
  have ok := flex_ready C hh enc fill D pm pq ph pl fast pu price
  have tested := Route.Meter.flex_permits hh enc fill pad pm pq ph ok Y D base actor
  dsimp only at tested
  have same := flex_agree C hh enc fill D
  rw [same.score hh enc fill pad (Select.Meter.Actor.tagged D)] at tested
  obtain ⟨a,b⟩ := tested
  have sub : ∀ E V, FlexCert (menus C) (flexSelect C hh enc fill D) Y E V →
      flexOnly hh W Y E V :=
    fun _ _ x ↦ ⟨X,C,admit,fast,enc,fill,pad,D,base,actor,x⟩
  exact ⟨DerivedTests.include_cert sub a,DerivedTests.include_cert sub b⟩

theorem FlexGames.single (G : FlexGames hh W Y S len enc) : FlexSingle hh W Y S len enc := by
  apply G.restrict
  rintro E V ⟨X,C,admit,fast,enc,fill,pad,D,base,actor,code⟩
  exact ⟨X,C,admit,fast,enc,fill,pad,D,base,actor,.score code⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter
