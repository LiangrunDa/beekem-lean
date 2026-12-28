module

public import Proofs.BeeKEM.Security.CommonPackMain
public import Proofs.BeeKEM.Security.CommonPackRepeat

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

structure Schedule (m q B : Nat → Nat) where
  pos : ∀ z, 0 < B z
  table : ∀ z, Nat → Online (m z) (q z) (B z)
  slice : ∀ z, Nat → Slice (m z) (q z)
  causal : ∀ z k, Causal (slice z k)
  use : ∀ z, Nat → Access (m z)

def earlier (pos : ∀ z, 0 < B z) (D : ∀ z, Nat → Online (m z) (q z) (B z)) :
    Schedule m q B :=
  ⟨pos,D,fun _ _ ↦ beforeRow,fun _ _ ↦ causal_before,fun z _ ↦ all (m z)⟩

def including (pos : ∀ z, 0 < B z) (D : ∀ z, Nat → Online (m z) (q z) (B z)) :
    Schedule m q B :=
  ⟨pos,D,fun _ _ ↦ throughRow,fun _ _ ↦ causal_through,fun z _ ↦ all (m z)⟩

def width (q B : Nat → Nat) := fun z ↦ B z * 2^(q z+1)

namespace Schedule

variable (F : Schedule m q B)

def designs : Series m q (width q B) (fun _ ↦ 1) :=
  fun z k ↦ ((F.table z k).planWith (F.slice z k)).earliest (F.pos z) k (F.use z k)

variable (hh : ∀ z, 0 < h z) (g : ∀ z, MapKey (P z) (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))

def locators (A : Derived.Actors P bits m q) : Decoders P bits m q h (width q B) B :=
  fun z k ↦ checked (e z) ((F.table z k).scan.searchWith (F.slice z k) (hh z) (g z)
    (fill z) k (A z) (pad z)).decoder

theorem conforms (A : Derived.Actors P bits m q) (z k : Nat) :
    Conforms (F.locators hh g fill pad e A z k)
      (active (F.designs z k) (hh z) (g z) (fill z) (A z) (pad z)) :=
  ((F.table z k).safeCompleteWith (F.slice z k) (F.pos z) (hh z) (g z) (fill z) k (A z) (pad z)
    (F.use z k) (repeatsWith _ _ _ _ _ _ _ (F.causal z k))).checked_conforms (e z)

theorem sound (z k : Nat) :
    Sound (F.designs z k) (fun u c ↦ F.use z k u c = true) :=
  (F.table z k).soundWith (F.slice z k) (F.pos z) k (F.use z k)

def rawTests (A : Actors P bits m) :=
  rawPlans F.designs (F.locators hh (fun z ↦ plain (e z)) fill pad e (fun z _ ↦ A z))
    hh fill pad e A

def flexTests (enc : ∀ z, (P z).DK → Bits (bits z)) (A : Derived.Actors P bits m q) :=
  flexPlans F.designs (F.locators hh (fun z ↦ derived (enc z)) fill pad e A)
    hh fill pad enc A

def Reads (A : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ t, Public.Reads (fun u c ↦ F.use z k u c = true) (A z t)

theorem reads_all (allRead : ∀ z k, F.use z k = all (m z)) (A : Derived.Actors P bits m q) :
    F.Reads A := by
  intro z k _ t
  rw [allRead]
  simpa only [all,eq_self] using Public.Reads.all (A z t)

end Schedule

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Online
