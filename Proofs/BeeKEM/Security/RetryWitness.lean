module

public import Proofs.BeeKEM.Security.RetryLayout
public import Proofs.BeeKEM.Security.RetryEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {m q h L M B u a r w : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

abbrev Generators (m q L w : Nat → Nat) := ∀ z, Nat → Generator (m z) (q z) (L z) (w z)

def options (G : Generators m q L w) : Meter.Menus m q (fun z ↦ L z * 2^(w z)) :=
  fun z k ↦ (G z k).menu

variable (G : Generators m q L w) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Witnesses (d : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ b) (x,y))
    clear (q z) k t = true →
      ∀ i : Slot (q z), Screen.Accept k i.val t → (G z k).Supports i k t (d z)

variable {G hh K e S f A} {d : Nat → Nat}

theorem Witnesses.frequent (ok : Witnesses G hh K e S f A d) :
    Frequent (options G) hh K e S f A (fun z ↦ L z * 2^(d z)) := by
  intro z k hk b
  exact (ok z k hk b).mono fun x hx y _ pass ↦ (G z k).rich k _ (hx y pass)

def layouts (F : Sharing.Tables m q L) (positive : ∀ z, 0 < L z) :
    Generators m q L (fun z ↦ m z+1+(q z+1)) :=
  fun z k ↦ layout (F z k) (positive z)

theorem of_profiles {F : Sharing.Tables m q L} (positive : ∀ z, 0 < L z)
    (ok : Sharing.Supported F hh K e S f A d) :
    Witnesses (layouts F positive) hh K e S f A d := by
  intro z k hk b
  refine (ok z k hk b).mono fun x hx y ↦ ?_
  intro D t pass i sc
  exact supported (positive z) ((clear_iff t).mp pass i sc) (hx y pass i sc)

theorem cost (pl : PolyBound L) (pd : Cover.Logarithmic d) :
    PolyBound (length (fun z ↦ L z * 2^(d z))) :=
  length_poly (pl.mul (Cover.log_iff.mp pd))

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry
