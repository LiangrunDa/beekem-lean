module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleOften
public import Mathlib.Tactic.DeriveCountable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Learning

open Prefix (Word word)

variable {B : Nat} {r : Transcript (User m)} {Ω : Type}

deriving instance Countable for Query

abbrev Record (m q : Nat) := Bool → (j : Slot q) → Word m (j.val+1)

def observe (v : Bool → Ω → Transcript (User m)) (x : Ω) : Record m q :=
  fun b j ↦ word (j.val+1) (v b x)

abbrev Cell (q B L : Nat) := Fin B × Slot q × Fin L

abbrev Note (m q B L : Nat) := (Fin B → User m → Bool) × (Cell q B L → Bool)

def slots (q B L : Nat) := B*((q+1)*L)

def bits (m q B L : Nat) := (m+1)*B + slots q B L

theorem cell_count (q B L : Nat) : Fintype.card (Cell q B L) = slots q B L := by
  simp only [Cell,Slot,Fintype.card_prod,Fintype.card_fin,slots]

theorem note_count (m q B L : Nat) : Fintype.card (Note m q B L) = 2^bits m q B L := by
  simp only [Note,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    User,← pow_mul,bits,← pow_add]
  rfl

theorem record_countable : Countable (Record m q) := by unfold Record Word; infer_instance

instance patch_countable : Countable (Prefix.Patch m q) := by
  let f (D : Prefix.Patch m q) := (D.initial,D.words)
  have inj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    exact congrArg₂ Prefix.Patch.mk (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  exact inj.countable

abbrev Directory (m q B L : Nat) :=
  {D : Fin B → Prefix.Patch m q // ∀ w, (D w).Small L}

def empty (m q B L : Nat) : Directory m q B L :=
  ⟨fun _ ↦ ⟨fun _ ↦ false,fun _ ↦ []⟩,fun _ ↦
    ⟨fun _ ↦ Nat.zero_le _,fun _ _ h ↦ False.elim (List.not_mem_nil h)⟩⟩

theorem slots_poly {q B L : Nat → Nat} (pq : PolyBound q) (pb : PolyBound B)
    (pl : PolyBound L) : PolyBound fun z ↦ slots (q z) (B z) (L z) :=
  pb.mul ((pq.add (PolyBound.const 1)).mul pl)

theorem bits_poly {m q B L : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pb : PolyBound B) (pl : PolyBound L) :
    PolyBound fun z ↦ bits (m z) (q z) (B z) (L z) :=
  ((pm.add (PolyBound.const 1)).mul pb).add (slots_poly pq pb pl)

end Learning

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
