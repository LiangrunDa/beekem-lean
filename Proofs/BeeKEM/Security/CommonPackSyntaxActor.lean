module

public import Proofs.BeeKEM.Security.CommonPackSyntaxProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {Ω : Type} {P : Suite} {n m q W : Nat}

theorem linear_reads (use : Access m) (b : Bool) (rs : List (Request (User m))) :
    Public.ReadsOnly (P := P) (n := n) (fun u c ↦ use u c = true) (linear b rs) := by
  induction rs with
  | nil => trivial
  | cons r rs ih => exact ⟨fun _ _ _ _ _ _ ↦ rfl,fun _ ↦ ih⟩

theorem Form.build_iff_readers (S : Form (User m)) (F : Feature m q W)
    (use : Access m) (k B : Nat) (D : Data (User m) Ω P n)
    (f : Transform Ω n) (x : Ω) (y : Nat → Bits n) (world : Nat → Bool) (pos : 0 < B) :
    (S.build F use k B).isSome = true ↔
      ∃ T : Feature.Table m q B W, ∀ A, S.Allows A →
        Public.Reads (fun a c ↦ use a c = true) A →
        let t := (D.derived f).game.run A k world (x,y)
        Game.Accept k true t → F.Accepts use k T (Public.visible t) := by
  rw [S.build_iff F use k B pos]
  refine exists_congr fun T ↦ ⟨fun ok _ h _ win ↦
    ok _ (h.scored k D f x y world win),?_⟩
  intro ok t hit
  obtain ⟨mem,win⟩ := (Form.mem_scored k _).mp hit
  obtain ⟨rs,admit,ev⟩ := Form.path (P := P) (n := n) mem
  have eq : Public.visible ((D.derived f).game.run (fun _ ↦ linear t.guess rs) k world (x,y)) = t := by
    rw [D.derived_tree,ev]
  rw [← eq] at win
  exact eq ▸ ok _ admit (fun _ ↦ linear_reads use _ _) win

structure Program (P : Suite) (n m q : Nat) where
  state : Type
  spec : Form (User m)
  use : Access m
  init : (Slot q → P.PK) → state
  select : spec.Control state (Input P m n)

def Program.actor (C : Program P n m q) : Derived.Tagged P n m q := fun tag ↦
  C.spec.play (trim C.use) C.select (C.init tag)

namespace Program

variable {P : Nat → Suite} {bits m q B W h : Nat → Nat}
    (C : ∀ z, Program (P z) (bits z) (m z) (q z))

def forms : Forms m := fun z _ ↦ (C z).spec

def actors : Derived.Actors P bits m q := fun z ↦ (C z).actor

theorem allows : (forms C).Allows (actors C) :=
  fun _ _ _ _ ↦ Form.allows_play _ _ _ _

theorem bounded (short : ∀ z, (C z).spec.limit ≤ q z + 1) :
    ∀ z tag, Game.QueryBound (actors C z tag) (q z + 1) :=
  (forms C).bounded (actors C) (allows C) short

variable (F : ∀ z, Feature (m z) (q z) (W z)) (pos : ∀ z, 0 < B z)

def design : Feature.Schema m q B W := ⟨pos,fun z _ ↦ F z,fun z _ ↦ (C z).use⟩

def schedule :=
  (design C F pos).schedule ((forms C).tables (design C F pos))

theorem reads : (schedule C F pos).Reads (actors C) :=
  fun _ _ _ _ ↦ Form.reads_play _ _ _ _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (sources : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))

theorem covered (ok : ∀ z, (C z).spec.checkAll (F z) (C z).use (B z) = true) :
    (schedule C F pos).Covered hh K e sources f (actors C) :=
  (forms C).covered (design C F pos) (actors C) hh K e sources f
    ((Forms.fixed_iff (fun z ↦ (C z).spec) F (fun z ↦ (C z).use) pos).mpr ok) (allows C)

end Program
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
