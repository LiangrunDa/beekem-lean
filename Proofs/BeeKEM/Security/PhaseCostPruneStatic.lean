module

public import Proofs.BeeKEM.Security.PhaseCostPruneNormalized
public import Proofs.BeeKEM.Security.PhaseWindowCausal
public import Proofs.BeeKEM.Security.PhaseGame

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Phase.Auto (Cuts)
open FixedCoins (Bounded)
open Pack (Feature Online)

variable {m q n k d B W : Nat} {P : Suite} {Ω : Type}

def plain (M : Fin B → Mask m q) : Online m q B where
  initial i := (M i).initial
  read i j _ := (M i).row j

theorem plain_selected (M : Fin B → Mask m q) (F : Feature m q W)
    (i : Fin B) (t : Transcript (User m)) :
    ((plain M).planWith F.cut).selected i t = M i := rfl

def Covers (M : Fin B → Mask m q) (D : Data (User m) Ω P n)
    (f : Transform Ω n) (k : Nat) (A : Wide.Player P n m) : Prop :=
  ∀ w ω, let t := (D.derived f).game.run A k w ω
         Game.Accept k true t → ∃ i, ValidMask (Common.all m) k t (M i)

theorem stage {M : Fin B → Mask m q} {D : Data (User m) Ω P n}
    {f : Transform Ω n} {A : Wide.Player P n m} (ok : Covers M D f k A)
    (J : Partition (q+1) d) (u : Seed n d (q+1)) (bit : Bool) (ω : Coins Ω (Bits n)) :
    let t := Public.visible ((D.derived f).game.run (Phase.stage J k u A) k (fun _ ↦ bit) ω)
    Game.Accept k true t → ∃ i, ValidMask (Common.all m) k t (M i) := by
  intro t win
  let j := (ticket n d (q+1) u).1
  let p := truncate ((J.ord j).trans (J.le j)) (ticket n d (q+1) u).2
  have hit := game_capture D f A k p bit (J.ord j) ω
  obtain ⟨i,found⟩ := ok _ _ (hit.score.mp win)
  exact ⟨i,hit.valid.mpr (Phase.cover.of_valid _ _ found)⟩

variable {P : Nat → Suite} {bits m q h N B W : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W}

def Shared (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∃ M : Fin (B z) → Mask (m z) (q z),
    ∀ tags, Covers M (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) k (A z tags)

theorem Shared.full (ok : Shared hh K e f A B) : Full J hh K e f A F B := by
  intro z k pos u
  obtain ⟨M,all⟩ := ok z k pos
  refine ⟨plain M,?_⟩
  rintro _ ⟨win,draw,bit,rfl⟩
  obtain ⟨i,found⟩ := stage (all (Derived.tags draw.1)) (J z) u bit draw win
  exact ⟨i,of_valid found⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem Shared.bounded {r : Nat} (ok : Shared hh K e f A (fun _ ↦ r+2)) :
    Bounded J hh K e S f A F :=
  ⟨r,_,Teach.no_exceptions,ok.full.supported⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.StaticMasks
