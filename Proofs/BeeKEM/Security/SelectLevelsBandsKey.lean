module

public import Proofs.BeeKEM.Security.SelectLevelsBandsFixed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)

variable {t : Transcript (User m)} {i j : Slot q} {a : Coord m q}
    {k R d A B : Nat} {hh : 0 < h} {M N : Profile m q} {T : Finset (Coord m q)}

open Phase.Learning.BatchFit.Many.Meter (pow_poly)

def length (m q A : Nat) := ((m+1)+(q+1))^(A+1)

def lineCode (m q A : Nat) : Line m q A ≃ Fin (length m q A) :=
  (Equiv.arrowCongr (Equiv.refl _) finSumFinEquiv).trans finFunctionFinEquiv

abbrev Key (m q h A B : Nat) := AncestorCheck.Token m q × Label m q h A B

def width (m q h A B : Nat) :=
  AncestorCheck.width m q * ((h+1) * (length m q A * length m q B))

def encode (m q h A B : Nat) : Key m q h A B ≃ Fin (width m q h A B) :=
  (Equiv.prodCongr (AncestorCheck.encode _ _)
    ((Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr
      (lineCode m q A) (lineCode m q B)).trans finProdFinEquiv)).trans finProdFinEquiv)).trans
    finProdFinEquiv

theorem width_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (A B : Nat) :
    PolyBound (fun z ↦ width (m z) (q z) (h z) A B) :=
  let one := PolyBound.const 1
  let base := (pm.add one).add (pq.add one)
  (AncestorCheck.width_poly pm pq).mul
    ((ph.add one).mul ((pow_poly base (A+1)).mul (pow_poly base (B+1))))

theorem blocked (run : Replay.RealLog q hh k t)
    (far : ¬ Near (paths (h := h) m q) k R i t) :
    ¬ (Profile.through m h i).leaves.OutsideWallet t.log k := by
  intro free
  have ok := (run.through i).mpr ((PrefixClock.through_iff hh).mp free)
  let c := paths m q (Fin.last h)
  refine far ⟨Fin.last h,Replay.Mixed.encode i c,?_,Replay.Mixed.deep ..,Replay.Mixed.cap i c,
    (Density.agrees_iff.mpr (Density.encode_own i t c)).trans (Nat.zero_le _)⟩
  rwa [show Replay.Mixed.encode i c = Profile.through m h i from end_eq hh i]

def readKey (h A B k : Nat) (i : Slot q) (t : Transcript (User m)) : Key m q h A B :=
  ((WalletGap.read h k i t).value,(read h A B k i t).value)

theorem key_correct (run : Replay.RealLog q hh k t) (pos : 0 < k)
    (len : t.log.length ≤ q+1) (hit : Screen.Accept k i.val t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (far : ¬ Near (paths (h := h) m q) k (A+B) i t) :
    WalletGap.Report hh k i t (readKey h A B k i t).1 ∧ Fixed k i t (readKey h A B k i t).2 :=
  ⟨WalletGap.report hh pos run.log len hit full (blocked run far),read_fixed run hit full far⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands
