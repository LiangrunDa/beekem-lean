module

public import Proofs.BeeKEM.Security.SelectLevelsFoldBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

open Cost (Tick ViewBound)
open Select.Meter.Log (extract extract_value extract_steps extractBound extract_poly)
open Lottery.Audit (wallet wallet_value wallet_steps walletBound wallet_poly)

def omitOne (a : Coord m q) : Mask m q :=
  ⟨fun b ↦ decide (Sum.inl b ≠ a),fun j ↦ decide (Sum.inr j ≠ a)⟩

def justOne (a : Coord m q) : Mask m q :=
  ⟨fun b ↦ decide (Sum.inl b = a),fun j ↦ decide (Sum.inr j = a)⟩

theorem omit_iff {M : Profile m q} {a : Coord m q} :
    Neighborhood.Sub M.leaves (omitOne a) ↔ a ∉ chosen M := by
  rw [mem_chosen]
  constructor
  · intro sub on
    have bad := sub.atCoord a on
    cases a <;> simp [value,omitOne] at bad
  intro no
  constructor
  · intro b on
    exact decide_eq_true fun eq ↦ no (eq ▸ (show value M.leaves (.inl b) = true from on))
  intro j on
  exact decide_eq_true fun eq ↦ no (eq ▸ (show value M.leaves (.inr j) = true from on))

theorem one_iff {a : Coord m q} : (justOne a).OutsideWallet t.log k ↔ a ∉ revealed q k t := by
  rw [Labeling.wallet_iff_permitted,Exposure.revealed_iff,Bool.not_eq_false]
  have one (c : Coord m q) : value (justOne a) c = true ↔ c = a := by
    cases c <;> exact decide_eq_true_iff
  simp only [one,forall_eq]

variable (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (a : Coord m q)

def necessary : Tick Bool :=
  let opt := Charge.scan (omitOne a) hh t
  ⟨decide (opt.value.keep i ≠ h),opt.steps + 6⟩

theorem necessary_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (necessary hh i t a).value = true ↔ a ∈ chosen (required hh i t) := by
  simp only [necessary,Charge.scan_value _ hh t (Family.FinalTests.anchor_bound run),
    decide_eq_true_eq,ne_eq,pick_full hh,run.ready hit,true_and,omit_iff,not_not]

def forbidden : Tick Bool :=
  let data := extract t.log
  let ok := wallet (justOne a) data.value k
  ⟨!ok.value,data.steps + ok.steps + 5⟩

theorem forbidden_iff : (forbidden k t a).value = true ↔ a ∈ revealed q k t := by
  simp only [forbidden,extract_value,wallet_value,Bool.not_eq_true',← Bool.not_eq_true,
    Scan.outsideWallet_iff,one_iff,not_not]

def forbidFee (q : Nat) := extractBound (q+1) + walletBound q (q+1) + 5

theorem forbidden_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (forbidden k t a).steps ≤ forbidFee q := by
  have fit : Meter.Log.Fits (extract t.log).value (q+1) := by
    rw [extract_value]
    exact Meter.Log.fits len views
  exact Nat.add_le_add_right (Nat.add_le_add (extract_steps len) (wallet_steps _ _ k fit)) 5

theorem forbid_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound fun z ↦ forbidFee (q z) :=
  let n := pq.add (PolyBound.const 1)
  ((extract_poly n).add (wallet_poly pq n)).add (PolyBound.const 5)

def needFee (m q h : Nat) := Charge.scanFee m q h + 6

theorem necessary_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (necessary hh i t a).steps ≤ needFee m q h :=
  Nat.add_le_add_right (Charge.scan_steps (omitOne a) hh t len views) _

theorem need_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) : PolyBound fun z ↦ needFee (m z) (q z) (h z) :=
  (Charge.scan_poly pm pq ph).add (PolyBound.const 6)

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
