module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofLast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

variable {p : Fin (h+1)} {b : Token m q} {w : Nat}

def Exact (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (p : Fin (h+1))
    (c : Coord m q) (b : Token m q) : Prop :=
  Reason hh k i t p c b ∧ TracePlan.expiry (base t (pointer p c)).leaves t = ↑b.2.2.2.1.val

theorem lower (ok : (Evidence.byLog q h k t).Valid M) (le : w ≤ k) :
    (Evidence.byLog q h w t).Valid M :=
  TracePlan.transfer ok (TracePlan.outside_iff.mpr
    ((WithTop.coe_le_coe.mpr le).trans (TracePlan.outside_iff.mp (TracePlan.valid_iff.mp ok).2)))

theorem Exact.use (why : Exact hh k i t p c b) (run : Replay.RealLog q hh k t)
    (high : 0 < p.val) (le : w ≤ b.2.2.2.1.val) :
    Bands.threshold p.val c ≤ level (Evidence.byLog q h w t).optimal c := by
  have free : (base t (pointer p c)).leaves.OutsideWallet t.log w :=
    TracePlan.outside_iff.mpr ((WithTop.coe_le_coe.mpr le).trans_eq why.2.symm)
  have ok := TracePlan.transfer (base_valid run (pointer p c)) free
  exact (pointer_iff high _ _).mp (ok.mark_optimal (base_start _ _))

theorem Exact.window (why : Exact hh k i t p c b) (run : Replay.RealLog q hh k t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h) (high : 0 < p.val) (w : Nat) :
    (∃ M, Retention.Good (Evidence.byLog q h w t) i M ∧ Bands.threshold p.val c ≤ level M c)
      ↔ w ≤ b.2.2.2.1.val := by
  constructor
  · rintro ⟨M,ok,on⟩
    exact le_of_not_gt fun lt ↦ (why.1.short lt ok.1).not_ge on
  intro le
  have small := lower (Evidence.byLog q h k t).optimal_valid (le.trans why.1.age_lt.le)
  exact ⟨_,⟨Evidence.optimal_valid _,TracePlan.full_of_valid small full.ge,
    Evidence.optimal_le _⟩,why.use run high le⟩

def first (p : Fin (h+1)) (c : Coord m q) (i : Slot q) (t : Transcript (User m)) :
    Tick (Token m q) :=
  let tab := read (pointer p c) t
  let M := tab.value.getD ⟨fun _ ↦ false,fun _ ↦ 0⟩
  let stop := lastWindow M t
  let out := locate M (stop.value+1) i t
  ⟨out.value,tab.steps+stop.steps+out.steps+(m+q+12)⟩

theorem first_iff (run : Replay.RealLog q hh k t) (pos : 0 < k) (len : t.log.length ≤ q+1)
    (hit : Screen.Accept k i.val t) (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (high : 0 < p.val) (seen : c ∈ Cover.touched i t.log) :
    Exact hh k i t p c (first p c i t).value ↔
      level (Evidence.byLog q h k t).optimal c < Bands.threshold p.val c := by
  refine ⟨fun why ↦ why.1.short why.1.age_lt (Evidence.optimal_valid _),fun low ↦ ?_⟩
  have bad := (blocked_iff run high).mp low
  obtain ⟨lt,eq,free,stop⟩ := last_spec len bad
  simp only [first,read_value run,Option.getD_some]
  obtain ⟨⟨s,get,trouble,num,stage⟩,ageSmall⟩ := located_before lt run.log len hit stop
  have leak := Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩)
  have broad := prefix_clash run high seen trouble
  refine ⟨⟨s,get,WalletGap.outcome hh full leak broad,num,
    WalletGap.effect run.log hit leak pos broad stage,place run high leak trouble,?_⟩,?_⟩
  · intro M ok on
    exact (clash_of_mark trouble ok ((pointer_iff high M c).mpr on)).1
  have le := le_of_not_gt (fun late ↦ AncestorCheck.outside_iff.mp free _ _ leak _
    ⟨trouble.1,num.trans_lt late⟩)
  exact eq.trans (congrArg _ (le_antisymm le (Nat.le_of_lt_succ ageSmall)))

def firstFee (m q h : Nat) := fee m q h + lastFee q + WalletGap.fee m q + (m+q+12)

theorem first_steps (p : Fin (h+1)) (c : Coord m q) (i : Slot q)
    (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (first p c i t).steps ≤ firstFee m q h :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (read_steps _ len views) (last_steps _ len views)) (locate_steps _ _ i len views)) _

theorem first_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ firstFee (m z) (q z) (h z)) :=
  (((poly pm pq ph).add (last_poly pq)).add (WalletGap.poly pm pq)).add
    ((pm.add pq).add (PolyBound.const 12))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
