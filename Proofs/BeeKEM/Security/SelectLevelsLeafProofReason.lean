module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofSearch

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

variable {p : Fin (h+1)} {b : Token m q}

def Reason (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) (p : Fin (h+1))
    (c : Coord m q) (b : Token m q) : Prop :=
  ∃ s, (Scan.leaks t.log)[b.2.1.val]? = some (b.2.2.1,s) ∧
    WalletGap.Outcome hh k i t b.2.2.1 s b.1 ∧
    age t b.2.2.1 s b.1 = b.2.2.2.1.val ∧
    WalletGap.Effect k i t b.2.2.1 s b.1 b.2.2.2.2 ∧
    Place h k t p.val b.2.2.1 b.1 c ∧
    ∀ M, (Evidence.byLog q h 0 t).Valid M → Bands.threshold p.val c ≤ level M c →
      linked M t b.2.2.1 s b.1

theorem Reason.report (why : Reason hh k i t p c b) : WalletGap.Report hh k i t b := by
  obtain ⟨s,get,old,num,stage,_⟩ := why
  exact ⟨s,get,old,num,stage⟩

theorem Reason.age_lt (why : Reason hh k i t p c b) : b.2.2.2.1.val < k := by
  obtain ⟨_,_,old,num,_⟩ := why
  exact num ▸ old.1.2

theorem Reason.short (why : Reason hh k i t p c b) {w : Nat} (later : b.2.2.2.1.val < w)
    (ok : (Evidence.byLog q h w t).Valid M) : level M c < Bands.threshold p.val c := by
  obtain ⟨s,get,_,num,_,_,dep⟩ := why
  have leak := Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩)
  obtain ⟨v,free⟩ := TracePlan.valid_iff.mp ok
  exact lt_of_not_ge fun on ↦ AncestorCheck.outside_iff.mp free _ s leak _
    ⟨dep M v on,num.trans_lt later⟩

def explain (p : Fin (h+1)) (c : Coord m q) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) : Tick (Token m q) :=
  let tab := read (pointer p c) t
  let out := locate (tab.value.getD ⟨fun _ ↦ false,fun _ ↦ 0⟩) k i t
  ⟨out.value,tab.steps+out.steps+(m+q+10)⟩

theorem explain_iff (run : Replay.RealLog q hh k t) (pos : 0 < k) (len : t.log.length ≤ q+1)
    (hit : Screen.Accept k i.val t) (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (high : 0 < p.val) (seen : c ∈ Cover.touched i t.log) :
    Reason hh k i t p c (explain p c k i t).value ↔
      level (Evidence.byLog q h k t).optimal c < Bands.threshold p.val c := by
  refine ⟨fun why ↦ why.short why.age_lt (Evidence.optimal_valid _),fun low ↦ ?_⟩
  have bad := (blocked_iff run high).mp low
  simp only [explain,read_value run,Option.getD_some]
  obtain ⟨s,get,trouble,num,stage⟩ := located run.log len hit bad
  have leak := Scan.mem_leaks.mp (List.mem_iff_getElem?.mpr ⟨_,get⟩)
  have broad := prefix_clash run high seen trouble
  refine ⟨s,get,WalletGap.outcome hh full leak broad,num,
    WalletGap.effect run.log hit leak pos broad stage,place run high leak trouble,?_⟩
  intro M ok on
  exact (clash_of_mark trouble ok ((pointer_iff high M c).mpr on)).1

def cost (m q h : Nat) := fee m q h + WalletGap.fee m q + (m+q+10)

theorem explain_steps (p : Fin (h+1)) (c : Coord m q) (k : Nat) (i : Slot q)
    (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (explain p c k i t).steps ≤ cost m q h :=
  Nat.add_le_add_right (Nat.add_le_add (read_steps _ len views) (locate_steps _ k i len views)) _

theorem cost_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (fun z ↦ cost (m z) (q z) (h z)) :=
  ((poly pm pq ph).add (WalletGap.poly pm pq)).add ((pm.add pq).add (PolyBound.const 10))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
