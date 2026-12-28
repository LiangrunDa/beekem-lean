module

public import Proofs.BeeKEM.Security.PhaseTrafficLongCode
public import Proofs.BeeKEM.Security.PhaseWindowCausal
public import Proofs.BeeKEM.Security.PhaseGame
public import Proofs.BeeKEM.Security.GeneralWideRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

variable {m q k e : Nat} {x : User m} {s : View} {i : Wide.Slot q}
    {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {X : Mask m q} {use : Common.Access m}

open Learning.BatchFit.Prune

def Clear (q : Nat) (t : Transcript (User m)) :=
  Common.clear q (Common.all m) (t.log.length+1) t = true

theorem of_big (time : Timeline t.dag t.log) (seq : Serial 1 t.log)
    (big : Keeps k t.log) (ok : Common.clear q (Common.all m) k t = true) : Clear q t :=
  (clear_iff time seq (by_length (Nat.lt_succ_self _))).mpr
    ((clear_iff time seq big).mp ok)

theorem by_none (none : ∀ u v, Query.compromise u v ∉ t.log) : Clear q t :=
  Common.clear_iff.mpr ⟨⟨fun _ ↦ true,fun _ ↦ true⟩,fun _ _ ↦ rfl,
    fun _ _ ↦ ⟨fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩,fun u v mem ↦ (none u v mem).elim⟩

theorem Clear.all (ok : Clear q t) (time : Timeline t.dag t.log) (seq : Serial 1 t.log)
    (k : Nat) : Common.clear q (Common.all m) k t = true := by
  obtain ⟨a,b⟩ := (clear_iff time seq (by_length (Nat.lt_succ_self _))).mp ok
  exact Scan.outsideWallet_iff.mpr ((outside time seq).down a b)

theorem Clear.between (ok : Clear q t) (time : Timeline t.dag t.log) (seq : Serial 1 t.log)
    (k : Nat) : Between (Feature.author m q) k (mark (snapshot q t.log)) 0 t :=
  let sub := (clear_iff time seq (by_length (Nat.lt_succ_self _))).mp ok
  ⟨sub.1,sub.2,outside time seq⟩

theorem Clear.window {lo hi : Nat} {v : Transcript (User m)} (ok : Clear q t)
    (hit : Captures lo hi 0 k [] t v)
    (time : Timeline t.dag t.log) (seq : Serial 1 t.log) : Clear q v := by
  have good := ok.all time seq (v.log.length+1)
  obtain ⟨X,valid⟩ := Common.clear_iff.mp good
  refine Common.clear_iff.mpr ⟨X,?_⟩
  rw [Common.ValidMask,hit.1,hit.2.1]
  rw [hit.2.1] at valid
  exact Phase.cover_iff.mp (Phase.cover.of_valid lo hi valid)

theorem buckets {pool : Set (Learning.HeldOut.Trace m)}
    (ok : ∀ t ∈ pool, Timeline t.dag t.log ∧ Serial 1 t.log ∧ Clear q t) :
    Shard.Buckets (rule m q) k 2 pool := by
  intro c
  refine ⟨mark (finFunctionFinEquiv.symm c),?_⟩
  rintro y ⟨inside,rfl⟩
  obtain ⟨time,seq,clear⟩ := ok _ inside
  change ∃ i, Between (Feature.author m q) k
    (mark (finFunctionFinEquiv.symm (finFunctionFinEquiv (snapshot q y.log)))) i y
  rw [Equiv.symm_apply_apply]
  exact ⟨0,clear.between time seq k⟩

variable {P : Suite} {Ω : Type} {n d : Nat}

def Supports (q : Nat) (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (A : Wide.Player P n m) : Prop :=
  ∀ w ω, let t := (D.derived f).game.run A k w ω
         Game.Accept k true t → Clear q t

theorem absence {U T V R : Type} (G : Game U V T R) (k : Nat) (ω : V)
    (w : Nat → Bool) {A : Game.Player U R} (never : Wide.NeverCompromise A) :
    ∀ u v, Query.compromise u v ∉ (G.run A k w ω).log := by
  have go (j : Nat) (x : T) (a : Strategy U R) (ok : Wide.NoCompromise a) (u : U) (v : View) :
      Query.compromise u v ∉ (G.execute k ω w j x a).log := by
    induction a generalizing j x with
    | stop => exact fun h ↦ by contradiction
    | ask r next ih =>
      intro mem
      rcases List.mem_cons.mp mem with head | tail
      · cases r with
        | compromise a => exact ok.1 a rfl
        | _ => contradiction
      · exact ih _ _ _ (ok.2 _) tail
  exact go _ _ _ (never _)

theorem never {A : Wide.Player P n m} (ok : Wide.NeverCompromise A)
    (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat) : Supports q D f k A :=
  fun w ω _ ↦ by_none (absence _ k ω w ok)

theorem staged {D : Data (User m) Ω P n} {f : Transform Ω n}
    {A : Wide.Player P n m} (ok : Supports q D f k A)
    (J : Partition (q+1) d) (u : Seed n d (q+1)) (bit : Bool) (ω : Coins Ω (Bits n)) :
    let t := Public.visible ((D.derived f).game.run (Phase.stage J k u A) k (fun _ ↦ bit) ω)
    Game.Accept k true t → Timeline t.dag t.log ∧ Serial 1 t.log ∧ Clear q t := by
  intro v win
  let j := (ticket n d (q+1) u).1
  let p := truncate ((J.ord j).trans (J.le j)) (ticket n d (q+1) u).2
  have hit := game_capture D f A k p bit (J.ord j) ω
  refine ⟨(real_log_derived D k ω (fun _ ↦ bit) (Phase.stage J k u A) f).time,
    Pack.serial_derived D f (Phase.stage J k u A) k (fun _ ↦ bit) ω,?_⟩
  exact (ok _ _ (hit.score.mp win)).window hit
    (real_log_derived D k _ _ A f).time (Pack.serial_derived D f A k _ _)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
