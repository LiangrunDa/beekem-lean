module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBookMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r L W : Nat → Nat} {σ : Nat → Type}

open Pack (Feature Online)
open Pack.Meter (Slicer)
open Pack.Keyed.Meter (Routine)
open Prune.Meter (onlineCost)
open Cost (Tick)
open RandomBits (clipped)
open Filtered.Direct (cuts schedule)

namespace Book

open Pack.Keyed (Policy)
open Lottery.Retry (mean mean_const)

section Local

variable {P : Suite} {m q h n L W : Nat}

def registered (F : Feature m q W) (k : Nat) (D : Online m q L)
    (t : Transcript (User m)) : Prop :=
  ∃ i, ValidMask (Common.all m) k t (Traffic.Guard.guarded D F i t)

theorem register {F : Feature m q W} {k : Nat} {D : Online m q L}
    {t : Transcript (User m)} (real : Replayed t) (fit : ∃ i, Between F k D i t) :
    registered F k D t :=
  let ⟨i,ok⟩ := fit
  ⟨i,ok.valid real⟩

theorem register_iff (F : Feature m q W) (k : Nat) (D : Online m q L)
    {x y : Transcript (User m)} (dag : y.dag = x.dag) (log : y.log = x.log)
    (len : x.log.length ≤ q+1) :
    registered F k D y ↔ registered F (cap (q+1) k) D x := by
  rcases x with ⟨a,b,g,f⟩
  rcases y with ⟨c,d,p,u⟩
  change c = a at dag
  change d = b at log
  subst c d
  exact exists_congr fun i ↦ Cap.valid_iff k (Common.all m)
    (Traffic.Guard.guarded D F i _) len

variable (k : Nat) (G : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (A : Derived.Tagged P n m q)
    (lim : ∀ t, Game.QueryBound (A t) (q+1)) (J : Partition (q+1) 1) (u : Seed n 1 (q+1))
    (pos : 0 < L) (F : Feature m q W) (D : Online m q L)

local notation "a₀" => cap (q+1) k
local notation "V₀" => Policy.profile (fun _ ↦ install P h pos F D)
local notation "A₀" => (fun t ↦ stage J k u (A t))

include lim

theorem stage_iff (ω : Coins (Draw P m q h) (Bits n)) (b : Bool) :
    (V₀ ω.1).Qualifies k (Joint.run k G f A₀ ω b) ↔
      registered F a₀ D (Joint.run a₀ G f A ω b) := by
  have eq : Joint.run a₀ G f A ω b = Joint.run k G f A ω b := by
    unfold Joint.run
    rw [(capped G f (lim _)).same k]
  rw [eq]
  have s := Sampling.Home.whole G f (lim (Derived.tags ω.1)) k J u ω b
  have len : (Joint.run k G f A ω b).log.length ≤ q+1 :=
    (lim _).length (G.derived f).game k (fun _ ↦ b) ω
  exact register_iff F k D (y := Joint.run k G f A₀ ω b) s.1
    (s.2.1.trans (Sampling.Home.keep _ (by rw [Nat.zero_add]; exact len))) len

theorem event (b : Bool) : Joint.omitted k G f A₀ V₀ b =
    {ω | Game.Accept a₀ true (Joint.run a₀ G f A ω b) ∧
      ¬registered F a₀ D (Joint.run a₀ G f A ω b)} := by
  ext ω
  have good : Game.Accept k true (Joint.run k G f A ω b) ↔
      Game.Accept a₀ true (Joint.run a₀ G f A ω b) :=
    (capped G f (lim (Derived.tags ω.1))).accept k (fun _ ↦ b) ω true
  exact and_congr ((Sampling.Home.whole G f (lim (Derived.tags ω.1)) k J u ω b).score.trans good)
    (not_congr (stage_iff k G f A lim J u pos F D ω b))

end Local

end Book

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
