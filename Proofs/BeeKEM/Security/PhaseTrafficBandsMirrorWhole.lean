module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorSwitch
public import Proofs.BeeKEM.Security.LiveWaveRoundSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

namespace Example

open Live.Growing Live.Growing.RepeatedRecovery
open Broadcast.CommonRound
open IdealSecret
variable {P : Suite} {p n : Nat} {xs : List (User m)} {w : Watch}
    {u : User m} {z : Public.Group (User m) P} {y : Query (User m)}

local notation "team" => a :: b :: xs
local notation "startOp" => Growing.RepeatedRecovery.target p xs.length

open Live.Wave

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n) (k : Nat)
    (world : Nat → Bool) (v : Ω) (tape : Nat → Bits n)

abbrev Judge (m : Nat) (P : Suite) (n : Nat) := Round.Judge (User m) P n

structure Whole (k : Nat) (t : Transcript (User m)) : Prop extends Round.Complete t k where
  unexposed : ∀ u s, Query.compromise u s ∉ t.log

theorem whole_run (judge : Judge m P n) :
    let t := (D.derived f).game.run (Round.player judge) k world (v,tape)
    Whole k t ∧ ∃ hs, t.guess = judge hs := by
  let I := D.publicInputs v
  obtain ⟨b,state,joined,_⟩ := Wave.start I k
  intro tr
  let out := fun (p : Public.Root (User m) P) ↦ f v p.op (D.rootOutput v p)
  have eq : Public.visible tr =
      Round.result k I b judge out (Controller.schedule world tape) := by
    unfold tr
    rw [D.derived_tree]
    exact Round.execute k I b judge _ _ state joined
  have calls : tr.log = Round.allLog k I b := congrArg Transcript.log eq
  refine ⟨⟨Round.complete k I b joined state (congrArg Transcript.dag eq) calls,?_⟩,
    ⟨_,congrArg Transcript.guess eq⟩⟩
  intro u s leak
  rw [calls] at leak
  rcases List.mem_append.mp leak with first|second
  · exact ((record_kind I k _ _ (initial_setup _ _) _ first).2 _ _) rfl
  · exact Round.no_compromise I b _ _ _ second

theorem whole_scores :
    let t := (D.derived f).game.run (Round.player (fun _ ↦ true)) k world (v,tape)
    Whole k t ∧ ∀ u : User m, Screen.Accept k (Round.op u - 1) t := by
  obtain ⟨all,_,yes⟩ := whole_run D f k world v tape (fun _ ↦ true)
  refine ⟨all,fun x ↦ ?_⟩
  have back : Round.op x - 1 + 1 = Round.op x := by unfold Round.op; omega
  obtain ⟨c,ask⟩ := all.challenged x
  exact ⟨⟨all.predicate,yes⟩,⟨x,c,back.symm ▸ ask⟩,x,back.symm ▸ all.updated x⟩

variable {k : Nat}

theorem Whole.zero (h : Whole k t) (q : Nat) :
    count q k (Common.all m) t false = 0 ∧ Common.clear q (Common.all m) k t = true :=
  no_leak h.unexposed

theorem Whole.test (h : Whole k t) : Test r q k t :=
  ⟨(h.zero q).2,min_le_of_right_le ((h.zero q).1.le.trans (Nat.zero_le _))⟩

theorem Whole.many (h : Whole k t) (room : 2*m+1 ≤ q+1) :
    m+1 ≤ count q k (Common.all m) t true := by
  let M := Common.least q (Common.all m) t
  have all : people t.log M = Finset.univ := by
    ext x
    have lim : Round.op x ≤ q+1 := by unfold Round.op; omega
    let i := Repeated.slot q (Round.op x)
    have eq : i.val+1 = Round.op x := by
      rw [show i = Repeated.slot q (Round.op x) from rfl,Repeated.slot_val lim]
      unfold Round.op
      omega
    obtain ⟨c,ask⟩ := h.challenged x
    have read : Query.challenge x c (i.val+1) ∈ t.log := by rwa [eq]
    have up : Query.update x (i.val+1) ∈ t.log := by rw [eq];exact h.updated x
    exact iff_of_true (target_owner (t := t) ⟨⟨_,_,rfl,read⟩,_,up⟩ up) (Finset.mem_univ x)
  have le := people_le (qs := t.log) (X := M) (Y := retained q k t.log)
  rw [all,Finset.card_univ,show Fintype.card (User m) = m+1 from Fintype.card_fin _] at le
  exact le

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
