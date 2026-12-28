module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherParity

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Phase.Traffic.Checkpoints.Check.Paths (Path)

namespace Adaptive

variable {σ : Type} {a : User m} {xs : List (User m)} {d u : Nat}

variable {g d : Public.Group (User m) P}
    (I : Public.Inputs (User m) P) (k : Nat)
    (out : Public.Root (User m) P → Bits n) (t : Nat → Bits n) (w : Nat → Bool)

def readings (tree : Tree (User m) P) (e j : Nat) (xs : List (User m)) :=
  List.ofFn fun i : Fin xs.length ↦ Growing.returned out t w (j+i.val) xs[i] (e+i.val) tree

theorem read_answers (c : User m → Nat) (tree : Tree (User m) P)
    (g : Public.Group (User m) P) (e j : Nat) (xs : List (User m)) :
    (Broadcast.answers I out t w c tree g e j xs).filterMap Broadcast.readResult =
      readings out t w tree e j xs := by
  induction xs generalizing g e j with
  | nil => simp [Broadcast.answers,readings]
  | cons y ys ih =>
    simp only [Broadcast.answers,List.filterMap_cons,Broadcast.readResult,ih]
    simp [readings, List.ofFn_succ, Nat.add_assoc, Nat.add_comm 1]

theorem quiet_setup (a : User m) (xs : List (User m)) :
    ∀ y ∈ Wave.setup a xs, quiet y = true := by
  suffices skip : ∀ y ∈ invitations a xs, quiet y = true by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|later
    · rfl
    exact skip y later
  induction xs with
  | nil => simp [invitations]
  | cons x xs ih =>
    intro y hy
    rw [invitations,List.mem_append,List.mem_cons] at hy
    rcases hy with pre|rfl|del
    · exact ih y pre
    · rfl
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp del
    rfl

theorem guest (leader : Leader a xs g) :
    (responses I k out t w (some g,∅) 0 (wave a xs)).filterMap Broadcast.readResult =
    readings out t w (g.net.materialize g.seen) g.rank 0 xs := by
  obtain ⟨outa,unique⟩ := List.nodup_cons.mp leader.distinct
  have wait : Round.Waiting g.seen (g.net.materialize g.seen) g ∅ xs := by
    refine ⟨unique, fun u mem ↦ leader.sync u (List.mem_cons_of_mem _ mem),?_,
      fun u mem ↦ (leader.members u).mpr (List.mem_cons_of_mem _ mem),
      fun _ _ _ ↦ Finset.notMem_empty _⟩
    intro u mem
    rw [Public.Group.tree, leader.sync u (List.mem_cons_of_mem _ mem)]
  have counter : ∀ u ∈ xs, g.count u + 1 = ctr a xs u := by
    intro u mem
    have ne : u ≠ a := fun h ↦ outa (h ▸ mem)
    simp [ctr,Broadcast.counter,ne,leader.others u ne]
  have noRead : ∀ y ∈ Broadcast.relay (a :: xs) (ctr a xs)
      (xs.zipIdx (startIndex xs)), quiet y = true := by
    intro y mem
    obtain ⟨⟨u,j⟩,_,del⟩ := List.mem_flatMap.mp mem
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp del
    rfl
  rw [wave,responses_split,List.filterMap_append,discard _ _ _ _ _ _ _ noRead,
    List.append_nil,Broadcast.sent_responses I k out t w 0 wait counter,read_answers]

theorem founder (good : (a :: xs).Nodup) (ok : Synced v a xs d) (j : Nat) :
    (responses I k out t w (some d,Broadcast.spent (ctr a xs) xs) j
      (pivot a xs)).filterMap Broadcast.readResult =
    [Growing.returned out t w j a d.rank (d.tree a)] := by
  have wait : Round.Waiting d.seen (d.tree a) d (Broadcast.spent (ctr a xs) xs) [a] := by
    refine ⟨by simp,?_,?_,?_,?_⟩
    · intro u hu
      obtain rfl := List.mem_singleton.mp hu
      exact ok.sync _ List.mem_cons_self
    · intro u hu
      rw [List.mem_singleton.mp hu]
    · intro u hu
      obtain rfl := List.mem_singleton.mp hu
      exact ok.active.member List.mem_cons_self
    intro u hu c hit
    obtain rfl := List.mem_singleton.mp hu
    obtain ⟨z,mem,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hit)
    exact (List.nodup_cons.mp good).1 ((Prod.mk.inj eq).1 ▸ mem)
  have counter : ∀ u ∈ [a], d.count u + 1 = ctr a xs u := by
    simpa using ok.count
  have noRead : ∀ y ∈ sendTo a (ctr a xs a) xs, quiet y = true := by
    intro y mem
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp mem
    rfl
  have first : request a (ctr a xs a) = Broadcast.send (ctr a xs) [a] := rfl
  rw [pivot,responses_split,List.filterMap_append,discard _ _ _ _ _ _ _ noRead,
    List.append_nil,first,Broadcast.sent_responses I k out t w j wait counter]
  rfl

theorem setup_count (a : User m) (xs : List (User m)) :
    challengeCount (invites a xs) = 0 := by
  apply List.countP_eq_zero.mpr
  intro z mem
  have h := invite_only mem
  cases z <;> first | exact Bool.false_ne_true | contradiction

theorem wave_count (a : User m) (xs : List (User m)) :
    challengeCount (waveLog a xs) = xs.length := by
  have skip : challengeCount (Broadcast.relayLog (a :: xs) (ctr a xs)
      (xs.zipIdx (startIndex xs))) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z mem
    obtain ⟨_,_,send⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp send
    exact Bool.false_ne_true
  have append (ys zs : List (Query (User m))) :
      challengeCount (ys ++ zs) = challengeCount ys + challengeCount zs :=
    List.countP_append
  rw [waveLog,append,Broadcast.challenge_count,skip,Nat.add_zero]

theorem readout (good : (a :: xs).Nodup) :
    ∃ g d : Public.Group (User m) P, Leader a xs g ∧ Synced g.seen a xs d ∧
      (responses I k out t w (none,∅) 0 (start a xs)).filterMap Broadcast.readResult =
      readings out t w (g.net.materialize g.seen) (startIndex xs) 0 xs ++
      [Growing.returned out t w xs.length a (lastIndex xs) (d.tree a)] := by
  obtain ⟨g,init,ok,num⟩ := Gather.build I k good
  obtain ⟨d,run,done⟩ := Gather.sync I k ok num
  refine ⟨g,d,ok,done,?_⟩
  rw [start,List.append_assoc,responses_split,init.state,init.log,setup_count,Nat.zero_add,
    responses_split,run.state,run.log,wave_count,Nat.zero_add,List.filterMap_append,
    discard _ _ _ _ _ _ _ (quiet_setup _ _), List.nil_append,List.filterMap_append,
    guest I k out t w ok,founder I k out t w good done,num,done.rank]
  rfl

end Adaptive

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
