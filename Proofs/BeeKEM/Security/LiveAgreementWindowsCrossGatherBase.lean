module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossLines
public import Proofs.BeeKEM.Security.LiveBroadcastPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

def invites (a : U) : List U → List (Query U)
  | [] => [.create a 0]
  | x :: xs => invites a xs ++ addedLog a x (xs.length+1) (x :: xs)

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)

theorem build (good : (a :: xs).Nodup) :
    ∃ g, Run I k (none,∅) (Wave.setup a xs) (some g,∅) (invites a xs) ∧
      Leader a xs g ∧ g.rank = xs.length+1 := by
  induction xs with
  | nil =>
    exact ⟨Public.Group.create a (I.initial a),⟨rfl,rfl⟩,Leader.create _ _,rfl⟩
  | cons x xs ih =>
    have prev : (a :: xs).Nodup :=
      List.nodup_cons.mpr ⟨fun h ↦ (List.nodup_cons.mp good).1 (List.mem_cons_of_mem _ h),
        (List.nodup_cons.mp (List.nodup_cons.mp good).2).2⟩
    have out : x ∉ a :: xs := by
      intro hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact (List.nodup_cons.mp good).1 List.mem_cons_self
      exact (List.nodup_cons.mp (List.nodup_cons.mp good).2).1 later
    obtain ⟨h,init,ok,num⟩ := ih prev
    obtain ⟨z,up,yes,rfl⟩ := invite I k ok num out
    rw [Wave.setup,invitations,← List.cons_append,← Wave.setup,invites]
    exact ⟨_,init.append up,yes,(posted.rank ..).trans (congrArg Nat.succ num)⟩

def countAt (a : U) (s : Public.State U P) : Nat := s.1.elim 0 (·.count a)

theorem deliver_count (s : Public.State U P) (a x y : U) (c : Nat) :
    countAt a (I.plain k s (.deliver x c y)).state = countAt a s := by
  rcases s with ⟨_ | h,used⟩
  · rfl
  change (h.deliver x c y).state.elim 0 (·.count a) = h.count a
  unfold Public.Group.deliver
  split
  · rfl
  split_ifs <;> rfl

theorem send_count (s : Public.State U P) (a x : U) (c : Nat) (ys : List U) :
    countAt a (feed I k s (sendTo x c ys)) = countAt a s := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => exact (ih _).trans (deliver_count I k s a x y c)

theorem relay_count (s : Public.State U P) (a : U) (c : U → Nat)
    (us : List U) (rows : List (U × Nat)) :
    countAt a (feed I k s (Broadcast.relay us c rows)) = countAt a s := by
  induction rows generalizing s with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨x,i⟩
    rw [Broadcast.relay,List.flatMap_cons,feed_append,← Broadcast.relay,ih]
    exact send_count ..

def startIndex (xs : List U) := xs.length+1

def lastIndex (xs : List U) := startIndex xs + xs.length

def ctr (a : U) (xs : List U) := Broadcast.counter a (startIndex xs)

def wave (a : U) (xs : List U) :=
  Broadcast.send (ctr a xs) xs ++
    Broadcast.relay (a :: xs) (ctr a xs) (xs.zipIdx (startIndex xs))

def waveLog (a : U) (xs : List U) :=
  Broadcast.records (ctr a xs) (startIndex xs) xs ++
    Broadcast.relayLog (a :: xs) (ctr a xs) (xs.zipIdx (startIndex xs))

structure Synced (v : View) (a : U) (xs : List U) (d : Public.Group U P) : Prop where
  active : Rejoin.Active v (a :: xs) d
  sync : ∀ x ∈ a :: xs, d.inbox x = d.seen
  rank : d.rank = lastIndex xs
  count : d.count a + 1 = ctr a xs a
  sent : ∀ u i, (u,i) ∈ xs.zipIdx (startIndex xs) →
    i ∈ d.seen ∧ i ∉ v ∧ d.net.dag.past i = v

theorem sync (leader : Leader a xs g) (num : g.rank = startIndex xs) :
    ∃ d, Run I k (some g,∅) (wave a xs)
        (some d,Broadcast.spent (ctr a xs) xs) (waveLog a xs) ∧ Synced g.seen a xs d := by
  have active : Rejoin.Active g.seen (a :: xs) g :=
    ⟨Finset.Subset.refl _,fun _ he out ↦ (out he).elim,fun u hu ↦ (leader.members u).mpr hu,
      fun u hu ↦ (leader.sync u hu).symm.subset⟩
  have hello : ∀ u ∈ a :: xs, g.count u + 1 = ctr a xs u ∧ g.inbox u = g.seen := by
    intro u mem
    refine ⟨?_,leader.sync u mem⟩
    by_cases eq : u = a
    · subst u
      simp [ctr,Broadcast.counter,leader.count,num]
    simp [ctr,Broadcast.counter,eq,leader.others u eq]
  obtain ⟨outside,distinct⟩ := List.nodup_cons.mp leader.distinct
  obtain ⟨p,sends,staged⟩ := Broadcast.stage I k active num rfl hello distinct
    (fun {_} mem ↦ List.mem_cons_of_mem _ mem)
  have unique : ((xs.zipIdx (startIndex xs)).map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  obtain ⟨z,relay,delivery,live⟩ := Broadcast.relay_run I k
    (Broadcast.spent (ctr a xs) xs) leader.distinct staged.active unique staged.pending
  refine ⟨z,sends.append relay,live,?_,(congrArg nextId delivery.seen).trans staged.rank,?_,?_⟩
  · intro u hu
    apply Finset.Subset.antisymm (z.sub _)
    rw [delivery.seen]
    intro j mem
    by_cases old : j ∈ g.seen
    · exact live.received _ hu old
    obtain ⟨b,update⟩ := staged.covered j mem old
    exact delivery.got _ hu b j update
  · have num_eq := relay_count I k (some p,Broadcast.spent (ctr a xs) xs) a (ctr a xs)
      (a :: xs) (xs.zipIdx (startIndex xs))
    rw [relay.state] at num_eq
    exact (congrArg Nat.succ num_eq).trans (staged.ready a List.mem_cons_self outside).1
  intro u j hit
  have row := staged.pending u j hit
  rw [delivery.net,delivery.seen]
  exact ⟨row.mem,row.fresh,row.prior⟩

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
