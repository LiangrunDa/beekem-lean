module

public import Proofs.BeeKEM.Security.PhaseTrafficOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open Wide.Select.Common.Pack

variable {pre post front back : List (Query (User m))} {r : Query (User m)}

def Permit (g : DAG) (pre : List (Query (User m))) : Query (User m) → Prop
  | .compromise u v => Snapshot pre u v
  | .challenge _ _ i => 0 < i → ∀ u v, Query.compromise u v ∈ pre →
      ∀ l ∈ g.atEvent i, 0 < l → Query.update u l ∈ pre → l ∈ v
  | _ => True

def Steps (g : DAG) (pre qs : List (Query (User m))) : Prop :=
  ∀ left r right, qs = left ++ r :: right → Permit g (pre ++ left) r

theorem cons : Steps g pre (r :: post) ↔ Permit g pre r ∧ Steps g (pre ++ [r]) post := by
  constructor
  · intro h
    refine ⟨by simpa using h [] r post rfl,?_⟩
    intro left b right eq
    simpa [List.append_assoc] using h (r :: left) b right (by simp [eq])
  · rintro ⟨now,later⟩ (_|⟨u,left⟩) b right eq
    · obtain ⟨rfl,_⟩ := List.cons.inj eq
      simpa using now
    · obtain ⟨rfl,rest⟩ := List.cons.inj eq
      simpa [List.append_assoc] using later left b right rest

theorem Snapshot.extend (ok : Snapshot pre x s)
    (time : (pre ++ Query.compromise x s :: post).Pairwise Opening.Earlier)
    (positive : ∀ l ∈ s, 0 < l) : Snapshot (pre ++ Query.compromise x s :: post) x s := by
  have no (q : Query (User m)) (mem : issued q ∈ s) : q ∉ post := by
    intro hit
    have prior := (List.pairwise_cons.mp (List.pairwise_append.mp time).2.1).1 _ hit
    exact (Nat.lt_irrefl _ (prior _ _ rfl (positive _ mem) _ mem)).elim
  have joined (a l) (mem : l ∈ s) : Query.add a x l ∈ pre ++ Query.compromise x s :: post ↔
      Query.add a x l ∈ pre := by
    simp [no (.add a x l) mem]
  rcases ok with ⟨⟨o,mem,u,rot⟩,order⟩ | ⟨c,⟨⟨a,ctr,hc⟩,pos,b,up⟩,seen,le⟩
  · refine .inl ⟨⟨o,mem,u,List.mem_append_left _ rot⟩,?_⟩
    intro e seen up j old a add
    have prior : Query.update x e ∈ pre := by
      simpa [no (.update x e) seen] using up
    exact order _ seen prior _ old _ ((joined a j old).mp add)
  · refine .inr ⟨c,⟨⟨a,ctr,List.mem_append_left _ hc⟩,pos,b,List.mem_append_left _ up⟩,seen,?_⟩
    have same : Scan.added (pre ++ Query.compromise x s :: post) s x = Scan.added pre s x := by
      ext j
      rw [Scan.mem_added, Scan.mem_added]
      exact and_congr_right fun old ↦ exists_congr fun u ↦ joined u j old
    rwa [Scan.lastAdd,same]

theorem Steps.earlier (ok : Steps g [] qs) (log : Actual g qs)
    (time : qs.Pairwise Opening.Earlier) (clock : qs.Pairwise Ordered) (d : Nat) :
    EarlierOwn g qs d := by
  rintro left u v right rfl
  have positive := log.positive u v (by simp)
  have snapshot : Snapshot left u v := ok left (.compromise u v) right rfl
  refine ⟨fun _ ↦ snapshot.extend time positive,?_⟩
  rintro ⟨⟨b,c,hit⟩,pd,_⟩ l prior pl rot
  obtain ⟨front,back,rfl⟩ := List.append_of_mem hit
  have le := (Finset.mem_insert.mp prior).elim Eq.le (fun h ↦ (g.ranked h).le)
  have before : Query.update u l ∈ front := by
    rcases List.mem_append.mp rot with yes | tail
    · exact yes
    have later : Query.update u l ∈ back := by simpa using tail
    have after := (List.pairwise_cons.mp (List.pairwise_append.mp clock).2.1).2
    have asked := (List.pairwise_cons.mp (List.pairwise_append.mp after).2.1).1 _ later
    exact (le.not_gt (asked _ _ _ rfl pl)).elim
  have check := ok (left ++ .compromise u v :: front) (.challenge b c d) back (by simp)
  have present : l ∈ v := check pd u v (by simp) l prior pl (by simp [before])
  have prev := (List.pairwise_cons.mp (List.pairwise_append.mp time).2.1).1 _ rot
  exact (Nat.lt_irrefl l (prev _ _ rfl pl _ present)).elim

theorem Steps.scheduled (ok : Steps g [] qs) (log : RealLog g qs)
    (time : qs.Pairwise Opening.Earlier) (clock : qs.Pairwise Ordered) : Scheduled g qs :=
  fun d point ↦ (ok.earlier log.toActual time clock d).rule log point

end Traffic
end Proofs.BeeKEM.Security.Live.Phase
