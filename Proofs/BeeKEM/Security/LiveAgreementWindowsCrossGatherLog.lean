module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

def Source (a : U) (xs : List U) (x : U) (e : Nat) : Prop :=
  (x,e) ∈ xs.zipIdx (startIndex xs) ∨ (x = a ∧ e = lastIndex xs)

theorem Source.bounds (sent : Source a xs x i) :
    startIndex xs ≤ i ∧ i ≤ lastIndex xs := by
  rcases sent with guest|⟨_,rfl⟩
  · exact ⟨(List.mem_zipIdx guest).1,(List.mem_zipIdx guest).2.1.le⟩
  exact ⟨Nat.le_add_right _ _,le_rfl⟩

theorem Source.unique (good : (a :: xs).Nodup)
    (left : Source a xs x i) (right : Source a xs x j) : i = j := by
  obtain ⟨out,distinct⟩ := List.nodup_cons.mp good
  rcases left with l|⟨lx,rfl⟩ <;> rcases right with r|⟨rx,rfl⟩
  · obtain ⟨low,_,first⟩ := List.mem_zipIdx l
    obtain ⟨high,_,second⟩ := List.mem_zipIdx r
    have eq := distinct.getElem_inj_iff.mp (first.symm.trans second)
    omega
  · exact (out (rx ▸ List.fst_mem_of_mem_zipIdx l)).elim
  · exact (out (lx ▸ List.fst_mem_of_mem_zipIdx r)).elim
  rfl

def Invites (xs : List U) : Query U → Prop
  | .add _ _ e => e < startIndex xs
  | .create .. | .deliver .. => True
  | _ => False

theorem invite_only {z : Query U} (mem : z ∈ invites a xs) : Invites xs z := by
  induction xs with
  | nil =>
    obtain rfl := List.mem_singleton.mp mem
    trivial
  | cons b bs ih =>
    rcases List.mem_append.mp mem with old|last
    · specialize ih old
      cases z <;> first | trivial | exact Nat.lt_succ_of_lt ih
    rcases List.mem_cons.mp last with rfl|more
    · exact Nat.lt_succ_self _
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp more
    trivial

variable [DecidableEq U]

def entries (a : U) (xs : List U) : Query U → Prop
  | .update u e => Source a xs u e
  | .challenge u c e => Source a xs u e ∧ c = ctr a xs u
  | .add _ _ e => e < startIndex xs
  | .compromise .. => False
  | _ => True

theorem start_mem {z : Query U} (mem : z ∈ startLog a xs) : entries a xs z := by
  simp only [startLog,waveLog,pivotLog,List.mem_append] at mem
  rcases mem with (introductory | (ask | relay)) | (last | deliver)
  · have ok := invite_only introductory
    cases z <;> first | exact ok | contradiction
  · obtain ⟨⟨u,e⟩,hit,got⟩ := List.mem_flatMap.mp ask
    simp only [Growing.receipt,List.mem_cons,List.not_mem_nil,or_false] at got
    rcases got with rfl|rfl
    · exact Or.inl hit
    exact ⟨Or.inl hit,rfl⟩
  · obtain ⟨_,_,send⟩ := List.mem_flatMap.mp relay
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp send
    trivial
  · simp only [Growing.receipt,List.mem_cons,List.not_mem_nil,or_false] at last
    rcases last with rfl|rfl
    · exact Or.inr ⟨rfl,rfl⟩
    exact ⟨Or.inr ⟨rfl,rfl⟩,rfl⟩
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp deliver
  trivial

theorem Source.received (s : Source a xs x i) :
    Query.update x i ∈ startLog a xs ∧ Query.challenge x (ctr a xs x) i ∈ startLog a xs := by
  have left {z : Query U} (hit : z ∈ Growing.receipt x (ctr a xs x) i) : z ∈ startLog a xs := by
    rcases s with guest|⟨rfl,rfl⟩
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨(x,i),guest,hit⟩)))
    exact List.mem_append_right _ (List.mem_append_left _ hit)
  exact ⟨left (by simp [Growing.receipt]),left (by simp [Growing.receipt])⟩

theorem no_leak : Query.compromise x v ∉ startLog a xs := fun mem ↦ start_mem mem

def requests (a : U) (xs : List U) (r : Nat) :=
  start a xs ++ Broadcast.moves r (a :: xs) ++ Broadcast.expose (a :: xs)

def log (a : U) (xs : List U) (r : Nat) (z : Public.Group U P) :=
  startLog a xs ++ Broadcast.moveLog r (lastIndex xs+1) (a :: xs) ++
    Broadcast.exposeLog z (a :: xs)

theorem start_prefix : startLog a xs <+: log a xs r g :=
  ⟨_,(List.append_assoc ..).symm⟩

theorem challenge_count :
    challengeCount (log a xs r g) = xs.length+1 := by
  have noInv : challengeCount (invites a xs) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z mem
    have h := invite_only mem
    cases z <;> first | exact Bool.false_ne_true | contradiction
  have noRelay : challengeCount (Broadcast.relayLog (a :: xs) (ctr a xs)
      (xs.zipIdx (startIndex xs))) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z mem
    obtain ⟨_,_,send⟩ := List.mem_flatMap.mp mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp send
    exact Bool.false_ne_true
  have noMore : challengeCount (deliveries a (ctr a xs a) xs) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact Bool.false_ne_true
  have noMoves : challengeCount (Broadcast.moveLog r (lastIndex xs+1) (a :: xs)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z mem
    obtain ⟨_,_,_,rfl⟩ := Broadcast.moves_only mem
    exact Bool.false_ne_true
  have noLeaks : challengeCount (Broadcast.exposeLog g (a :: xs)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro z mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
    exact Bool.false_ne_true
  have append (ls rs : List (Query U)) :
      challengeCount (ls ++ rs) = challengeCount ls + challengeCount rs := List.countP_append
  simp only [log,startLog,waveLog,pivotLog,append,Broadcast.challenge_count,noInv,noRelay,
    noMore,noMoves,noLeaks,Nat.add_zero,Nat.zero_add]
  rfl

def completed (a : U) (xs : List U) (g : Public.Group U P) : Query U → Prop
  | .update u e => Source a xs u e ∨ lastIndex xs < e
  | .challenge u c e => Source a xs u e ∧ c = ctr a xs u
  | .add _ _ e => e < startIndex xs
  | .compromise u s => u ∈ a :: xs ∧ s = g.inbox u
  | _ => True

theorem entry_mem {z : Query U} (mem : z ∈ log a xs r g) : completed a xs g z := by
  rcases List.mem_append.mp mem with before|leak
  · rcases List.mem_append.mp before with early|late
    · have ok := start_mem early
      cases z <;> first | exact ok | exact Or.inl ok | contradiction
    obtain ⟨u,e,gt,rfl⟩ := Broadcast.moves_only late
    exact Or.inr gt
  obtain ⟨u,inside,rfl⟩ := List.mem_map.mp leak
  exact ⟨inside,rfl⟩

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
