module

public import Proofs.BeeKEM.Security.CommonPackFeatureBank

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery

open Phase

variable {m q d : Nat} {x : User m} {xs : List (Query (User m))}

theorem serial_bound {r : Query (User m)} (hist : Serial d xs) (mem : r ∈ xs) :
    issued r < d + xs.length := by
  induction xs generalizing d with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.length_cons]
    rcases List.mem_cons.mp mem with rfl | later
    · rcases hist with ⟨off,_⟩ | ⟨on,_⟩ <;> omega
    rcases hist with ⟨_,tail⟩ | ⟨_,tail⟩ <;> have := ih tail later <;> omega

def clip (q : Nat) (R : Renew.Policy m) : Renew.Policy m :=
  ⟨min R.cut (q+1),fun u ↦ (R.allowance u).map fun n ↦ min n (q+1)⟩

theorem recent_clip (len : xs.length < q+1) :
    Renew.Recent x (min d (q+1)) xs ↔ Renew.Recent x d xs := by
  refine exists_congr fun pre ↦ exists_congr fun post ↦ exists_congr fun z ↦
    and_congr_right fun eq ↦ ?_
  have lt : post.countP (Renew.turn x) < q+1 := by
    apply lt_of_le_of_lt List.countP_le_length
    rw [eq,List.length_append,List.length_cons] at len
    omega
  rw [lt_min_iff,and_iff_left lt]

theorem eligible_clip {e : Nat} (R : Renew.Policy m) (len : xs.length ≤ q+1)
    (serial : Serial 1 xs) (up : Query.update x e ∈ xs) :
    Renew.Eligible (clip q R) xs x e ↔ Renew.Eligible R xs x e := by
  have size : e ≤ q+1 := by
    have h : e < 1+xs.length := serial_bound serial up
    omega
  unfold Renew.Eligible
  simp only [clip,le_min_iff,and_iff_left size,Option.map_eq_none_iff]
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_,?_⟩)
  · rintro ⟨_,pre,post,quota,eq,near⟩
    obtain ⟨v,allow,rfl⟩ := Option.map_eq_some_iff.mp quota
    rw [eq,List.length_append,List.length_cons] at len
    exact ⟨v,pre,post,allow,eq,(recent_clip (by omega : pre.length < q+1)).mp near⟩
  rintro ⟨v,pre,post,allow,eq,near⟩
  rw [eq,List.length_append,List.length_cons] at len
  exact ⟨min v (q+1),pre,post,by rw [allow]; rfl,eq,
    (recent_clip (by omega : pre.length < q+1)).mpr near⟩

theorem trace_of_agree {R T : Renew.Policy m} {g : DAG}
    (same : ∀ u e, Query.update u e ∈ xs → (Renew.Eligible T xs u e ↔ Renew.Eligible R xs u e))
    (ok : Renew.Trace R g xs) : Renew.Trace T g xs := by
  constructor
  · exact fun e hit u up ↦ (same u e up).mpr (ok.requests e hit u up)
  · intro e pos a up active b ne live j seen old last
    exact (same b j old).mpr (ok.peers e pos a up ((same a e up).mp active) b ne live j seen old last)
  intro u z leak
  obtain ⟨e,hit,seen,joins,rot⟩ := ok.received u z leak
  exact ⟨e,hit,seen,joins,fun j mem up yes ↦ rot j mem up ((same u j up).mp yes)⟩

theorem trace_clip {R : Renew.Policy m} {g : DAG} (len : xs.length ≤ q+1)
    (serial : Serial 1 xs) : Renew.Trace (clip q R) g xs ↔ Renew.Trace R g xs :=
  ⟨trace_of_agree fun _ _ up ↦ (eligible_clip R len serial up).symm,
    trace_of_agree fun _ _ up ↦ eligible_clip R len serial up⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery
