module

public import Proofs.BeeKEM.Security.PhasePassingSyntax

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Passing

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open Wide.Select.Common.Pack (Serial issued)

theorem separate {U : Type} {pre post : List (Query U)} {d : Nat}
    (order : Serial d (pre ++ post)) :
    ∃ c, d ≤ c+1 ∧ (∀ r ∈ pre, issued r ≤ c) ∧ (∀ r ∈ post, 0 < issued r → c < issued r) := by
  induction pre generalizing d with
  | nil =>
    refine ⟨d-1,by omega,by simp,?_⟩
    intro r hr pos
    have le := order.lower hr pos
    omega
  | cons a pre ih =>
    rw [List.cons_append,Serial] at order
    rcases order with ⟨zero,tail⟩ | ⟨yes,tail⟩
    · obtain ⟨c,le,before,after⟩ := ih tail
      exact ⟨c,le,fun r mem ↦ (List.mem_cons.mp mem).elim
        (fun h ↦ by rw [h,zero]; exact Nat.zero_le _) (before r),after⟩
    obtain ⟨c,le,before,after⟩ := ih tail
    exact ⟨c,by omega,fun r mem ↦ (List.mem_cons.mp mem).elim
      (fun h ↦ by rw [h,yes]; omega) (before r),after⟩

theorem Division.staged {pre post : List (Query (User m))}
    (div : Division x (pre.map fromLog) (post.map fromLog))
    (order : Serial 1 (pre ++ post)) (real : Timing.Actual g (pre ++ post)) :
    ∃ c, Staged x c g (pre ++ post) := by
  obtain ⟨only,privateUpdates,lateJoin,created,last⟩ := div
  obtain ⟨c,_,le,gt⟩ := separate order
  rw [← List.map_append] at only
  simp only [← List.map_append] at created
  refine ⟨c,?_,?_,?_⟩
  · intro y s leak
    exact only y (List.mem_map.mpr ⟨_,leak,rfl⟩)
  · intro e pos rot
    rcases List.mem_append.mp rot with early | late
    · exact (privateUpdates (List.mem_map.mpr ⟨_,early,rfl⟩)).elim
    exact gt _ late pos
  intro a e pos rot diff
  have early := (List.mem_append.mp rot).resolve_right fun late ↦
    diff (last a (List.mem_map.mpr ⟨_,late,rfl⟩)).symm
  have cut : e ≤ c := le _ early
  refine ⟨cut,?_⟩
  rintro (creator | ⟨j,old,u,add⟩)
  · exact created a (List.mem_map.mpr ⟨_,early,rfl⟩) (List.mem_map.mpr ⟨_,creator,rfl⟩)
  rcases List.mem_append.mp add with preAdd | postAdd
  · exact lateJoin (List.mem_map.mpr ⟨_,preAdd,rfl⟩)
  have lt := real.past e pos ⟨a,rot⟩ j old
  exact (gt _ postAdd lt).not_ge ((g.ranked old).le.trans cut)

theorem Legal.cover (ok : Legal (t.log.map fromLog)) (order : Serial 1 t.log)
    (real : Timing.Actual t.dag t.log) (k : Nat) (i : Wide.Slot q) :
    (menu m q).CoversRequired k i t := by
  rcases ok with none | ⟨x,pre,post,eq,div⟩
  · exact unrestricted (fun a s leak ↦ none a (List.mem_map.mpr ⟨_,leak,rfl⟩)) k i
  obtain ⟨left,right,split,rfl,rfl⟩ := List.map_eq_append_iff.mp eq
  rw [split] at order real
  obtain ⟨c,ok⟩ := div.staged order real
  rw [← split] at ok
  exact ok.cover k i

end Passing
end Proofs.BeeKEM.Security.Live.Phase
