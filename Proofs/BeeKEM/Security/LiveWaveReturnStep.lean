module

public import Proofs.BeeKEM.Security.LiveWaveReturn

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave.Return

variable {U : Type} {P : Suite} [DecidableEq U]
    (I : Public.Inputs U P) (k : Nat) {a x : U} {xs : List U} {g : Public.Group U P}
    (joined : Joined a xs g) (mem : x ∈ xs) (ne : x ≠ a)

include joined mem ne

theorem remove_step :
    I.plain k (some g, ∅) (.remove a x) =
      ⟨(some (removed a x g), ∅),
        .inl (.published (g.count a + 1) ((removed a x g).entry g.rank)),
        g.rank, (removed a x g).seen, false⟩ := by
  have own : ((g.tree a).key a).isSome = true := by
    rw [joined.current]
    exact Option.isSome_iff_exists.mpr ((joined.members a).mpr List.mem_cons_self)
  have peer : ((g.tree a).key x).isSome = true := by
    rw [joined.current]
    exact Option.isSome_iff_exists.mpr ((joined.members x).mpr (List.mem_cons_of_mem _ mem))
  simp only [Public.Inputs.plain, Public.Inputs.process, own, peer,
    decide_eq_true ne.symm, Bool.and_self, ↓reduceIte]
  rfl

omit mem in
theorem add_step :
    let d := removed a x g
    let b := restored I a x g
    I.plain k (some d, ∅) (.add a x) =
      ⟨(some b, ∅), .inl (.published (d.count a + 1) (b.entry d.rank)),
        d.rank, b.seen, false⟩ := by
  have own : ((g.tree a).key a).isSome = true := by
    rw [joined.current]
    exact Option.isSome_iff_exists.mpr ((joined.members a).mpr List.mem_cons_self)
  simp only [Public.Inputs.plain, Public.Inputs.process, removed_key, ite_eq_right ne.symm,
    own, Option.isNone_none, Bool.and_self, ↓reduceIte]
  rfl

theorem receive_step :
    let b := restored I a x g
    let d := back I a x g
    I.plain k (some b, ∅) (.deliver a (xs.length + 3) x) =
      ⟨(some d, ∅), .inl (.delivered (removed a x g).rank),
        (removed a x g).rank, d.inbox x, false⟩ := by
  have count : (removed a x g).count a + 1 = xs.length + 3 := by
    rw [removed, Public.Group.count_new, joined.count]
  have hit : (restored I a x g).index a (xs.length + 3) = some (removed a x g).rank := by
    rw [← count]
    exact (removed a x g).index_new a _
  simp only [Public.Inputs.plain, Public.Inputs.process, Public.Group.deliver, hit,
    dite_eq_left (present I a x g), ite_eq_left (ready I joined mem ne)]
  rfl

omit mem ne in
theorem waiting :
    let b := back I a x g
    Round.Waiting (b.inbox x) (b.tree x) b ∅ [x] := by
  refine ⟨by simp, ?_, ?_, ?_, fun _ _ _ ↦ Finset.notMem_empty _⟩
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    rfl
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    rfl
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨I.initial y, back_key I joined⟩

end Proofs.BeeKEM.Security.Live.Wave.Return
