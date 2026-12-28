module

public import Proofs.BeeKEM.Security.GeneralWalletSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k r c o : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View} {M : Mask m q} {i : Slot q}

namespace Timing

theorem SplitPair.chain (pair : SplitPair g qs c x s o) (log : EntryLog g qs)
    (enough : r ≤ (splitRows g qs c x o).card) :
    ∃ f : Fin r → Nat, UpdateChain g qs x f ∧ ∀ z, f z ∈ splitRows g qs c x o := by
  let pool := splitRows g qs c x o
  let order := pool.orderEmbOfCardLe enough
  have valid (z : Fin r) : order z ∈ pool := pool.orderEmbOfCardLe_mem enough z
  have up (z : Fin r) := (mem_splitRows.mp (valid z)).2.1
  have domain := g.event_subset (log.closed x s pair.leaked) (ctou_seen pair.frontier).1
  have pos (z : Fin r) : 0 < order z :=
    log.positive x s pair.leaked _ (domain (mem_splitRows.mp (valid z)).1)
  refine ⟨order, ⟨up, ?_⟩, valid⟩
  intro a b lt
  have sep := order.strictMono lt
  rcases log.ordered x _ _ (pos a) (pos b) (up a) (up b) with ab | ba
  · exact (Finset.mem_insert.mp ab).resolve_left sep.ne
  · exact (sep.not_ge ((Finset.mem_insert.mp ba).elim Eq.le (fun h ↦ (g.ranked h).le))).elim

theorem SplitPair.fit (pair : SplitPair g qs c x s o) (log : EntryLog g qs)
    (ne : c ≠ o) (pos : 0 < r) (enough : r ≤ (splitRows g qs c x o).card) :
    FSU g r qs c x o ∨ CFS g r qs c x o := by
  obtain ⟨f, steps, valid⟩ := pair.chain log enough
  obtain ⟨member, _, first⟩ := mem_splitRows.mp (valid ⟨0,pos⟩)
  have last := (mem_splitRows.mp (valid ⟨r-1, by omega⟩)).1
  by_cases before : c ∈ g.past o
  · rw [ite_eq_left before] at first
    exact .inl ⟨pos, f, steps, first, last⟩
  · rw [ite_eq_right before] at first
    refine .inr ⟨pos, f, steps, last, ?_, ne, before, pair.separate⟩
    exact ⟨fun eq ↦ first (Finset.mem_insert.mpr (.inl eq.symm)),
      fun prior ↦ before (before_of_before_at prior member),
      fun prior ↦ first (Finset.mem_insert_of_mem prior)⟩

theorem EntryLog.resize (log : EntryLog g qs) (safe : BeePred g k qs)
    (pos : 0 < r) (room : ∀ c x s o, SplitPair g qs c x s o → r ≤ (splitRows g qs c x o).card) :
    BeePred g r qs := by
  intro a n d challenge b v leak u frontier
  have classified := safe.classify challenge leak frontier
  by_cases early : u ∈ g.past d
  · exact .inr (.inl (classified.2.1.mp early))
  · have pair : SplitPair g qs d b v u := ⟨⟨a, n, challenge⟩, leak, frontier, early⟩
    exact (pair.fit log classified.2.2.2 pos (room _ _ _ _ pair)).imp_right Or.inr

theorem EntryLog.window_iff (log : EntryLog g qs) (safe : BeePred g k qs) (pos : 0 < r) :
    BeePred g r qs ↔ ∀ c x s o, SplitPair g qs c x s o → r ≤ (splitRows g qs c x o).card :=
  ⟨fun ok _ _ _ _ pair ↦ pair.bound ok, log.resize safe pos⟩

theorem EntryLog.forced_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    Forced g qs r ↔ ∀ n, BeePred g n qs → n ≤ r := by
  constructor
  · exact fun force _ ok ↦ force.bound ok
  · intro bound
    by_contra absent
    have extend : BeePred g (r+1) qs := by
      apply log.resize safe (Nat.succ_pos _)
      intro d b v u pair
      exact lt_of_not_ge fun le ↦ absent ⟨d, b, v, u, pair, le⟩
    exact (Nat.lt_succ_self r).not_ge (bound _ extend)

theorem EntryLog.next_iff (log : EntryLog g qs) (safe : BeePred g k qs) :
    ¬ BeePred g (r+1) qs ↔ Forced g qs r := by
  rw [log.forced_iff safe]
  exact ⟨fun h _ ok ↦ le_of_not_gt fun lt ↦ h (ok.shorten (Nat.succ_pos _) lt),
    fun bound ok ↦ (Nat.lt_succ_self _).not_ge (bound _ ok)⟩

end Timing

open Timing

theorem Mask.uniform_iff_forced (log : EntryLog g qs) (safe : BeePred g k qs) :
    M.UniformWallet g qs ↔ ∀ r ∈ Scan.walletLimits M qs, Forced g qs r := by
  constructor
  · intro uniform b used
    exact (log.forced_iff safe).mpr fun n ok ↦ Scan.limits_iff.mp (uniform n ok) b used
  · intro all n ok
    exact Scan.limits_iff.mpr fun b used ↦ (all b used).bound ok

theorem Mask.uniform_iff_pair (log : EntryLog g qs) (safe : BeePred g k qs) :
    M.UniformWallet g qs ↔ ((Scan.walletLimits M qs).Nonempty →
      ∃ c x s o, SplitPair g qs c x s o ∧ M.OutsideWallet qs (splitRows g qs c x o).card) := by
  constructor
  · intro uniform used
    have force := (Mask.uniform_iff_forced log safe).mp uniform _ (Finset.min'_mem _ used)
    obtain ⟨d, b, v, u, pair, le⟩ := force
    exact ⟨d, b, v, u, pair, (Scan.limits_min used).mpr le⟩
  · intro found n ok
    apply Scan.limits_iff.mpr
    intro b mem
    obtain ⟨_, _, _, _, pair, room⟩ := found ⟨b, mem⟩
    exact (pair.bound ok).trans (Scan.limits_iff.mp room _ mem)

theorem Scan.uniformClear_iff_pair (log : EntryLog g qs) (safe : BeePred g k qs) :
    Scan.uniformClear g qs i = true ↔
      ((Scan.walletLimits (rosterLeast g qs i) qs).Nonempty →
        ∃ c x s o, SplitPair g qs c x s o ∧
          Scan.walletClear g qs (splitRows g qs c x o).card i = true) := by
  simp only [Scan.uniformClear, Scan.uniformWallet_iff, Mask.uniform_iff_pair log safe,
    Scan.walletClear, Scan.outsideWallet_iff]

end Proofs.BeeKEM.Security.Live.Wide.Select
