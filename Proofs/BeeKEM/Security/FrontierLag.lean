module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierPlayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset Accounting

theorem lag_budget {m q h k : Nat} {p : 0 < h} {i : Slot q} {t : Transcript (User m)}
    {b : User m} {s : View} (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
    (leak : Query.compromise b s ∈ t.log) (lit : Turns.visible t s)
    (lag : Renewal.Lag k i t b s) : 6 + t.log.countP readOnly ≤ q := by
  have target := run.log.toActual.event (Nat.succ_pos _) hit.2.2
  have snap := run.log.toActual.snapshot leak
  obtain ⟨j,hj,rot,out,l,hl,lt,_,add⟩ := (Renewal.missing_pair run target).mp lag.1
  have missed : i.val+1 ∉ s := fun mem ↦ out (t.dag.event_subset snap.closed mem hj)
  obtain ⟨d,hd,up⟩ := lit
  obtain ⟨_,v,log,auth,limit⟩ := sample run hit.2.2
  have pos := target.pos j hj
  obtain ⟨seen,τ,sent⟩ := update_of_log log pos rot
  have invited := ((log.records _ (pos.trans lt) _).mp (Roster.add_log.mpr add)).1
  have edits := return_cost (Subset.refl _) v.closed auth seen invited lt sent
    ((log.add_iff invited).mp ⟨_,add⟩)
  have fresh {r : Nat} (hr : 0 < r) (msg : IsUpdate t.log r) :
      r ∈ v.seen \ changes v v.seen := by
    obtain ⟨_,msg⟩ := msg
    obtain ⟨mem,_,sent⟩ := update_of_log log hr msg
    refine mem_sdiff.mpr ⟨mem,fun on ↦ ?_⟩
    have bad : v.net.isUpdate r = false := (mem_filter.mp on).2
    simp [Network.isUpdate,(v.honest r mem).2,sent,Action.send] at bad
  have updates := three (fresh pos ⟨b,rot⟩) (fresh (Nat.succ_pos _) hit.2.2)
    (fresh (snap.pos d hd) up) (lt.trans_le (Cone.le_event hl)).ne
    (fun eq ↦ out (eq.symm ▸ hd)) (fun eq ↦ missed (Eq.mp (congrArg (· ∈ s) eq.symm) hd))
  have total := card_sdiff_add_card_eq_card
    (show changes v v.seen ⊆ v.seen from filter_subset _ _)
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
