module

public import Proofs.BeeKEM.PPT.Frontier.LayerService
public import Proofs.BeeKEM.PPT.Frontier.LayerPatchLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers

open Cslib Turing.MultiTapeTM
open Live Live.Wide TreeStack Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels.Meter (input)
open MessageSize

variable {P : Nat → Suite} {M Q h : Nat}

theorem projected_short (W : Wire P) (z : Nat) (R : Levels.Profile M Q) (hh : 0 < h)
    (s : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (x : Draw (P z) M Q h) (l : Fin h)
    (ps : List (P z).PK) (v : Version (P z)) (N : Nat) (cap : (versionCode W z v).length ≤ N)
    (extra : ∀ i, (W.ct z (Levels.localBox T x s l i)).length ≤ N)
    (len : ps.length ≤ Q+2) (short : ∀ p ∈ ps, (W.pk z p).length ≤ N) :
    (W.pk z (Levels.project R hh s T x l ps v).pk).length ≤ N ∧
      (versionCode W z (Levels.project R hh s T x l ps v)).length ≤ versionBudget Q N := by
  rw [versionCode, size_pair, size_pair] at cap
  have pk : (W.pk z v.pk).length ≤ N := by omega
  have focus : (W.pk z v.focus).length ≤ N := by omega
  refine ⟨pk, pairBudget_le pk (pairBudget_le focus (listBudget_le ?_ ?_))⟩
  · rw [List.length_map]
    exact (List.length_filterMap_le _ ps).trans len
  intro w hw
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
  obtain ⟨p, mem, hit⟩ := List.mem_filterMap.mp hb
  simp only [Levels.projectBox] at hit
  split at hit
  · cases hit
    exact pairBudget_le (short p mem) (extra _)
  obtain ⟨stored, read, rfl⟩ := Option.map_eq_some_iff.mp hit
  have code := entry (List.mem_map_of_mem (f := fun b ↦ pair (W.pk z b.1) (W.ct z b.2))
    (List.mem_of_getElem? read))
  rw [size_pair] at code
  exact pairBudget_le (short p mem) (show (W.ct z stored.2).length ≤ N by omega)

theorem packet_layer_short (W : Wire P) (z : Nat) (R : Levels.Profile M Q) (hh : 0 < h)
    (x : Draw (P z) M Q h) (C : Wide.Meter.Cache (P z) M Q h)
    (N : Nat) (cap : (cacheCode W z C).length ≤ N)
    (extra : ∀ j l i, (W.ct z (Levels.localBox C.book x j l i)).length ≤ N)
    (g : Public.Group (User M) (P z)) (u : User M) (lt : g.rank < Q+2)
    (initial : (W.pk z g.net.initial).length ≤ N)
    (msgs : ∀ i ∈ g.seen, MsgKeys (fun p ↦ (W.pk z p).length ≤ N) (g.net.msg i))
    (s : Wide.Slot Q) (v : Version (P z))
    (mem : v ∈ (Levels.packet R hh C.book x s (C.rows s) u (g.tree u)).layers) :
    (W.pk z v.pk).length ≤ N ∧ (versionCode W z v).length ≤ versionBudget Q N := by
  rw [Levels.packet, List.mem_reverse] at mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact projected_short W z R hh s C.book x i _ _ N (row_short W z C N cap s i) (extra s i)
    (Wide.Meter.targets_length (Wide.Meter.fits (room g lt) u) C.book s u i)
    (target_short W z C N cap g u initial msgs s i)

theorem update_bounded (W : Wire P) (z : Nat) (R : Levels.Profile M Q) (fill : (P z).SK)
    (bk : Select.Book (P z)) (x : Draw (P z) M Q h) (C : Wide.Meter.Cache (P z) M Q h)
    (hh : 0 < h) (N : Nat) (cap : (cacheCode W z C).length ≤ N)
    (extra : ∀ j l i, (W.ct z (Levels.localBox C.book x j l i)).length ≤ N)
    (g : Public.Group (User M) (P z)) (u : User M) (lt : g.rank < Q+2)
    (initial : (W.pk z g.net.initial).length ≤ N)
    (msgs : ∀ i ∈ g.seen, MsgKeys (fun p ↦ (W.pk z p).length ≤ N) (g.net.msg i)) :
    let a := Message.update u ((input R fill bk x C hh).patch u g.rank (g.tree u))
      ((g.tree u).direct u)
    MsgKeys (fun p ↦ (W.pk z p).length ≤ N) a ∧
      (msgCode W z a).length ≤ messageBudget M Q h N := by
  let s := Repeated.slot Q g.rank
  let d := Plain.width Q h g.rank (g.tree u).depth
  let path := (input R fill bk x C hh).patch u g.rank (g.tree u)
  let packet := Levels.packet R hh C.book x s (C.rows s) u (g.tree u)
  have personal : (W.pk z path.personal).length ≤ N :=
    book_short W z C N cap (Wide.focus s ⟨0,hh⟩)
  have layers (v : Version (P z)) (mem : v ∈ path.layers) :
      (W.pk z v.pk).length ≤ N ∧ (versionCode W z v).length ≤ versionBudget Q N := by
    change v ∈ (packet.layers.reverse.take d).reverse at mem
    rw [List.mem_reverse] at mem
    exact packet_layer_short W z R hh x C N cap extra g u lt initial msgs s v
      (List.mem_reverse.mp (List.mem_of_mem_take mem))
  have plen : path.layers.length ≤ h := by
    change (packet.layers.reverse.take d).reverse.length ≤ h
    simp [packet, Levels.packet]
  have patch : (patchCode W z path).length ≤ patchBudget Q h N := by
    refine pairBudget_le personal (listBudget_le ?_ ?_)
    · rwa [List.length_map]
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact (layers v hv).2
  exact ⟨⟨personal, fun v hv ↦ (layers v hv).1⟩,
    pairBudget_le (size_unary 2).le (pairBudget_le (user_short u)
      (pairBudget_le patch (old_short W z Q N g u u lt.le initial msgs)))⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Layers
