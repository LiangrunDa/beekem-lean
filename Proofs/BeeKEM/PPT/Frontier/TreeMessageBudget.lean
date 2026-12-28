module

public import Proofs.BeeKEM.PPT.Frontier.TreeMessageCache

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

open Live.Wide.Select
open Select.Meter (input)

namespace MessageSize

def versionBudget (Q N : Nat) :=
  pairBudget N (pairBudget N (listBudget (Q+2) (pairBudget N N)))

def patchBudget (Q h N : Nat) := pairBudget N (listBudget h (versionBudget Q N))

end MessageSize

open MessageSize

def messageBudget (M Q h N : Nat) :=
  pairBudget 2 (pairBudget M (pairBudget (patchBudget Q h N) (listBudget (directBudget Q) N)))

theorem messageBudget_ge (M Q h N : Nat) : N ≤ messageBudget M Q h N := by
  unfold messageBudget patchBudget pairBudget
  omega

theorem messageBudget_mono {M Q h N m q d n : Nat}
    (hm : M ≤ m) (hq : Q ≤ q) (hh : h ≤ d) (hn : N ≤ n) :
    messageBudget M Q h N ≤ messageBudget m q d n := by
  unfold messageBudget patchBudget versionBudget pairBudget listBudget directBudget
  gcongr

@[fun_prop] theorem messageBudget_time {m q h n : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a ↦ messageBudget (m a) (q a) (h a) (n a)) enc encUnary := by
  unfold messageBudget patchBudget versionBudget pairBudget listBudget
  fun_prop

namespace MessageSize

variable {Q h : Nat}

theorem project_short (W : Wire P) (z : Nat) (R : Mask M Q) (hh : 0 < h)
    (s : Wide.Slot Q) (T : Wide.Table (P z) M Q h) (ps : List (P z).PK)
    (v : Version (P z)) (N : Nat) (cap : (versionCode W z v).length ≤ N)
    (len : ps.length ≤ Q+2) (short : ∀ p ∈ ps, (W.pk z p).length ≤ N) :
    (W.pk z (Select.project R hh s T ps v).pk).length ≤ N ∧
      (versionCode W z (Select.project R hh s T ps v)).length ≤ versionBudget Q N := by
  rw [versionCode, size_pair, size_pair] at cap
  have pk : (W.pk z v.pk).length ≤ N := by omega
  have focus : (W.pk z v.focus).length ≤ N := by omega
  refine ⟨pk, pairBudget_le pk (pairBudget_le focus (listBudget_le ?_ ?_))⟩
  · rw [List.length_map]
    simp only [Select.project, Select.label, List.length_zip]
    exact (min_le_left _ _).trans len
  intro w hw
  obtain ⟨⟨p,c⟩, hp, rfl⟩ := List.mem_map.mp hw
  obtain ⟨mem, ct⟩ := List.of_mem_zip hp
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ct
  obtain ⟨j, _, hit⟩ := List.mem_filterMap.mp hb
  have code := entry (List.mem_map_of_mem (f := fun b ↦ pair (W.pk z b.1) (W.ct z b.2))
    (List.mem_of_getElem? hit))
  rw [size_pair] at code
  exact pairBudget_le (short p mem) (show (W.ct z b.2).length ≤ N by omega)

theorem room {D : Suite} (g : Public.Group (User M) D) (lt : g.rank < Q+2) :
    g.seen.card ≤ Q+1 := by
  have sub : g.seen ⊆ Finset.range g.rank := fun _ hi ↦ Finset.mem_range.mpr (lt_nextId hi)
  have le := Finset.card_le_card sub
  rw [Finset.card_range] at le
  exact le.trans (Nat.le_of_lt_succ lt)

theorem layer_short (W : Wire P) (z : Nat) (R : Mask M Q) (hh : 0 < h)
    (C : Wide.Meter.Cache (P z) M Q h) (N : Nat) (cap : (cacheCode W z C).length ≤ N)
    (g : Public.Group (User M) (P z)) (u : User M) (lt : g.rank < Q+2)
    (initial : (W.pk z g.net.initial).length ≤ N)
    (msgs : ∀ i ∈ g.seen, MsgKeys (fun p ↦ (W.pk z p).length ≤ N) (g.net.msg i))
    (s : Wide.Slot Q) (d : Nat) (v : Version (P z))
    (mem : v ∈ ((Select.packet R hh C.book s (C.rows s) u (g.tree u)).layers.reverse.take d).reverse) :
    (W.pk z v.pk).length ≤ N ∧ (versionCode W z v).length ≤ versionBudget Q N := by
  rw [Select.packet, List.mem_reverse, List.reverse_reverse] at mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take mem)
  exact project_short W z R hh s C.book _ _ N (row_short W z C N cap s i)
    (Wide.Meter.targets_length (Wide.Meter.fits (room g lt) u) C.book s u i)
    (target_short W z C N cap g u initial msgs s i)

theorem old_short (W : Wire P) (z Q N : Nat)
    (g : Public.Group (User M) (P z)) (u x : User M) (le : g.rank ≤ Q+2)
    (initial : (W.pk z g.net.initial).length ≤ N)
    (msgs : ∀ i ∈ g.seen, MsgKeys (fun p ↦ (W.pk z p).length ≤ N) (g.net.msg i)) :
    (keys W z ((g.tree u).direct x)).length ≤ listBudget (directBudget Q) N := by
  apply listBudget_le
  · rw [List.length_map]
    exact directBudget_le Q g u x le
  intro w hw
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
  exact direct_keys g u x _ initial msgs p hp

theorem user_short (x : User M) : (encUnary x.val).length ≤ M := by
  rw [size_unary]
  exact Nat.le_of_lt_succ x.isLt

end MessageSize

variable {Q h : Nat}

theorem add_good (W : Wire P) (z : Nat) (R : Mask M Q) (fill : (P z).SK)
    (bk : Select.Book (P z)) (C : Wide.Meter.Cache (P z) M Q h) (hh : 0 < h)
    (N : Nat) (cap : (cacheCode W z C).length ≤ N) (x : User M) :
    let a := Message.add x ((input R fill bk C hh).initial x)
    MsgKeys (fun p ↦ (W.pk z p).length ≤ N) a ∧
      (msgCode W z a).length ≤ messageBudget M Q h N := by
  have pk := initial_short W z R fill bk C hh N cap x
  refine ⟨pk, pairBudget_le ?_ (pairBudget_le (user_short x) (pk.trans ?_))⟩
  · rw [size_unary]
    decide
  unfold patchBudget pairBudget
  omega

theorem remove_good (W : Wire P) (z Q h N : Nat) (g : Public.Group (User M) (P z))
    (u x : User M) (le : g.rank ≤ Q+2) (initial : (W.pk z g.net.initial).length ≤ N)
    (msgs : ∀ i ∈ g.seen, MsgKeys (fun p ↦ (W.pk z p).length ≤ N) (g.net.msg i)) :
    let a := Message.remove (P := P z) x ((g.tree u).direct x)
    MsgKeys (fun p ↦ (W.pk z p).length ≤ N) a ∧
      (msgCode W z a).length ≤ messageBudget M Q h N := by
  have old := old_short W z Q N g u x le initial msgs
  refine ⟨trivial, pairBudget_le ?_ (pairBudget_le (user_short x) (old.trans ?_))⟩
  · rw [size_unary]
    decide
  exact Nat.le_add_left _ _

theorem update_good (W : Wire P) (z : Nat) (R : Mask M Q) (fill : (P z).SK)
    (bk : Select.Book (P z)) (C : Wide.Meter.Cache (P z) M Q h) (hh : 0 < h)
    (N : Nat) (cap : (cacheCode W z C).length ≤ N)
    (g : Public.Group (User M) (P z)) (u : User M) (lt : g.rank < Q+2)
    (initial : (W.pk z g.net.initial).length ≤ N)
    (msgs : ∀ i ∈ g.seen, MsgKeys (fun p ↦ (W.pk z p).length ≤ N) (g.net.msg i)) :
    let a := Message.update u ((input R fill bk C hh).patch u g.rank (g.tree u))
      ((g.tree u).direct u)
    MsgKeys (fun p ↦ (W.pk z p).length ≤ N) a ∧
      (msgCode W z a).length ≤ messageBudget M Q h N := by
  let s := Repeated.slot Q g.rank
  let d := Plain.width Q h g.rank (g.tree u).depth
  let path := (input R fill bk C hh).patch u g.rank (g.tree u)
  have personal : (W.pk z path.personal).length ≤ N :=
    book_short W z C N cap (Wide.focus s ⟨0,hh⟩)
  have layers (v : Version (P z)) (mem : v ∈ path.layers) :
      (W.pk z v.pk).length ≤ N ∧ (versionCode W z v).length ≤ versionBudget Q N :=
    layer_short W z R hh C N cap g u lt initial msgs s d v mem
  have plen : path.layers.length ≤ h := by
    change ((List.take d (Select.packet R hh C.book s (C.rows s) u
      (g.tree u)).layers.reverse).reverse).length ≤ h
    simp [Select.packet]
  have patch : (patchCode W z path).length ≤ patchBudget Q h N := by
    refine pairBudget_le personal (listBudget_le ?_ ?_)
    · rwa [List.length_map]
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact (layers v hv).2
  exact ⟨⟨personal, fun v hv ↦ (layers v hv).1⟩,
    pairBudget_le (size_unary 2).le (pairBudget_le (user_short u)
      (pairBudget_le patch (old_short W z Q N g u u lt.le initial msgs)))⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
