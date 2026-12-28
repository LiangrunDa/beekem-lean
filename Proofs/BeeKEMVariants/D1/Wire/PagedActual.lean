module

public import Proofs.BeeKEMVariants.D1.Wire.PagedPage

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {α β γ A : Type} {M Q i : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {xs : List (ℕ × α)}

structure Page (α : Type) where
  count : ℕ
  rows : Bins α

def make (M : ℕ) (xs : List (ℕ × α)) : Codec.Meter (Page α) :=
  let n := Codec.size xs
  let b := scan M n.val xs
  ⟨⟨n.val,b.val⟩,n.ticks+b.ticks+8⟩

def Page.read (M : ℕ) (p : Page α) (o : ℕ) : Option α :=
  Bin.read o (cell p.rows (slot M p.count o))

def Supported (M : ℕ) (xs : List (ℕ × α)) :=
  ∃ d, Shape d ∧ d.card ≤ xs.length ∧ ∀ x ∈ xs, Key M d x.1

theorem make_cost (M : ℕ) (xs : List (ℕ × α)) :
    let v := make M xs
    v.val.count = xs.length ∧ v.val.rows.size = 2*xs.length+3 ∧ v.ticks = 60*xs.length+37 := by
  simp only [make,Codec.size_val,Codec.size_cost,(scan_size ..).1,(scan_size ..).2,width,true_and]
  omega

theorem make_read (ok : Supported M xs) (o : ℕ) :
    (make M xs).val.read M o = xs.lookup o := by
  obtain ⟨_,shape,count,valid⟩ := ok
  simp only [make,Codec.size_val,Page.read]
  exact (scan_spec shape count valid).2 o

variable (f : α → Word) (g : γ → Word) (tr : Trace Q M α β γ A)

theorem frame_key (pub : tr.Posted q a) (x : ℕ × Packet α γ) (hx : x ∈ tr.patch q) :
    Key M (tr.frame q).dirty x.1 := by
  rw [patch_eq tr pub,Content.patch] at hx
  rcases List.mem_append.mp hx with mem|mem
  · rcases List.mem_append.mp mem with r|r
    · split at r
      · simp only [List.mem_singleton] at r
        exact r ▸ .inr (.inl rfl)
      contradiction
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp r
    have hit := (Finset.mem_sort _).mp hi
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp ((frame_cost tr pub).1 hit)
    have le := tr.room pub
    change Key M _ (M-i)
    refine .inr (.inr ⟨by omega,?_⟩)
    rwa [show M-(M-i) = i by omega]
  split at mem
  · simp only [List.mem_singleton] at mem
    exact mem ▸ .inl rfl
  contradiction

theorem actual (pub : tr.Posted q a) : Supported M (represent f g (tr.patch q)) := by
  refine ⟨(tr.frame q).dirty,shape_pub tr pub,?_,?_⟩
  · rw [represent,List.length_map,patch_length tr pub]
    omega
  intro x hx
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp hx
  exact frame_key tr pub v mem

theorem prior (mem : i ∈ inbox tr q a) : Supported M (oldPackets f g tr q a.author i) := by
  rw [oldPackets_eq f g tr mem]
  have seen := (tr.idx q).state.hist.sub a.author mem
  rw [tr.old] at seen
  obtain ⟨b,_,posted,_,_,raw,_⟩ := Recover.from_history tr q q.val q.isLt.le i seen
  rw [raw]
  exact actual f g tr posted

end BeeKEMVariants.Dynamic.D1Wire.Paged
