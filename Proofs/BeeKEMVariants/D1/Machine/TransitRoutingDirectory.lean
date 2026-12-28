module

public import Proofs.BeeKEMVariants.D1.Transport.NameStable
public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingPool

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {n : ℕ} {f : Meta.Frame (Fin (m z+1))}

def slots : ℕ → Word → List Word
  | 0,_ => []
  | n+1,c => left (left (right (left c))) :: slots n (right c)

theorem slots_step (cmd : tr.cmd i = .inr req) :
    slots (i.val+1) (history S W true tr (i.val+1)) =
      frame tr i :: slots i.val (history S W true tr i.val) := by
  rw [update_cell cmd S W,slots]
  simp only [cell,left_pair,right_pair]
  rfl

def directory (anchor : Fin (M+1)) (n : ℕ) (cache : Word) :=
  (slots n cache).filterMap (Meta.checked anchor)

theorem available (le : n ≤ q z+1)
    (prior : ∀ i : Fin (q z+1), i.val < n → ∃ req, tr.cmd i = .inr req) :
    f ∈ directory tr.anchor n (history S W true tr n) ↔ released tr n f := by
  unfold directory released
  induction n with
  | zero => simp [slots]
  | succ n ih =>
    let i : Fin (q z+1) := ⟨n,le⟩
    obtain ⟨req,cmd⟩ := prior i (Nat.lt_succ_self _)
    have old := ih (Nat.le_of_succ_le le) (fun j lt ↦ prior j (by omega))
    have eq := slots_step (i:=i) (S:=S) (W:=W) (tr:=tr) cmd
    simp only [i] at eq
    rw [eq,List.mem_filterMap]
    rw [List.mem_filterMap] at old
    constructor
    · rintro ⟨s,mem,hit⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact ⟨i,Nat.lt_succ_self _,⟨req,cmd⟩,hit⟩
      obtain ⟨j,lt,h⟩ := old.mp ⟨s,rest,hit⟩
      exact ⟨j,Nat.lt_succ_of_lt lt,h⟩
    · rintro ⟨j,lt,called,hit⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h | h
      · obtain ⟨s,mem,eq⟩ := old.mpr ⟨j,h,called,hit⟩
        exact ⟨s,List.mem_cons_of_mem _ mem,eq⟩
      have same : j = i := Fin.ext h
      subst j
      exact ⟨_,List.mem_cons_self ..,hit⟩

open Head.LocalName (Ptr)

def fetch (anchor : Fin (M+1)) (n : ℕ) (cache : Word) (id : Ptr (Fin (M+1))) :=
  (directory anchor n cache).find? fun f ↦ decide ((Meta.cachePacket f).id = id)

theorem Aligned.fetch_one (h : Aligned I g a x y v X tr p)
    (le : n ≤ q z+1)
    (prior : ∀ i : Fin (q z+1), i.val < n → ∃ req, tr.cmd i = .inr req)
    {packet : Meta.Item (m z+1)} (mem : Meta.pool tr n packet) :
    ∃ f, fetch tr.anchor n (history S W true tr n) packet.id = some f ∧
      Meta.cachePacket f = packet ∧ Meta.encode tr.anchor f ∈ slots n (history S W true tr n) ∧
      f.fits ∧ f.group = g.group z := by
  unfold fetch
  cases eq : (directory tr.anchor n (history S W true tr n)).find? (fun f ↦
      decide ((Meta.cachePacket f).id = packet.id)) with
  | none =>
    obtain ⟨f,src,id⟩ := (h.pool le packet).mp mem
    have no := List.find?_eq_none.mp eq f ((available le prior).mpr src)
    exact (no (decide_eq_true (congrArg Head.LocalName.Packet.id id))).elim
  | some f =>
    have inDir := List.mem_of_find?_eq_some eq
    obtain ⟨ok,group,same⟩ := h.extract le ((available le prior).mp inDir)
    rw [←Meta.local_pool tr le] at mem same
    obtain ⟨b,hb,hf⟩ := List.mem_filterMap.mp inDir
    rw [←((Meta.checked_iff ..).mp hf).2] at hb
    have id := List.find?_some eq
    exact ⟨f,rfl,same.unique mem (of_decide_eq_true id),hb,ok,group⟩

end Routing
end BeeKEMVariants.Dynamic.D1Transit
