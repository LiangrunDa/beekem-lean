module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingLinks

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

open Head.LocalName (Ptr Path Cache)
variable {n : ℕ} {key ref : Ptr (Fin (m z+1))} {f : Meta.Frame (Fin (m z+1))}

theorem Aligned.follow (h : Aligned I g a x y v X tr p) (le : n ≤ q z+1)
    (prior : ∀ i : Fin (q z+1), i.val < n → ∃ req, tr.cmd i = .inr req)
    (found : fetch tr.anchor n (history S W true tr n) key = some f)
    (hit : ref ∈ (Meta.cachePacket f).refs) :
    ∃ t, fetch tr.anchor n (history S W true tr n) ref = some t ∧
      (Meta.cachePacket t).id = ref ∧ Meta.encode tr.anchor t ∈ slots n (history S W true tr n) ∧
      t.fits ∧ t.group = g.group z := by
  unfold fetch at found
  have mem := List.mem_of_find?_eq_some found
  have made := (h.extract le ((available le prior).mp mem)).2.2
  obtain ⟨packet,origin,rfl⟩ := available_ref tr le made hit
  obtain ⟨file,eq,same,seen,valid⟩ := h.fetch_one le prior origin
  exact ⟨file,eq,congrArg Head.LocalName.Packet.id same,seen,valid⟩

def retrieve (anchor : Fin (M+1)) (n : ℕ) (cache : Word) (xs : List (Ptr (Fin (M+1)))) :=
  xs.filterMap (fetch anchor n cache)

theorem Aligned.obtain_list (h : Aligned I g a x y v X tr p) (le : n ≤ q z+1)
    (prior : ∀ i : Fin (q z+1), i.val < n → ∃ req, tr.cmd i = .inr req)
    (xs : List (Meta.Item (m z+1))) (mem : ∀ item ∈ xs, Meta.pool tr n item) :
    let fs := retrieve tr.anchor n (history S W true tr n) (xs.map (·.id))
    fs.map Meta.cachePacket = xs ∧
      ∀ t ∈ fs, Meta.encode tr.anchor t ∈ slots n (history S W true tr n) ∧
        t.fits ∧ t.group = g.group z := by
  induction xs with
  | nil => exact ⟨rfl,by simp [retrieve]⟩
  | cons a xs ih =>
    obtain ⟨t,get,same,valid⟩ := h.fetch_one le prior (mem a (List.mem_cons_self ..))
    obtain ⟨eq,all⟩ := ih (fun j hj ↦ mem j (List.mem_cons_of_mem _ hj))
    unfold retrieve at eq all ⊢
    simp only [List.map_cons,List.filterMap_cons,get,same,eq]
    refine ⟨trivial,?_⟩
    intro f inList
    rcases List.mem_cons.mp inList with rfl | ht
    · exact valid
    exact all f ht

theorem Aligned.transfer (h : Aligned I g a x y v X tr p) (le : n ≤ q z+1)
    (prior : ∀ i : Fin (q z+1), i.val < n → ∃ req, tr.cmd i = .inr req)
    {xs : List (Meta.Item (m z+1))} {start stop : Cache (Fin (m z+1))}
    (path : Path (Meta.pool tr n) start xs stop) :
    let old := history S W true tr n
    let fs := retrieve tr.anchor n old (xs.map (·.id))
    fs.length = xs.length ∧ fs.map Meta.cachePacket = xs ∧
      (∀ t ∈ fs, Meta.encode tr.anchor t ∈ slots n old) ∧
      ∀ auth : Meta.Auth (m z+1),
        (∀ t ∈ fs, auth t.info.header.name.1 (Meta.signed tr.anchor t) t.auth = true) →
        Meta.intake tr.anchor auth (g.group z) (fs.map (Meta.encode tr.anchor)) = some xs := by
  obtain ⟨eq,valid⟩ := h.obtain_list le prior xs (Meta.in_pool tr path)
  refine ⟨?_,eq,fun t ht ↦ (valid t ht).1,?_⟩
  · simpa only [List.length_map] using congrArg List.length eq
  intro auth ok
  rw [Meta.intake_encode _ _ _ _ (fun t ht ↦ (valid t ht).2) ok,eq]

end Routing
end BeeKEMVariants.Dynamic.D1Transit
