module

public import Proofs.BeeKEMVariants.D1.Wire.EntropySend

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Entropy

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Heap Birth Stage Roster Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {Q M n b z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A α β γ : Type}

theorem shape_of_catalog {creator : Fin M} {req : Request (Fin M)}
    {h : Variants.C1.History (Fin M)} {db : Book Q M}
    (q : Fin Q) (cat : Catalog h db) (valid : Permit h creator req a)
    (prior : ∀ j ∈ h.seen, Recover.layout h j = Recover.scrub (db j)) :
    ∀ i ∈ dirty h a, 0 < i ∧ i < M := by
  rw [dirty,Recover.layout_publish db q a prior]
  have size : (Stage.publish db q h a).n ≤ M :=
    Version.size (Stage.publish_ok q cat valid)
  intro i hi
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp ((Stage.publish_cost cat valid q).1 hi)
  exact ⟨lo,up.trans_le size⟩

theorem dirty_frame (u : Trace Q M α β γ A) (pub : u.Posted q a) :
    dirty (u.idx q).state.hist a = (u.frame q).dirty := by
  rw [dirty,public_layout u pub]
  rfl

theorem shape (u : Trace Q M α β γ A) (pub : u.Posted q a) :
    ∀ i ∈ dirty (u.idx q).state.hist a, 0 < i ∧ i < M := by
  rw [dirty_frame u pub]
  intro i hi
  obtain ⟨lo,up⟩ := Finset.mem_Ico.mp ((frame_cost u pub).1 hi)
  exact ⟨lo,up.trans_le (Version.size (u.fit pub))⟩

theorem full_own (C : Local) (z : ℕ) (h : Variants.C1.History (Fin M))
    (old : ℕ → Patch Word Word) (a : Variants.C1.Event (Fin M)) (x : Block M n b) :
    (full C z h old a x).value.own =
      if a.row.isSome then some (Open.pair C z (x 0).1) else none := by
  change (if a.row.isSome then some (personal C z (fullCoins x) a.row.isSome).value else none) = _
  by_cases live : a.row.isSome
  · rw [ite_eq_left live,ite_eq_left live,personal,ite_eq_left live]
    rfl
  rw [ite_eq_right live,ite_eq_right live]

theorem full_word (C : Local) (z : ℕ) (h : Variants.C1.History (Fin M))
    (old : ℕ → Patch Word Word) (a : Variants.C1.Event (Fin M)) (x : Block M n b) :
    (full C z h old a x).value.word =
      if a.row.isSome then some (x (Fin.last M)).2.1 else none := rfl

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

theorem block_coins (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) :
    fullCoins (block (M := M) X q) = coins X q := rfl

theorem wire_full (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q)
    (a : Variants.C1.Event (Fin M)) :
    wire (full p.program z (tr.idx q).state.hist
      (oldPackets (W.pk z) List.ofFn tr q a.author) a (block X q)) = transmit p tr X q a := rfl

def actual (S : Setup P bits) (W : Wire P) (q : Fin Q) (a : Variants.C1.Event (Fin M)) :
    Work (Result (bits z)) :=
  let pair := (tr.lane (member M q)).1.pair
  let sessionWord := (tr.lane (session M q)).1.word
  let own := if a.row.isSome then some (W.pk z pair.1,PPT.message S z pair.2) else none
  let out := if a.row.isSome then some sessionWord else none
  ⟨⟨represent (W.pk z) List.ofFn (tr.patch q),own,out⟩,calls (tr.frame q).dirty.card a.row.isSome⟩

theorem real_full (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a) :
    full p.program z (tr.idx q).state.hist
      (oldPackets (W.pk z) List.ofFn tr q a.author) a (block X q) = actual tr S W q a := by
  let h := (tr.idx q).state.hist
  let old := oldPackets (W.pk z) List.ofFn tr q a.author
  let fresh := full p.program z h old a (block X q)
  have patch : fresh.value.patch = represent (W.pk z) List.ofFn (tr.patch q) :=
    transmit_eq p tr ordinary honest pub
  have cost : fresh.cost = calls (tr.frame q).dirty.card a.row.isSome :=
    transmit_cost p tr pub X
  change (⟨⟨fresh.value.patch,fresh.value.own,fresh.value.word⟩,fresh.cost⟩ :
    Work (Result (bits z))) = _
  rw [patch,cost]
  dsimp only [fresh]
  rw [full_own,full_word,Open.pair_eq p.good.keys]
  dsimp only [actual]
  rw [honest]
  rfl

theorem real (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a) :
    let h := (tr.idx q).state.hist
    let old := oldPackets (W.pk z) List.ofFn tr q a.author
    sparse p.program z h old a (project (dirty h a) a.row.isSome (block X q)) =
      actual tr S W q a := by
  dsimp only
  rw [sparse_project]
  exact real_full p tr ordinary honest pub

theorem real_mean (pub : tr.Posted q a) (f : Work (Result (bits z)) → ℝ) :
    let h := (tr.idx q).state.hist
    let old := oldPackets (W.pk z) List.ofFn tr q a.author
    (𝔼 x : Block M (S.pairs z).length (bits z), f (full p.program z h old a x)) =
      𝔼 s : Sparse (dirty h a) a.row.isSome (S.pairs z).length (bits z),
        f (sparse p.program z h old a s) :=
  full_mean _ _ _ _ _ (shape tr pub) f

end BeeKEMVariants.Dynamic.D1Wire.Entropy
