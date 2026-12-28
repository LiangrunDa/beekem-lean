module

public import Proofs.BeeKEMVariants.D1.Wire.WireSender

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z i : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

def coins (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) :
    Coins (S.pairs z).length (bits z) where
  own := (X (member M q)).1
  key i := (X (parent M q i)).1
  temp i s := ((X (parent M q i)).2.2 s).1
  last := ((X (session M q)).2.2 false).1
  word := (X (session M q)).2.1

def transmit (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  let h := (tr.idx q).state.hist
  send p.program z (coins X q) (Recover.layout (h.publish a) h.rank) h.rank
    (h.inbox a.author) (oldPackets (W.pk z) List.ofFn tr q a.author) a.row.isSome

theorem transmit_cost (pub : tr.Posted q a) (X : Embedding.Draws S z (Q*(M+1))) :
    (transmit p tr X q a).cost = calls (tr.frame q).dirty.card a.row.isSome := by
  dsimp only [transmit]
  rw [send_cost,public_layout tr pub]
  rfl

private theorem make_box (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (b e : Addr Q M) (s : Bool) (k : Role) :
    Open.makeBox p.program z (Open.pair p.program z ((X b).2.2 s).1)
      (W.pk z (tr.lane e).1.pair.1)
      (List.ofFn (Controller.message tr.π k (tr.lane b).1)) =
    Prod.map (W.pk z) List.ofFn
      (cipher tr.π k s (tr.lane e).1.pair.1 (tr.lane b).1 (tr.lane b).2) := by
  have key : W.pk z (tr.lane e).1.pair.1 = (Open.pair p.program z (X e).1).1 := by
    rw [honest,Open.pair_eq p.good.keys]
    rfl
  rw [key,Open.makeBox_eq p.good.keys p.good.share]
  cases s <;> simp [cipher,honest,ordinary,Recover.lane,Replay.plain,Embedding.draw,
    Embedding.generate,Embedding.primitive,low]

private theorem row_box (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (q : Fin Q) (i : ℕ) (s : Bool) :
    Open.makeBox p.program z (Open.pair p.program z ((coins X q).temp i s))
      (currentKey (W.pk z) tr q (side i s))
      (Open.pair p.program z ((coins X q).key i)).2 =
      Prod.map (W.pk z) List.ofFn ((data tr q).box i s) := by
  have key : (Open.pair p.program z ((coins X q).key i)).2 =
      List.ofFn (Controller.message tr.π .parent (tr.lane (parent M q i)).1) := by
    rw [honest,ordinary,Open.pair_eq p.good.keys]
    rfl
  rw [key]
  exact make_box p tr ordinary honest (parent M q i)
    (ref ((tr.frame q).addresses tr.flags q (side i s))) s .parent

private theorem rows_eq (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (pairs : Keys) (dst : ℕ → Word)
    (keys_ok : ∀ i ∈ (tr.frame q).dirty, pairs i =
      Open.pair p.program z ((coins X q).key i))
    (dest_ok : ∀ i, 0 < i → i < 2*(tr.frame q).n → dst i = currentKey (W.pk z) tr q i)
    (is : List ℕ) (sub : ∀ i ∈ is, i ∈ (tr.frame q).dirty) :
    (rows p.program z (coins X q) M pairs dst is).value =
      represent (W.pk z) List.ofFn (is.map ((data tr q).row M)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have inside := sub i (List.mem_cons_self ..)
    obtain ⟨pos,lt⟩ := Finset.mem_Ico.mp ((frame_cost tr pub).1 inside)
    have eq (s : Bool) : dst (side i s) = currentKey (W.pk z) tr q (side i s) := by
      apply dest_ok <;> cases s <;> simp [side] <;> omega
    have pk : (Open.pair p.program z ((coins X q).key i)).1 =
        W.pk z ((data tr q).key i) := by
      rw [Open.pair_eq p.good.keys,data,honest]
      rfl
    have rest := ih fun j hj ↦ sub j (List.mem_cons_of_mem _ hj)
    simp only [rows,next,boxOf,keyPair,encapsulate,done,rest,keys_ok i inside,eq,
      row_box p tr ordinary honest,pk]
    change (_,_) :: _ = (_,render _ _ _) :: _
    congr 3
    simp only [Content.row,parentPacket,render,Option.map_some]
    congr 1
    funext s
    cases s <;> rfl

private theorem personal_eq (honest : tr.lane = Recover.lane S z X)
    (q : Fin Q) {live : Bool} (h : live) :
    (personal p.program z (coins X q) live).value.1 = W.pk z (data tr q).personal := by
  rw [personal,ite_eq_left h,keyPair,Open.pair_eq p.good.keys,data,honest]
  rfl

private theorem last_box (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (q : Fin Q) :
    Open.makeBox p.program z (Open.pair p.program z (coins X q).last)
        (currentKey (W.pk z) tr q 1) (List.ofFn (coins X q).word) =
      Prod.map (W.pk z) List.ofFn (data tr q).top := by
  have word : (coins X q).word = Controller.message tr.π .session
      (tr.lane (session M q)).1 := by rw [honest]; rfl
  rw [word]
  exact make_box p tr ordinary honest (session M q)
    (ref ((tr.frame q).addresses tr.flags q 1)) false .session

theorem transmit_eq (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a) :
    (transmit p tr X q a).value = represent (W.pk z) List.ofFn (tr.patch q) := by
  let h := (tr.idx q).state.hist
  let xs := (tr.frame q).dirty.sort (· ≤ ·)
  let own := (personal p.program z (coins X q) a.row.isSome).value.1
  let table := (keys p.program z (coins X q) xs).value
  let dst := destination (Recover.scrub (tr.frame q)) h.rank (h.inbox a.author)
    (oldPackets (W.pk z) List.ofFn tr q a.author) own (fun i ↦ (table i).1)
  have own_ok : a.row.isSome → own = W.pk z (data tr q).personal :=
    personal_eq p tr honest q
  have keys_ok (i : ℕ) (hi : i ∈ (tr.frame q).dirty) :
      table i = Open.pair p.program z ((coins X q).key i) :=
    keys_hit _ _ _ xs ((Finset.mem_sort _).mpr hi)
  have dst_ok (i : ℕ) (pos : 0 < i) (lt : i < 2*(tr.frame q).n) :
      dst i = currentKey (W.pk z) tr q i := by
    apply destination_eq (W.pk z) List.ofFn tr pub own_ok _ pos lt
    intro j hj
    rw [keys_ok j hj,Open.pair_eq p.good.keys,data,honest]
    rfl
  have root := dst_ok 1 (by decide) (by have := tr.positive pub; omega)
  dsimp only [transmit]
  rw [public_layout tr pub,patch_eq tr pub,live_eq tr pub]
  change (finish p.program z (coins X q) M a.row.isSome dst own
    (rows p.program z (coins X q) M table dst xs).value).value = _
  rw [rows_eq p tr ordinary honest pub table dst keys_ok dst_ok xs
    (fun _ hi ↦ (Finset.mem_sort _).mp hi)]
  by_cases live : a.row.isSome
  · simp only [finish,ite_eq_left live,next,boxOf,sample,keyPair,encapsulate,done,
      root,last_box p tr ordinary honest,own_ok live]
    simp [Content.patch,live,represent,render,sessionPacket,memberPacket,xs]
    funext s
    cases s <;> rfl
  simp [finish,live,done,Content.patch,xs]

end BeeKEMVariants.Dynamic.D1Wire
