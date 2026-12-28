module

public import Proofs.BeeKEMVariants.D1.Wire.WireBounds

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage Controller
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib Turing.MultiTapeTM

variable {α β A : Type} {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

def Code.along (k : Code Word) (f : α → Word) : Code α where
  raw x := k.raw (f x)
  width := k.width
  write x := k.write (f x)
  read := k.read
  ok x := k.ok (f x)
  size x := k.size (f x)
  undo x := k.undo (f x)

private theorem render_packet (k w : Code Word) (f : α → Word) (g : β → Word)
    (u : Packet α β) :
    writePacket k w (render f g u) = writePacket (k.along f) (w.along g) u := by
  dsimp only [writePacket,render]
  cases u.recipient <;> cases u.boxes false <;> cases u.boxes true <;> rfl

theorem write_represent (k w : Code Word) (f : α → Word) (g : β → Word) (xs : Patch α β) :
    write k w (represent f g xs) = write (k.along f) (w.along g) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change writePacket k w (render f g x.2) ++ write k w (represent f g xs) =
      writePacket (k.along f) (w.along g) x.2 ++ write (k.along f) (w.along g) xs
    rw [render_packet,ih]

private theorem readRows_along (k w : Code Word) (f : α → Word) (g : β → Word)
    (M : ℕ) (is : List ℕ) (u : Word) :
    readRows (k.along f) (w.along g) M is u = readRows k w M is u := by
  induction is generalizing u with
  | nil => rfl
  | cons i is ih =>
    simp only [readRows,ih]
    rfl

theorem read_along (k w : Code Word) (f : α → Word) (g : β → Word)
    (M : ℕ) (d : Finset ℕ) (live : Bool) (u : Word) :
    read (k.along f) (w.along g) M d live u = read k w M d live u := by
  simp only [read,readRows_along]
  rfl

def emitWire (k : Code Word) (b : ℕ) (headBits auth : Word)
    (out : Work (Patch Word Word)) : Work Word :=
  ⟨envelope k (fixed id b) headBits auth out.value,out.cost⟩

def charge (out : Work Word) : Charge := ⟨out.value.length,out.cost⟩

def receive (k : Code Word) (b : ℕ) (g : Variants.C1.History (Fin M))
    (i headLength : ℕ) (message : Word) :=
  onHistory k (fixed id b) g i (message.drop headLength)

noncomputable section

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

def outgoing (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q)
    (a : Variants.C1.Event (Fin M)) (k : Code Word) (headBits auth : Word) :=
  emitWire k (bits z) headBits auth (transmit p tr X q a)

theorem outgoing_eq (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (k : Code Word) (headBits auth : Word) :
    (outgoing p tr X q a k headBits auth).value =
      envelope (k.along (W.pk z)) (words (bits z)) headBits auth (tr.patch q) := by
  dsimp only [outgoing,emitWire,envelope]
  rw [transmit_eq p tr ordinary honest pub,write_represent]
  rfl

structure Transmission (W : Wire P) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (k : Code Word) (headBits auth : Word) (out : Work Word) : Prop where
  exact_cost : charge out =
    price k.width (bits z) (tr.frame q).dirty.card a.row.isSome headBits auth
  random_bits : out.cost.randomBits (S.pairs z).length (bits z) =
    (3*(tr.frame q).dirty.card + 2*a.row.isSome.toNat)*(S.pairs z).length +
      a.row.isSome.toNat*(bits z)
  sequential_cost : ¬forked tr q a → (charge out).Within
    (price k.width (bits z) (2 * Nat.clog 2 ((tr.frame q).n+1)) a.row.isSome headBits auth)
  live_cost : ¬forked tr q a → a.row.isSome → (charge out).Within
    (price k.width (bits z) (Nat.clog 2 (tr.frame q).n) true headBits auth)
  concurrent_cost : (charge out).Within
    (price k.width (bits z) ((tr.frame q).n-1) a.row.isSome headBits auth)
  fork_cost : forked tr q a → charge out =
    price k.width (bits z) ((tr.frame q).n-1) a.row.isSome headBits auth
  parse : ∀ {n : ℕ} {x : Fin M}, q.val < n → n ≤ Q →
    (tr.idx q).state.hist.rank ∈ (tr.base n).state.hist.inbox x →
    let h := receivingHistory (tr.base n) x
    receive k (bits z) h (tr.idx q).state.hist.rank headBits.length out.value =
      (represent (W.pk z) List.ofFn (tr.patch q),auth)

theorem delivery (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    {k : Code Word} (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (headBits auth : Word) :
    Transmission (S := S) tr W q a k headBits auth
      (outgoing p tr X q a k headBits auth) := by
  let c := k.along (W.pk z)
  have valid : ∀ v : Seed S z, c.ok (generate S z v).1 := ok
  have eq : charge (outgoing p tr X q a k headBits auth) =
      measured p tr X q a c headBits auth := by
    rw [charge,outgoing_eq p tr ordinary honest pub]
    rfl
  constructor
  · rw [eq]
    exact (exact_charge p tr ordinary honest pub valid _ _).2
  · change (transmit p tr X q a).cost.randomBits _ _ = _
    rw [transmit_cost p tr pub]
    rfl
  · intro single
    rw [eq]
    exact sequential p tr ordinary honest pub single valid _ _
  · intro single live
    rw [eq]
    exact sequential_live p tr ordinary honest pub single live valid _ _
  · rw [eq]
    exact concurrent p tr ordinary honest pub valid _ _
  · intro fork
    rw [eq]
    exact fork_exact p tr ordinary honest pub fork valid _ _
  intro n x later le got
  rw [outgoing_eq p tr ordinary honest pub]
  have rep : c.raw = W.pk z := by
    funext y
    exact congrFun raw _
  dsimp only [receive,onHistory]
  rw [← read_along k (fixed id (bits z)) (W.pk z) (fun v : Bits (bits z) ↦ List.ofFn v)]
  exact actual_read tr honest pub valid rep later le got headBits auth

theorem fixed_width (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    {width : ℕ} (sz : ∀ v : Seed S z, (W.pk z (generate S z v).1).length = width)
    (headBits auth : Word) :
    Transmission (S := S) tr W q a (fixed id width) headBits auth
      (outgoing p tr X q a (fixed id width) headBits auth) :=
  delivery p tr ordinary honest pub rfl sz headBits auth

theorem uniform (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
        {X : Embedding.Draws S z (Q*(M+1))} {q : Fin Q} {a : Variants.C1.Event (Fin M)},
        tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X → tr.Posted q a →
        ∀ headBits auth : Word,
          Transmission (S := S) tr W q a (padded id (cap z)) headBits auth
            (outgoing p tr X q a (padded id (cap z)) headBits auth) := by
  obtain ⟨cap,time,all⟩ := public_width p
  refine ⟨cap,time,?_⟩
  intro Q M z A tr X q a ordinary honest pub headBits auth
  exact delivery p tr ordinary honest pub rfl (all z) headBits auth

end
end BeeKEMVariants.Dynamic.D1Wire
