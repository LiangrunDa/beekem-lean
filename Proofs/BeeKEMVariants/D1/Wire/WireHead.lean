module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadPath

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage Controller
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib Turing.MultiTapeTM

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

structure Publication (W : Wire P) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (k : Code Word) (group auth : Word) (out : Work Word) : Prop where
  core : Transmission (S := S) tr W q a k
    (preamble tr.anchor group (info tr q a k) auth) auth out
  encoded : out.value = encode tr.anchor (message tr W q a k group auth)
  length : out.value.length = fullPrice tr q a k group auth
  fieldWidth : indexBits tr.anchor (info tr q a k) ≤ width (maxMain M q.val (keySize tr q a k))
  sequential : ¬forked tr q a →
    out.value.length ≤ limit tr q a k group auth 22 (2*Nat.clog 2 ((tr.frame q).n+1))
  live : ¬forked tr q a → a.row.isSome →
    out.value.length ≤ limit tr q a k group auth 22 (Nat.clog 2 (tr.frame q).n)
  concurrent : out.value.length ≤
    limit tr q a k group auth (25 + 5*peak tr q a) ((tr.frame q).n-1)
  parse : ∀ rest, Meta.parse tr.anchor (out.value ++ rest) = (message tr W q a k group auth,rest)
  canonical : checked tr.anchor out.value = some (message tr W q a k group auth)
  valid : ∀ authentic : Auth M, verify tr.anchor authentic out.value =
    some (message tr W q a k group auth) ↔
      authentic a.author (signed tr.anchor (message tr W q a k group auth)) auth = true
  read : ∀ (x : Fin M) (authentic : Auth M),
    authentic a.author (signed x (message tr W q a k group auth)) auth = true →
    unpack x authentic group k (bits z) out.value =
      some (info tr q a k,.real (causal tr q a),represent (W.pk z) List.ofFn (tr.patch q))
  event : eventOf (info tr q a k) = some a
  localName : (causal tr q a).name = (a.author,(tr.idx q).state.count a.author+1)
  origin : ∀ n, q.val < n → n ≤ Q → pool tr n (.real (causal tr q a))

theorem deliver (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (group auth : Word) :
    Publication (S := S) tr W q a k group auth (submit p tr X q a k group auth) where
  core := D1Wire.delivery p tr ordinary honest pub raw ok _ _
  encoded := submit_eq p tr ordinary honest pub _ _ _
  length := length_submit p tr ordinary honest pub ok _ _
  fieldWidth := index_upper tr pub _
  sequential single := (length_submit p tr ordinary honest pub ok _ _).le.trans
    (full_sequential tr pub single k group auth)
  live single live := (length_submit p tr ordinary honest pub ok _ _).le.trans
    (full_live tr pub single live k group auth)
  concurrent := (length_submit p tr ordinary honest pub ok _ _).le.trans
    (full_concurrent tr pub k group auth)
  parse := parse_submit p tr ordinary honest pub ok _ _
  canonical := checked_submit p tr ordinary honest pub ok _ _
  valid := verify_submit p tr ordinary honest pub ok _ _
  read := unpack_submit p tr ordinary honest pub raw ok _ _
  event := real_event tr pub _
  localName := author_count tr pub
  origin _ later last := archive_real tr pub later last

theorem fixed_width (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a)
    {w : ℕ} (sz : ∀ v : Seed S z, (W.pk z (generate S z v).1).length = w)
    (group auth : Word) :
    Publication (S := S) tr W q a (fixed id w) group auth
      (submit p tr X q a (fixed id w) group auth) :=
  deliver p tr ordinary honest pub rfl sz group auth

theorem uniform (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
        {X : Embedding.Draws S z (Q*(M+1))},
        tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
        let k := padded id (cap z)
        (∀ {q : Fin Q} {a : Variants.C1.Event (Fin M)}, tr.Posted q a →
          ∀ group auth : Word, Publication (S := S) tr W q a k group auth
            (submit p tr X q a k group auth)) ∧
        (∀ n group main aux, let ps := allPapers tr n
          let cost := accumulate tr n fun q a ↦ budget tr q a k group (tagAt tr main q a)
          submittedBits p tr X k n group main aux ≤ cost +
            (extras group aux ps + 7*overlaps tr n*largest (tr.base n).state tr.anchor group aux ps)) := by
  obtain ⟨cap,time,all⟩ := public_width p
  refine ⟨cap,time,?_⟩
  intro Q M z A tr X ordinary honest
  exact ⟨fun pub group auth ↦ deliver p tr ordinary honest pub rfl (all z) group auth,
    submitted_bound p tr ordinary honest (k := padded id (cap z)) (all z)⟩

end BeeKEMVariants.Dynamic.D1Wire.Meta
