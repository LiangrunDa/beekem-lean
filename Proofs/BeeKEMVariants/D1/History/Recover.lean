module

public import Proofs.BeeKEMVariants.D1.Stage.Interface
public import Proofs.BeeKEMVariants.D1.Embedding.Tapes

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Recover

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay

variable {Q M i j z : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits}
    {W : Wire P} {m t r : ℕ → ℕ}
    {f : Fin Q → Bool} {q fallback : Fin Q} {v : Stage.Version Q M}
    {b : Addr Q M} {view : View}

def latestPacket {α β : Type} (patches : ℕ → Stage.Patch α β) (s : View) (o : ℕ) :=
  (s.sort (· ≥ ·)).findSome? (fun j ↦ (patches j).lookup o)

abbrev Output (P : ℕ → Suite) (bits : ℕ → ℕ) (z : ℕ) :=
  Controller.Packet (P z).PK (Bits (bits z))

def box (W : Wire P) (z : ℕ) (packet : Option (Output P bits z)) (r : Bool) : Open.Box :=
  match packet.bind (fun u ↦ u.boxes r) with
  | some (pk,w) => (W.pk z pk, List.ofFn w)
  | none => ([],[])

def header (W : Wire P) (z : ℕ) (packet : Option (Output P bits z)) : Open.Header :=
  ⟨((packet.bind Controller.Packet.recipient).map (W.pk z)).getD [], box W z packet⟩

def slice (W : Wire P) (z M : ℕ) (pick : ℕ → Option (Output P bits z)) : Open.Slice :=
  ⟨fun i ↦ header W z (pick (M-i)), box W z (pick M) false⟩

def sent {α β γ : Type} (π : Controller.Primitive α β γ)
    (T : Replay.Tree (Q*(M+1)) (Controller.Material α β γ))
    (d : Controller.Lane (Q*(M+1)) α β γ) (a : Addr Q M) :=
  Controller.emit π (role a) (fun side ↦ T.edge side a d) a d

def tapes (S : Setup P bits) (z : ℕ) (f : Fin Q → Bool) (fallback q : Fin Q)
    (X : Embedding.Draws S z (Q*(M+1))) : Open.Tapes (Symbol Q M) (S.pairs z).length where
  key a := (X (project M f fallback a)).1
  fresh a r := ((X (project M f fallback a)).2.2 r).1
  last := ((X (session M q)).2.2 false).1

abbrev word (S : Setup P bits) (z : ℕ) (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) :=
  (X (session M q)).2.1

abbrev lane (S : Setup P bits) (z : ℕ) {B : ℕ} (X : Embedding.Draws S z B) :=
  plain (Embedding.draw S z X)

variable (p : Frontier.Inputs S W m t r)
    {X : Embedding.Draws S z (Q*(M+1))}
    {T : Replay.Tree (Q*(M+1)) (Embedding.MaterialAt P bits z)}
    {a : Addr Q M} {u : Node (Symbol Q M)} {s : Bool}

private theorem box_eq
    (edge : T.edge s a (lane S z X) = ptr (rename (project M f fallback) u)) :
    box W z (some (sent (Embedding.primitive S z) T (lane S z X) a)) s =
      Open.makeBox p.program z (Open.pair p.program z ((X a).2.2 s).1)
        (Open.pair p.program z (X (project M f fallback (Open.name u))).1).1
        (List.ofFn (Controller.message (Embedding.primitive S z) (role a)
          (Embedding.generate S z (X a)))) := by
  rw [Open.makeBox_eq p.good.keys p.good.share]
  simp only [box, sent, Controller.emit, Controller.packet, Option.bind_some, edge]
  cases u <;> cases s <;>
    simp [rename, ptr, Open.name, Controller.cipher, lane, plain, Embedding.draw,
      Embedding.generate, Embedding.primitive, low]

theorem parent_header
    (fit : v.ok view)
    (ar : Archive T (lane S z X) b v.n (v.addresses f fallback))
    (hi : i ∈ parents v.n) :
    header W z (some (sent (Embedding.primitive S z) T (lane S z X)
      (ref (v.addresses f fallback i)))) =
    Open.header p.program z (tapes S z f fallback q X) (v.nodes i) := by
  have saved := ar.saved i hi
  obtain ⟨x,eq⟩ := fit.wired i hi
  simp only [Stage.Version.addresses, Function.comp_apply, eq, rename, ref, Recorded] at saved ⊢
  obtain ⟨k,_,left,right⟩ := saved
  let l := v.nodes (2*i)
  let h := v.nodes (2*i+1)
  let y := project M f fallback x
  have pair : Open.pair p.program z (X y).1 =
      (W.pk z (generate S z (X y).1).1, message S z (generate S z (X y).1).2) :=
    Open.pair_eq p.good.keys _
  change Open.Header.mk _ _ = Open.Header.mk
      (Open.pair p.program z (X y).1).1 (fun s ↦
        Open.makeBox p.program z (Open.pair p.program z ((X y).2.2 s).1)
          (Open.pair p.program z (X (project M f fallback (Open.name (Open.child l h s)))).1).1
          (Open.pair p.program z (X y).1).2)
  rw [pair]
  congr 1
  · simp [sent, Controller.emit, Controller.packet, k, lane, plain, Embedding.draw,
      Embedding.generate, y]
  funext s
  have edge : T.edge s y (lane S z X) =
      ptr (rename (project M f fallback) (Open.child l h s)) := by
    cases s
    · exact left
    exact right
  rw [box_eq p edge]
  change role y = .parent at k
  rw [k]
  rfl

theorem session_box (hm : 0 < M)
    (left : T.edge false (session M q) (lane S z X) = ptr (v.addresses f fallback 1))
    (right : T.edge true (session M q) (lane S z X) = .skip) :
    let out := sent (Embedding.primitive S z) T (lane S z X) (session M q)
    out.recipient = none ∧ out.boxes true = none ∧
    box W z (some out) false =
      (Open.publish p.program z (tapes S z f fallback q X) v.nodes
        (List.ofFn (word S z X q))).top := by
  intro out
  refine ⟨?_,?_,?_⟩
  · simp [out,sent,Controller.emit,Controller.packet,session_role q hm]
  · simp [out,sent,Controller.emit,Controller.packet,right]
  change T.edge false (session M q) (lane S z X) =
    ptr (rename (project M f fallback) (v.nodes 1)) at left
  dsimp only [out,Open.publish]
  rw [box_eq p left, session_role q hm, Open.header_key]
  rfl

theorem route_eq {a b : Open.Slice} {n : ℕ}
    (node : ∀ i ∈ parents n, a.node i = b.node i) (top : a.top = b.top)
    (bound : j < 2*n) : Open.route a j = Open.route b j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [Open.route]
    conv_rhs => rw [Open.route]
    by_cases enough : 2 ≤ j
    · have mem : j/2 ∈ parents n := Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      rw [dite_eq_left enough, dite_eq_left enough, node _ mem, ih _ (by omega) (by omega)]
    rw [dite_eq_right enough,dite_eq_right enough,top]

variable {pick : ℕ → Option (Output P bits z)}

structure Ready (S : Setup P bits) (z : ℕ) (X : Embedding.Draws S z (Q*(M+1)))
    (T : Replay.Tree (Q*(M+1)) (Embedding.MaterialAt P bits z))
    (f : Fin Q → Bool) (fallback q : Fin Q) (v : Stage.Version Q M)
    (pick : ℕ → Option (Output P bits z)) : Prop where
  archive : ∃ b, Archive T (lane S z X) b v.n (v.addresses f fallback)
  left : T.edge false (session M q) (lane S z X) = ptr (v.addresses f fallback 1)
  right : T.edge true (session M q) (lane S z X) = .skip
  parents : ∀ i ∈ Heap.parents v.n, pick (M-i) =
    some (sent (Embedding.primitive S z) T (lane S z X) (ref (v.addresses f fallback i)))
  top : pick M = some (sent (Embedding.primitive S z) T (lane S z X) (session M q))

theorem Ready.paths (ok : Ready S z X T f fallback q v pick) (hm : 0 < M)
    (fit : v.ok view) (j : ℕ) (hj : j ∈ leaves v.n) :
    Open.route (slice W z M pick) j =
      Open.route (Open.publish p.program z (tapes S z f fallback q X) v.nodes
        (List.ofFn (word S z X q))) j := by
  apply route_eq _ _ (leaf_iff.mp hj).2
  · intro i hi
    obtain ⟨_,ar⟩ := ok.archive
    dsimp only [slice]
    rw [ok.parents i hi]
    exact parent_header p fit ar hi
  dsimp only [slice]
  rw [ok.top]
  exact (session_box p hm ok.left ok.right).2.2

theorem Ready.receive (ok : Ready S z X T f fallback q v pick) (hm : 0 < M)
    (fit : v.ok view) (hj : j ∈ leaves v.n) (he : v.nodes j = .leaf (tag Q M i))
    {a : Fin Q} (born : lookup f i = some a) :
    Open.receive p.program z (slice W z M pick) j
      (message S z (generate S z (X (member M a)).1).2) =
        (List.ofFn (word S z X q), Nat.log 2 j + 1) ∧
      Nat.log 2 j + 1 ≤ Nat.clog 2 v.n + 1 := by
  obtain ⟨h,le⟩ := Open.public_path _ _ p fit.wired hj he (ok.paths p hm fit j hj)
  rw [Open.route_length] at le
  simp only [tapes,project_tag M fallback born] at h
  exact ⟨h,le⟩

end BeeKEMVariants.Dynamic.Recover
end
