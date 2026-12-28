module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseLoad

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {z M Q n i k : ℕ}
  {A B : Type} {q : Fin Q} {a : Addr Q M}
  {cache : Cache Q M (P z).PK (Bits (bits z))}

def readBox (W : Wire P) (z : ℕ) (packet : Option (Recover.Output P bits z))
    (side : Bool) : Option Open.Box :=
  (packet.bind (fun p ↦ p.boxes side)).map fun b ↦ (W.pk z b.1,List.ofFn b.2)

def source (W : Wire P) (z : ℕ) (cache : Cache Q M (P z).PK (Bits (bits z)))
    (i : ℕ) : Source (Symbol Q M) where
  parent a b := match a with
    | .inl _ => none
    | .inr addr => readBox W z (cache.node addr) b
  last _ := readBox W z (cache.top i) false

noncomputable section
variable (tr : Trace Q M (P z).PK B (Bits (bits z)) A)

theorem readBox_eq (W : Wire P) {b : Bool} {node : Node (Addr Q M)}
    (edge : tr.graph.edge b a tr.lane = Replay.ptr node) :
    readBox W z (some (tr.packetAt a)) b = some (Recover.box W z (some (tr.packetAt a)) b) := by
  cases node <;>
    simp [readBox,Recover.box,Trace.packetAt,Controller.emit,Controller.packet,edge,Replay.ptr]

theorem archive_edge {stop : Addr Q M} {t : Layout (Addr Q M)}
    (ar : Birth.Archive tr.graph tr.lane stop n t) (hi : k ∈ parents n) (b : Bool) :
    tr.graph.edge b (ref (t k)) tr.lane = Replay.ptr (t (Birth.side k b)) := by
  have h := ar.saved k hi
  obtain ⟨j,e⟩ := ar.wired _ hi
  rw [e,Recorded] at h
  rw [e,ref]
  cases b with
  | false => exact h.2.2.1
  | true => exact h.2.2.2

theorem session_packet (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (found : lookup tr.flags i = some q) :
    (Recover.messages tr n i).lookup M = some (tr.packetAt (session M q)) := by
  obtain ⟨b,_,pub,rank,_,packet,_⟩ := Recover.from_history tr q n le i mem
  have born := tr.birth pub
  rw [rank] at born
  obtain rfl : b = q := Option.some.inj (born.symm.trans found)
  rw [packet,Recover.patch_top tr (Stage.Index.live_iff.mpr ⟨_,pub,row⟩)]

theorem aligned (W : Wire P) (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (covered : Covers cache tr.flags (Recover.messages tr n)
      ((tr.base n).state.hist.dag.atEvent i)) :
    let v := (tr.base n).book i
    Aligned (source W z cache i) v.nodes v.n (Recover.slice W z M (Recover.pickAt tr n i)) := by
  let v := (tr.base n).book i
  obtain ⟨b,_,born,_⟩ := (tr.sound n le).old mem
  obtain ⟨ar,left,_,packets,top⟩ := Recover.packets tr b le mem row born
  have fit := (tr.sound n le).cat i mem
  have cap : v.n ≤ M := Version.size fit
  refine ⟨fit.wired,?_,?_⟩
  · intro k inside side
    obtain ⟨j,hj,r,_,hit,name,file⟩ := linked tr n le i mem k inside
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp inside
    have got := (covered j hj r hit).2 k lo (hi.trans_le cap) _ file
    have eq : ref (v.addresses tr.flags b k) = parent M r k := by
      rw [Version.addresses,Function.comp_apply,D1Path.label_eq]
      exact congrArg (project M tr.flags b) name
    have packet := packets k inside
    have edge := archive_edge tr ar inside side
    unfold v at eq
    rw [eq] at edge packet
    dsimp only [source,Recover.slice,Recover.header]
    rw [name,packet]
    dsimp only
    rw [got]
    exact readBox_eq tr W edge
  have got := (covered i (Finset.mem_insert_self ..) b born).1 _
    (session_packet tr le mem row born)
  dsimp only [source,Recover.slice]
  rw [got,top]
  exact readBox_eq tr W left

end
end BeeKEMVariants.Dynamic.D1Traverse
