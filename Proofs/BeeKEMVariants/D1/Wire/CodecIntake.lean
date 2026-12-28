module

public import Proofs.BeeKEMVariants.D1.Wire.CodecTotals

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Codec

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z n : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
    {S : Setup P bits} {W : Wire P} {A : Type} {k : Code Word}

def receiveAll (x : Fin M) (f : Field k) (b : ℕ) (authentic : Meta.Auth M) (group : Word) :
    List Word → Meter (List (Option (Delivery M)) × ℕ)
  | [] => ⟨([],0),1⟩
  | w::ws =>
    let r := receive x f b authentic group w
    let rs := receiveAll x f b authentic group ws
    ⟨(r.val::rs.val.1,r.checks+rs.val.2),r.ticks+rs.ticks+10⟩

variable (f : Field k) (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}
    {group : Word} {main aux : Meta.Tags M}

include p in
theorem produced_service (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (anchor : Fin M)
    {v : Meta.Frame (Fin M)} (made : Meta.Produced tr W n k group main aux v) :
    let w := Meta.encode anchor v
    Service f (bits z) v (Meta.keyPackets k (bits z) v).1 w (8000*w.length) := by
  rcases made with ⟨q,_,a,pub,rfl⟩ | ⟨q,_,y,i,rs,_,_,rfl⟩
  · dsimp only
    rw [keys_submit p tr ordinary honest pub raw ok]
    exact linear (message_ready f p tr ordinary honest pub ok _ _)
      (keys_submit p tr ordinary honest pub raw ok _ _) anchor rfl
      (count_le_data p tr ordinary honest pub ok pos _ _)
  exact attachment f (bits z) anchor _ _ _ _

include p in
theorem receive_all (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : k.raw = id) (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (pos : 0 < k.width + bits z) (anchor x : Fin M) (authentic : Meta.Auth M)
    (vs : List (Meta.Frame (Fin M)))
    (made : ∀ v ∈ vs, Meta.Produced tr W n k group main aux v)
    (confirmed : ∀ v ∈ vs, authentic v.info.header.name.1 (Meta.signed x v) v.auth = true) :
    let us := vs.map (Meta.encode anchor)
    let r := receiveAll x f (bits z) authentic group us
    r.val.1 = us.map (Meta.unpack x authentic group k (bits z)) ∧
      r.val.1 = vs.map (fun v ↦ some (v.info,Meta.cachePacket v,(Meta.keyPackets k (bits z) v).1)) ∧
      r.val.2 = vs.length ∧ r.ticks ≤ 8010*(us.map List.length).sum+1 := by
  induction vs with
  | nil => exact ⟨rfl,rfl,rfl,by change 1 ≤ 8010*0+1; decide⟩
  | cons v vs ih =>
    obtain ⟨tail,ans,calls,cost⟩ := ih (fun w h ↦ made w (List.mem_cons_of_mem _ h))
      (fun w h ↦ confirmed w (List.mem_cons_of_mem _ h))
    have mv := made v (List.mem_cons_self ..)
    have g := (Meta.produced_fit tr honest ok mv).2
    have head := (produced_service f p tr ordinary honest raw ok pos anchor mv).authenticated
      x authentic (confirmed v (List.mem_cons_self ..))
    dsimp only at head
    rw [g] at head
    obtain ⟨spec,hr,cn,le⟩ := head
    have nz : 0 < (Meta.encode anchor v).length := by
      rw [Meta.length_exact,Meta.contextBits]
      omega
    simp only [List.map_cons,receiveAll,List.length_cons,List.sum_cons]
    exact ⟨congrArg₂ List.cons spec tail,congrArg₂ List.cons hr ans,by omega,by omega⟩

end BeeKEMVariants.Dynamic.D1Wire.Codec
