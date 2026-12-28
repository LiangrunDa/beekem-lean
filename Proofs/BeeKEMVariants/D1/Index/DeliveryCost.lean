module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}
variable {f : Codec.Field k} {auth : Meta.Auth M} {fee : Fee M} {group : Word}

def Result.weighted (out : Result M) (per : ℕ) :=
  out.code + out.keys + per*out.frames + out.control + out.inside

theorem input_lengths (x : Fin M) (vs : List (Frame M)) :
    vs.length + weightBits x vs ≤ lengthBits (packets x vs) := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [weightBits,lengthBits,packets,List.length_cons,List.map_cons,List.sum_cons]
      at ih ⊢
    rw [Meta.length_exact,Meta.contextBits]
    omega

structure Cost (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M)
    (fee : Fee M) (group : Word) (d : Store M) (vs : List (Frame M)) (out : Result M) :
    Prop where
  code : out.code = (Codec.receiveAll x f b auth group (packets x vs)).ticks
  count : out.checks = (Codec.receiveAll x f b auth group (packets x vs)).val.2
  checks : out.checks = vs.length
  inside : out.inside = verifiedCost x fee vs
  keys : out.keys ≤ 52*weightBits x vs
  frames : out.frames ≤ 63*lengthBits (packets x vs)+2*vs.length+1
  directory : out.state.localDir =
    (d.localDir.run ((packets x vs).map (Meta.accept x auth group))).1
  time : out.frames = (d.localDir.run ((packets x vs).map (Meta.accept x auth group))).2
  ticks : out.code+out.keys+out.control ≤ 8052*lengthBits (packets x vs)+34*vs.length+2
  localCost : out.localCost ≤ 8151*lengthBits (packets x vs)+3
  total : out.total ≤ 8151*lengthBits (packets x vs)+3+verifiedCost x fee vs

theorem cost (ok : Covers x k b pool vs s d) {ws : List (Frame M)}
    (valid : ∀ v ∈ ws, Certified x f b auth group v) (fee : Fee M) :
    Cost x f b auth fee group d ws (run x f b auth fee group d (packets x ws)) := by
  let out := run x f b auth fee group d (packets x ws)
  have r : Exact d x fee ws out := run_exact valid fee d
  have state := r.state
  have frames := r.frames
  rw [← valid_decode valid] at state frames
  obtain ⟨_,_,_,_,_,bound,_⟩ := Depot.run_spec ok.layout ok.valid x auth group (packets x ws)
  have price : out.frames ≤ 63*lengthBits (packets x ws)+2*ws.length+1 := by
    rw [frames]
    simpa only [lengthBits,packets,List.length_map] using bound
  obtain ⟨same,calls,control⟩ := codec_all x f b auth fee group d (packets x ws)
  have ctrl : out.control = 24*ws.length+1 := by
    simpa only [out,packets,List.length_map] using control
  have mass := input_lengths x ws
  have code := r.code
  have keys := r.keys
  have combined : out.code+out.keys+out.control ≤ 8052*lengthBits (packets x ws)+34*ws.length+2 :=
    by omega
  have net : out.localCost ≤ 8151*lengthBits (packets x ws)+3 := by
    unfold Result.localCost
    omega
  exact ⟨same,calls,r.checks,r.inside,r.keys,price,state,frames,combined,net,
    by rw [Result.total,r.inside]; exact Nat.add_le_add_right net _⟩

theorem Cost.weight {out : Result M} (c : Cost x f b auth fee group d vs out) (per : ℕ) :
    let L := lengthBits (packets x vs)
    out.weighted per ≤ 8052*L+34*vs.length+2 + per*(63*L+2*vs.length+1) + verifiedCost x fee vs := by
  have a := c.ticks
  have b := Nat.mul_le_mul_left per c.frames
  rw [Result.weighted,c.inside]
  dsimp only
  omega

end BeeKEMVariants.Dynamic.Delivery
