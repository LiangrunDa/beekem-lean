module

public import Proofs.BeeKEMVariants.D1.Wire.PagedMark

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

namespace Gate
open Proofs.BeeKEM.Variants.C1.Head

variable {M i j : ℕ} {world : Finset ℕ} {name : ℕ → LocalName.Name (Fin M)}
    {m : ℕ → Patch Word Word} {is : List ℕ} {s : Directory.Archive M Unit}
variable {st : State M} {vs : List (File M)} {js : List ℕ}

inductive Matches (world : Finset ℕ) (name : ℕ → LocalName.Name (Fin M))
    (m : ℕ → Patch Word Word) : List (File M) → List ℕ → Prop where
  | nil : Matches world name m [] []
  | msg {v : File M} {i : ℕ} {vs js} (inside : i ∈ world)
      (hit : (Meta.cachePacket v.1).id = .inl (name i)) (data : v.2 = m i)
      (rest : Matches world name m vs js) : Matches world name m (v::vs) (i::js)
  | note {v : File M} {tag : LocalName.Name (Fin M)} {vs js}
      (hit : (Meta.cachePacket v.1).id = .inr tag)
      (rest : Matches world name m vs js) : Matches world name m (v::vs) js

def fees (x : Fin M) (vs : List (File M)) := (vs.map (fun v ↦ rate x v+6)).sum

theorem run (ok : Ready world name m is s st) (unique : Set.InjOn name ↑world)
    (input : Matches world name m vs js) (x : Fin M) :
    let t := route st vs
    ∃ last, Ready world name m (is++js) last t.val ∧
      t.ticks+allocation m is ≤ allocation m (is++js)+fees x vs+1 := by
  induction input generalizing s is st with
  | nil => exact ⟨s,by simpa,by simp [route,fees,Nat.add_comm]⟩
  | @msg v i vs js inside hit data _ ih =>
    obtain ⟨ready,head⟩ := real ok unique inside hit data x
    obtain ⟨last,done,cost⟩ := ih ready
    rw [List.append_assoc,List.singleton_append] at done cost
    refine ⟨last,done,?_⟩
    rw [route]
    have price : fees x (v::vs) = rate x v+6+fees x vs := rfl
    dsimp only [price]
    omega
  | @note v tag vs js hit _ ih =>
    obtain ⟨ready,head⟩ := aux ok hit x
    obtain ⟨last,done,cost⟩ := ih ready
    refine ⟨last,done,?_⟩
    rw [route]
    have price : fees x (v::vs) = rate x v+6+fees x vs := rfl
    dsimp only [price]
    omega

def bits (x : Fin M) (vs : List (File M)) :=
  (vs.map fun v ↦ (Meta.encode x v.1).length).sum

def Fits (x : Fin M) (vs : List (File M)) :=
  ∀ v ∈ vs, v.2.length+1 ≤ (Meta.encode x v.1).length

theorem fee_bound (x : Fin M) (vs : List (File M)) : fees x vs ≤ 85*bits x vs := by
  induction vs with
  | nil => exact le_rfl
  | cons v vs ih =>
    have h : Meta.metadataBits x v.1.info+1 ≤ (Meta.encode x v.1).length := by
      rw [Meta.length_exact,Meta.contextBits,Meta.width]
      omega
    change rate x v+6+fees x vs ≤ 85*((Meta.encode x v.1).length+bits x vs)
    rw [rate]
    omega

theorem once_upper (m : ℕ → Patch Word Word) (is : List ℕ) (i : ℕ) :
    allocation m (is++[i]) ≤ allocation m is + 84*((m i).length+1) := by
  have a := List.toFinset_card_of_nodup (first_once is)
  have b := List.toFinset_card_of_nodup (first_once (is++[i]))
  rw [first_set] at a b
  rw [allocation,allocation,a,b,first_step]
  split
  · omega
  simp only [volume,List.map_append,List.map_cons,List.map_nil,List.sum_append,
    List.sum_cons,List.sum_nil,List.length_append,List.length_cons,List.length_nil]
  omega

theorem total (x : Fin M) (input : Matches world name m vs js) (width : Fits x vs)
    (is : List ℕ) : allocation m (is++js) ≤ allocation m is + 84*bits x vs := by
  induction input generalizing is with
  | nil => simp [bits]
  | @msg v i vs js _ _ data _ ih =>
    have w := width v List.mem_cons_self
    rw [data] at w
    have tail := ih (fun v mem ↦ width v (List.mem_cons_of_mem _ mem)) (is++[i])
    rw [List.append_assoc,List.singleton_append] at tail
    have add := once_upper m is i
    change _ ≤ _ + 84*((Meta.encode x v.1).length+bits x vs)
    omega
  | @note v tag vs js _ _ ih =>
    have tail := ih (fun v mem ↦ width v (List.mem_cons_of_mem _ mem)) is
    change _ ≤ _ + 84*((Meta.encode x v.1).length+bits x vs)
    omega

end Gate

end BeeKEMVariants.Dynamic.D1Wire.Paged
