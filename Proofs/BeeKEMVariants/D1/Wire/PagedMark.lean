module

public import Proofs.BeeKEMVariants.D1.Wire.PagedGate

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

namespace Gate
open Proofs.BeeKEM.Variants.C1.Head

variable {M i j : ℕ} {world : Finset ℕ} {name : ℕ → LocalName.Name (Fin M)}
    {m : ℕ → Patch Word Word} {is : List ℕ} {s : Directory.Archive M Unit}
variable {st : State M} {v : File M}

def rate (x : Fin M) (v : File M) := 63*Meta.metadataBits x v.1.info+16

theorem new_number (ok : Ready world name m is s st) (fresh : j ∉ is) :
    st.ram.heads = (first (is++[j])).idxOf j := by
  have miss : j ∉ first is := by simpa [first]
  have n := List.toFinset_card_of_nodup (first_once is)
  rw [first_set] at n
  rw [ok.ram.heads,(catalog_size ..).1,n,first_step,ite_eq_right fresh]
  simp [List.idxOf_append,miss]

theorem real (ok : Ready world name m is s st) (unique : Set.InjOn name ↑world)
    (inside : j ∈ world) (hit : (Meta.cachePacket v.1).id = .inl (name j))
    (data : v.2 = m j) (x : Fin M) :
    let out := step st v
    Ready world name m (is++[j]) (Directory.Wire.process s v.1).state out.val ∧
      out.ticks+allocation m is ≤ allocation m (is++[j])+rate x v := by
  have dp := Directory.Depot.process_eq ok.refines ok.valid v.1
  have p := Directory.Wire.process_spec ok.valid v.1
  have known := seen ok inside hit
  obtain ⟨layout,fee⟩ := once ok.ram j
  have r := Directory.Wire.process_price x ok.valid v.1
  simp only [step,hit,data]
  refine ⟨⟨p.valid,dp.layout,?_,?_,?_⟩,?_⟩
  · rw [known]
    exact layout
  · intro i mem
    have e : name i = name j ↔ i=j := ⟨unique mem inside,fun h ↦ congrArg name h⟩
    rw [absent_step ok.valid,hit,ok.absent i mem]
    simp only [ne_eq,Sum.inl.injEq,e,List.mem_append,List.mem_singleton,not_or]
    exact and_comm
  · intro i mem live
    by_cases old : i ∈ is
    · exact retained ok old mem v j
    have eq := List.mem_singleton.mp ((List.mem_append.mp live).resolve_left old)
    subst i
    refine ⟨_,hit ▸ p.packet,?_⟩
    have entered : (st.dirs.process v.1).added = true := by
      rw [dp.added,p.added,hit]
      exact (ok.absent _ inside).mpr old
    simp only [ite_eq_left entered,dp.slot,Function.update_self]
    exact new_number ok old
  rw [known,dp.frames,rate]
  omega

theorem aux (ok : Ready world name m is s st) {tag : LocalName.Name (Fin M)}
    (hit : (Meta.cachePacket v.1).id = .inr tag) (x : Fin M) :
    let out := step st v
    Ready world name m is (Directory.Wire.process s v.1).state out.val ∧
      out.ticks ≤ rate x v := by
  have dp := Directory.Depot.process_eq ok.refines ok.valid v.1
  have p := Directory.Wire.process_spec ok.valid v.1
  have r := Directory.Wire.process_price x ok.valid v.1
  simp only [step,hit]
  refine ⟨⟨p.valid,dp.layout,ok.ram,?_,?_⟩,?_⟩
  · intro i mem
    rw [absent_step ok.valid,hit,ok.absent i mem]
    simp
  · intro i mem live
    obtain ⟨h,slot,num⟩ := ok.tags i mem live
    exact ⟨h,p.grows.address slot,num⟩
  rw [dp.frames,rate]
  omega

end Gate

end BeeKEMVariants.Dynamic.D1Wire.Paged
