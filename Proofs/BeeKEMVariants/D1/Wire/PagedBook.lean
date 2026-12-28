module

public import Proofs.BeeKEMVariants.D1.Wire.PagedActual

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

variable {α : Type} {M i : ℕ} {xs : List (List (ℕ × α))}

abbrev Book (α : Type) := Array (Page α)

def append (M : ℕ) (s : Book α) (xs : List (ℕ × α)) : Codec.Meter (Book α) :=
  let p := make M xs
  ⟨s.push p.val,p.ticks+8⟩

def get (M : ℕ) (s : Book α) (i o : ℕ) : Option α :=
  s[i]?.bind fun p ↦ p.read M o

theorem append_size (M : ℕ) (s : Book α) (xs : List (ℕ × α)) :
    (append M s xs).val.size = s.size + 1 ∧
    (append M s xs).ticks = 60*xs.length+45 := by
  simp only [append,Array.size_push,(make_cost ..).2.2,true_and]

theorem stable (M : ℕ) (s : Book α) (ps : List (ℕ × α)) (hi : i < s.size) (o : ℕ) :
    get M (append M s ps).val i o = get M s i o := by
  simp [get,append,Array.getElem?_push,hi,hi.ne]

theorem hit (s : Book α) {ps : List (ℕ × α)} (ok : Supported M ps) (o : ℕ) :
    get M (append M s ps).val s.size o = ps.lookup o := by
  simp [get,append,make_read ok]

def load (M : ℕ) (s : Book α) : List (List (ℕ × α)) → Codec.Meter (Book α)
  | [] => ⟨s,1⟩
  | ps::tail =>
    let q := append M s ps
    let r := load M q.val tail
    ⟨r.val,q.ticks+r.ticks+6⟩

def bins (s : Book α) := (s.toList.map (fun v ↦ v.rows.size)).sum

def volume (xs : List (List (ℕ × α))) := (xs.map List.length).sum

theorem tally (M : ℕ) (s : Book α) (xs : List (List (ℕ × α))) :
    let r := load M s xs
    r.val.size = s.size+xs.length ∧
      bins r.val = bins s + 2*volume xs + 3*xs.length ∧
      r.ticks = 60*volume xs + 51*xs.length + 1 := by
  induction xs generalizing s with
  | nil => simp [load,volume]
  | cons p ps ih =>
    obtain ⟨n,m,t⟩ := ih (append M s p).val
    have same : bins (append M s p).val = bins s + (2*p.length+3) := by
      simp [bins,append,(make_cost ..).2.1]
    rw [same] at m
    rw [(append_size ..).1] at n
    simp only [load,n,m,t,(append_size ..).2,List.length_cons,
      volume,List.map_cons,List.sum_cons]
    simp only [volume] at m t
    omega

theorem entries (M : ℕ) (s : Book α) (xs : List (List (ℕ × α))) :
    (load M s xs).val.toList = s.toList ++ xs.map (fun p ↦ (make M p).val) := by
  induction xs generalizing s with
  | nil => simp [load]
  | cons p ps ih =>
    simp only [load,ih,append,Array.toList_push,List.append_assoc,
      List.cons_append,List.nil_append,List.map_cons]

theorem find (h : i < xs.length) (ok : Supported M xs[i]) (o : ℕ) :
    get M (load M #[] xs).val i o = xs[i].lookup o := by
  rw [get,← Array.getElem?_toList,entries,Array.toList_empty,List.nil_append,
    List.getElem?_map,List.getElem?_eq_getElem h,Option.map_some,Option.bind_some]
  exact make_read ok _

end BeeKEMVariants.Dynamic.D1Wire.Paged
