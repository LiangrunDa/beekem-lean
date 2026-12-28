module

public import Proofs.BeeKEMVariants.D1.Paths.PathTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Path
open Heap Birth Stage

variable {Q M n i j : ℕ} {q : Fin Q} {v : Version Q M} {c : Change}

def slots (n : ℕ) : Change → List ℕ
  | .keep => []
  | .grow => if n = 0 then [] else [n]
  | .replace k => [k]
  | .shrink k =>
    if 2 ≤ n then
      if k < 2*(n-1) then [k,2*n-2,2*n-1] else [2*n-2,2*n-1]
    else [1]

theorem slots_ok (legal : Legal n c) :
    (slots n c).Nodup ∧ (slots n c).length ≤ 3 ∧ ∀ i ∈ slots n c, i ∈ leaves n := by
  cases c with
  | keep => simp [slots]
  | grow =>
    by_cases h : n = 0
    · simp [slots,h]
    simp [slots,h]
    omega
  | replace k =>
    have b := leaf_iff.mp legal
    simp [slots,b]
  | shrink k =>
    have b := leaf_iff.mp legal
    simp only [slots]
    split_ifs <;> simp <;> omega

def withSlots (q : Fin Q) (j n : ℕ) (root : Node (Symbol Q M)) :
    Change → Plan (Symbol Q M) × List (Node (Symbol Q M))
  | .keep => (keep root,[])
  | .grow =>
    if n = 0 then (⟨⟨.leaf (tag Q M j),[],0⟩,0,0,1⟩,[]) else
      let p := seek root n
      let y := Node.fork (names M q n) p.here (.leaf (tag Q M j))
      let a := p.replace y
      (⟨(merge (names M q) a a).prepend n y,1,p.down,1⟩,[p.here])
  | .replace i =>
    let p := seek root i
    let a := p.replace (.leaf (tag Q M j))
    (⟨merge (names M q) a a,1,p.down,1⟩,[p.here])
  | .shrink i =>
    if 2 ≤ n then
      let p := seek root (n-1)
      let l := branch p.here (2*n-2)
      let r := branch p.here (2*n-1)
      let a := p.replace (if i = 2*n-2 then r else l)
      if i < 2*(n-1) then
        let d := seek root i
        let b := d.replace r
        (⟨merge (names M q) a b,2,p.down+d.down,0⟩,[d.here,l,r])
      else (⟨merge (names M q) a a,1,p.down,0⟩,[l,r])
    else (keep root,[root])

theorem withSlots_fst (q : Fin Q) (j n : ℕ) (root : Node (Symbol Q M)) (c : Change) :
    (withSlots q j n root c).1 = run q j n root c := by
  cases c with
  | keep | replace => rfl
  | grow =>
    by_cases h : n = 0 <;> simp only [withSlots,h,ite_true,ite_false,run,extend]
  | shrink i =>
    by_cases h : 2 ≤ n
    · by_cases b : i < 2*(n-1) <;>
        simp only [withSlots,h,b,ite_true,ite_false,run,contract]
    simp only [withSlots,h,ite_false,run,contract]

theorem withSlots_snd (q : Fin Q) (j : ℕ) (old : Wired v.n v.nodes)
    (legal : Legal v.n c) :
    (withSlots q j v.n (v.nodes 1) c).2 = (slots v.n c).map v.nodes := by
  cases c with
  | keep => rfl
  | grow =>
    by_cases h : v.n = 0
    · simp [withSlots,slots,h]
    have e := seek_spec old (v := v.n) (by omega) (by omega)
    simp [withSlots,slots,e,h]
  | replace i =>
    obtain ⟨lo,hi⟩ := leaf_iff.mp legal
    simp [withSlots,slots,seek_spec old (by omega) hi]
  | shrink i =>
    obtain ⟨lo,hi⟩ := leaf_iff.mp legal
    by_cases h : 2 ≤ v.n
    · by_cases b : i < 2*(v.n-1)
      · simp [withSlots,slots,h,b,last_left old h,last_right old h,seek_spec old (by omega) hi]
      simp [withSlots,slots,h,b,last_left old h,last_right old h]
    simp [withSlots,slots,h]

end BeeKEMVariants.Dynamic.D1Path
