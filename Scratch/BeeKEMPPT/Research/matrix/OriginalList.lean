import Scratch.BeeKEMPPT.Research.matrix.OriginalPatch

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

variable {A B : Type} {h d : ℕ}

def requests (p : ℕ → List B) (n : ℕ) := (List.range n).flatMap p
def portion (p : ℕ → List B) (ns : List A) (j : ℕ) :=
  (ns.drop (requests p j).length).take (p j).length

theorem requests_step (p : ℕ → List B) (n : ℕ) :
    requests p (n+1) = requests p n ++ p n := by
  simp [requests, List.range_succ]

theorem requests_append (p : ℕ → List B) {j n : ℕ} (le : j ≤ n) :
    ∃ t, requests p n = requests p j ++ t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [requests, requests, List.range_add, List.flatMap_append]
  exact ⟨_,rfl⟩

theorem portion_map {f : A → B} {p : ℕ → List B} {ns : List A}
    (ok : ns.map f = requests p d) {j : ℕ} (small : j < d) :
    (portion p ns j).map f = p j := by
  obtain ⟨t,eq⟩ := requests_append p small
  rw [requests_step, List.append_assoc] at eq
  rw [portion, List.map_take, List.map_drop, ok, eq, List.drop_left, List.take_left]

theorem portion_mem {p : ℕ → List B} {ns : List A} {x : A} {j : ℕ}
    (mem : x ∈ portion p ns j) : x ∈ ns :=
  List.mem_of_mem_drop (List.mem_of_mem_take mem)

theorem portion_index {p : ℕ → List B} {ns : List A} {x : A} {j : ℕ}
    (mem : x ∈ portion p ns j) :
    ∃ a, (requests p j).length ≤ a ∧ a < (requests p (j+1)).length ∧
      ∃ ha : a < ns.length, ns[a] = x := by
  obtain ⟨k,le,hk⟩ := List.mem_iff_getElem.mp mem
  simp only [portion, List.getElem_take, List.getElem_drop] at hk
  simp only [portion, List.length_take, List.length_drop] at le
  exact ⟨_, Nat.le_add_right _ k, by rw [requests_step, List.length_append]; omega, _, hk⟩

theorem portion_away {p : ℕ → List B} {ns : List A} {x : A} (nd : ns.Nodup) {j k : ℕ}
    (lt : j < k) (a : x ∈ portion p ns j) (b : x ∈ portion p ns k) : False := by
  obtain ⟨r,_,hi,hr,er⟩ := portion_index a
  obtain ⟨s,lo,_,hs,es⟩ := portion_index b
  have eq := nd.getElem_inj.mp (er.trans es.symm)
  obtain ⟨tail, et⟩ := requests_append p lt
  rw [et, List.length_append] at lo
  change (requests p (j+1)).length + tail.length ≤ s at lo
  omega

def chooseLayer [DecidableEq A] (hh : 0 < h) (ok : d ≤ h) (L : Fin d → List A)
    (x : A) : Fin h :=
  match (List.finRange d).find? (fun j ↦ decide (x ∈ L j)) with
  | none => ⟨0,hh⟩
  | some j => ⟨j.val + (h-d), by omega⟩

theorem chooseLayer_at [DecidableEq A] (hh : 0 < h) (ok : d ≤ h) {L : Fin d → List A}
    (separate : ∀ j k x, x ∈ L j → x ∈ L k → j = k)
    {j : Fin d} {x : A} (atX : x ∈ L j) :
    chooseLayer hh ok L x = ⟨j.val+(h-d),by omega⟩ := by
  unfold chooseLayer
  cases hit : (List.finRange d).find? (fun j ↦ decide (x ∈ L j)) with
  | none => exact ((List.find?_eq_none.mp hit) j (List.mem_finRange _) (by simpa)).elim
  | some k =>
    have holds := List.find?_some hit
    have eq := separate k j x (by simpa using holds) atX
    subst k
    rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
