module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseHot
public import Proofs.BeeKEMVariants.D1.Paths.ResetCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse.Address
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage D1Reset

variable {K L : Type} {Q M i : ℕ} {q : Fin Q} {f : Fin Q → Bool} {e : ℕ → Fin Q}
  {x : Fin M} {xs : List ℕ} {reader : Reader M K} {reader' : Reader M L}

def list (e : ℕ → Fin Q) (xs : List ℕ) := xs.map (fun j ↦ (e j).val)

theorem rebuild_rename (born : lookup f i = some q) (zero : (e 0).val = 0)
    (xs : List ℕ) :
    rename (symbol f e) ∘ (layout q M xs).nodes = (layout (e i) M (list e xs)).nodes := by
  dsimp only [layout,Roster.rebuild,list]
  rw [rename_build,names_eq born,List.length_map]
  congr 1
  funext k
  dsimp only [Roster.base,Function.comp_apply,rename]
  rw [List.length_map,List.getElem?_map]
  cases xs[k-xs.length]? with
  | none =>
    change Node.leaf (tag Q M (e 0).val) = Node.leaf (tag Q M 0)
    rw [zero]
  | some => rfl

theorem seat_rename (same : ∀ j ∈ xs, (reader' (e j).val).1 = (reader j).1)
    (x : Fin M) (k : ℕ) (acc acc' : List (Node (Symbol Q M))) :
    query Row.owner Row.slot x (prepare (tag Q M) reader' k (list e xs) acc').rows =
      query Row.owner Row.slot x (prepare (tag Q M) reader k xs acc).rows := by
  induction xs generalizing k acc acc' with
  | nil => rfl
  | cons j js ih =>
    have tail := ih (fun a ha ↦ same a (List.mem_cons_of_mem _ ha)) (k+1)
      (.leaf (tag Q M j)::acc) (.leaf (tag Q M (e j).val)::acc')
    simp only [list] at tail
    simp only [list,List.map_cons,prepare,query,row,same j List.mem_cons_self,tail]

def resetHeader (id : Fin Q) (x : Fin M) (rd : Reader M K) (ids : List ℕ) :
    D1Reset.Header Q M :=
  let z := make id rd ids
  ⟨z.size,z.work.out,(z.seat x).value⟩

theorem reset_ok (born : lookup f i = some q) (zero : (e 0).val = 0)
    (same : ∀ j ∈ xs, (reader' (e j).val).1 = (reader j).1) (x : Fin M) :
    let h := resetHeader q x reader xs
    let h' := resetHeader (e i) x reader' (list e xs)
    Same f e h h' ∧ h'.size = h.size ∧
      (make (e i) reader' (list e xs)).steps x ≤ 2+12*xs.length := by
  have old := make_spec q reader xs
  have new := make_spec (e i) reader' (list e xs)
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · dsimp only [resetHeader]
    rw [old.output.root,new.output.root,← rebuild_rename born zero]
    rfl
  · dsimp only [resetHeader,make,Result.seat]
    have len : (list e xs).length = xs.length := List.length_map _
    rw [len,seat_rename same x xs.length [] []]
  · exact List.length_map _
  simpa only [layout,list,List.length_map] using (new.time x).1

theorem reset_compatible {input : D1Reset.Input M K} (src : input.source = none)
    (headers : ℕ → D1Reset.Header Q M) (q : Fin Q) (i : ℕ)
    (a : Variants.C1.Event (Fin M)) (x : Fin M) (c : Change) :
    D1Reset.receive q i x a headers input c = resetHeader q x input.read input.births := by
  rw [D1Reset.receive,src]
  rfl

end BeeKEMVariants.Dynamic.D1Traverse.Address
