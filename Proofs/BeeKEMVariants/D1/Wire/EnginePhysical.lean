module

public import Proofs.BeeKEMVariants.D1.Wire.EngineStream

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open Birth Heap D1Path

variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} {e : ℕ → Fin Q}

def direct (x : ℕ × Node (Ref Q)) : Job Q :=
  match x.2 with
  | .fork _ l r => (x.1,label l,label r)
  | .leaf r => (x.1,r,r)

def collect : List (ℕ × Node (Ref Q)) → Codec.Meter (List (Job Q))
  | [] => ⟨[],1⟩
  | x::xs =>
    let r := collect xs
    ⟨direct x :: r.val,r.ticks+16⟩

def capture (now : Fin Q) (out : D1Path.Output (Ref Q)) : Codec.Meter (Input Q) :=
  let r := collect out.writes
  ⟨⟨now,label out.root,r.val⟩,r.ticks+7⟩

theorem collect_spec (xs : List (ℕ × Node (Ref Q))) :
    (collect xs).val = xs.map direct ∧ (collect xs).ticks = 16*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [collect,ih.1,ih.2,List.map_cons,List.length_cons, Nat.mul_add]
    exact ⟨trivial,trivial⟩

theorem canonical {o : D1Path.Output α} {t : Layout α} {nm : ℕ → α} {d : Finset ℕ}
    (h : Correct o t nm d) :
    o.writes = (d.sort (· ≥ ·)).map (fun i ↦ (i,t i)) := by
  rw [h.sorted,D1Path.Output.ids,List.map_map]
  conv_lhs => rw [← List.map_id o.writes]
  apply List.map_congr_left
  rintro ⟨i,y⟩ mem
  exact Prod.ext rfl (h.stored _ _ mem).1

theorem label_locate (φ : α → β) (x : Node α) : label (rename φ x) = φ (label x) := by
  cases x <;> rfl

theorem direct_locate (flags : Fin Q → Bool) (e : ℕ → Fin Q)
    (i : ℕ) (x : Node (Symbol Q M)) :
    direct (i,rename (locate flags e) x) = jobAt flags e (instruction (i,x)) := by
  cases x with
  | leaf => rfl
  | fork =>
    simp [direct,instruction,jobAt,branch,rename,label_locate,show 2*i % 2 = 0 by omega]

def localTree (flags : Fin Q → Bool) (e : ℕ → Fin Q) (v : Version Q M) :=
  rename (locate flags e) ∘ v.nodes

def fresh (M : ℕ) (now : Fin Q) (i : ℕ) : Ref Q := (now,M-i)

theorem capture_eq (tr : Trace Q M α β γ A) (pub : tr.Posted q a)
    {out : D1Path.Output (Ref Q)} {nm : ℕ → Ref Q}
    (ok : Correct out (localTree tr.flags e (tr.frame q)) nm (tr.frame q).dirty) :
    let p := capture (e (tr.idx q).state.hist.rank) out
    p.val = here tr q a e ∧ p.ticks = 16*(tr.frame q).dirty.card+8 := by
  have spec := (D1Reset.OnTrace.actual tr a.author pub).output
  dsimp only [capture,here,interpret,D1Reset.Frame.commands]
  rw [(collect_spec _).1,(collect_spec _).2,ok.size,ok.count,ok.root,spec.root,canonical ok,
    canonical spec,localTree,Function.comp_apply,label_locate]
  simp only [List.map_map,Function.comp_def,direct_locate]
  exact ⟨trivial,trivial⟩

end BeeKEMVariants.Dynamic.D1Wire.Engine
