module

public import Mathlib.Data.List.GetD
public import Proofs.BeeKEMVariants.D1.Simulation.EndpointPort
public import Proofs.BeeKEM.PPT.Frontier.Agreement
public import Proofs.BeeKEM.PPT.Frontier.MaskBits

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Fields (readBit readBit_ofFn bitTab bitTab_value allBelow allBelow_iff)

abbrev Link := Bool × ℕ
abbrev Edges := List (Link × Link)
abbrev Rows := List Word

def linkEncoding := encProd encBool encUnary
def edgeEncoding := encProd linkEncoding linkEncoding
def edgesEncoding := encList edgeEncoding
def rowsEncoding := encList encBits

def empty : Link := (false,0)

def edge (es : Edges) (b : ℕ) (r : Bool) : Link :=
  let row := es.getD b (empty,empty)
  if r then row.2 else row.1

def gatherBit (ws : Rows) (e : Link) (q : ℕ) : Bool :=
  if e.1 then readBit (ws.getD (e.2-1) []) q else decide (e.2 = q+1)

def combine (B : ℕ) (es : Edges) (ws : Rows) (b : ℕ) : Word :=
  bitTab B fun q ↦
    gatherBit ws (edge es b false) q || gatherBit ws (edge es b true) q

def step (cfg : ℕ × Edges) (ws : Rows) (b : ℕ) : Rows :=
  ws ++ [combine cfg.1 cfg.2 ws b]

def build (B : ℕ) (es : Edges) (n : ℕ) : Rows :=
  (List.range n).foldl (step (B,es)) []

def dependencies (B : ℕ) (es : Edges) (b : ℕ) : Word := (build B es B).getD b []

def mask {B : ℕ} (s : Finset (Fin B)) : Word := List.ofFn fun q ↦ decide (q ∈ s)

def disjoint (B : ℕ) (u v : Word) : Bool :=
  allBelow B fun i ↦ !(readBit u i && readBit v i)

theorem build_succ (B : ℕ) (es : Edges) (n : ℕ) :
    build B es (n+1) = build B es n ++ [combine B es (build B es n) n] := by
  simp only [build,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,step]

theorem build_length (B : ℕ) (es : Edges) (n : ℕ) : (build B es n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build_succ,List.length_append,ih]; rfl

theorem build_get (B : ℕ) (es : Edges) (n b : ℕ) :
    (build B es (n+1)).getD b [] =
      if b = n then combine B es (build B es n) n else (build B es n).getD b [] := by
  by_cases eq : b = n
  · subst b
    rw [build_succ,List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [build_length]),
      build_length,Nat.sub_self,ite_eq_left rfl]
    rfl
  rw [ite_eq_right eq]
  by_cases before : b < n
  · rw [build_succ,List.getD_append _ _ _ _ (by rwa [build_length])]
  rw [List.getD_eq_default _ _ (by rw [build_length]; omega),
    List.getD_eq_default _ _ (by rw [build_length]; omega)]

section Semantics

variable {B : ℕ} {α : Type} (T : Replay.Tree B α) (d : Env B α)

def edges : Edges := List.ofFn fun i ↦
  (Loop.link (T.edge false i d),Loop.link (T.edge true i d))

theorem edge_eq (b : Fin B) (r : Bool) :
    edge (edges T d) b.val r = Loop.link (T.edge r b d) := by
  rw [edge,edges,List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  cases r <;> rfl

theorem mask_at (s : Finset (Fin B)) (q : Fin B) :
    readBit (mask s) q.val = decide (q ∈ s) :=
  readBit_ofFn _ _

theorem disjoint_iff (s t : Finset (Fin B)) :
    disjoint B (mask s) (mask t) = true ↔ Disjoint s t := by
  rw [disjoint,allBelow_iff,Finset.disjoint_left]
  simp only [mask_at,Bool.not_eq_true',← Bool.not_eq_true, Bool.and_eq_true,decide_eq_true_eq,
    not_and]

theorem gather_eq {ws : Rows} {s : Sets B}
    (ok : ∀ b q : Fin B, readBit (ws.getD b.val []) q.val = decide (q ∈ s b))
    (e : Child B) (q : Fin B) :
    gatherBit ws (Loop.link e) q.val = decide (q ∈ gather s e) := by
  cases e with
  | skip => simp [gatherBit,Loop.link,gather]
  | leaf b => simp [gatherBit,Loop.link,gather,Fin.val_inj,eq_comm]
  | fork b =>
    simp only [gatherBit,Loop.link,↓reduceIte,Nat.add_sub_cancel,gather]
    exact ok b q

theorem build_eq (n : ℕ) (hn : n ≤ B) (b q : Fin B) :
    readBit ((build B (edges T d) n).getD b.val []) q.val =
      decide (q ∈ Controller.table T d n b) := by
  induction n generalizing b q with
  | zero => simp [Controller.table,build,readBit,List.getD_eq_getElem?_getD]
  | succ n ih =>
    let i : Fin B := ⟨n,hn⟩
    rw [build_get,Controller.table]
    simp only [show n < B from hn,↓reduceDIte]
    by_cases eq : b = i
    · subst b
      rw [ite_eq_left rfl,Function.update_self]
      rw [combine,bitTab_value (v:=fun j : Fin B ↦
        gatherBit (build B (edges T d) n) (edge (edges T d) n false) j.val ||
        gatherBit (build B (edges T d) n) (edge (edges T d) n true) j.val)
        (fun _ ↦ rfl),readBit_ofFn]
      have row := ih (Nat.le_of_succ_le hn)
      rw [Bool.eq_iff_iff]
      simp only [show edge (edges T d) n false = _ from edge_eq T d i false,
        show edge (edges T d) n true = _ from edge_eq T d i true,gather_eq row,
        Bool.or_eq_true,decide_eq_true_eq,Finset.mem_union]
      rfl
    have ne : b.val ≠ n := fun h ↦ eq (Fin.ext h)
    rw [ite_eq_right ne,Function.update_of_ne eq]
    exact ih (Nat.le_of_succ_le hn) b q

theorem dependencies_eq (b q : Fin B) :
    readBit (dependencies B (edges T d) b.val) q.val = decide (q ∈ deps T d b) :=
  build_eq T d B le_rfl b q

theorem separated_iff (b : Fin B) (s : Finset (Fin B)) :
    disjoint B (dependencies B (edges T d) b.val) (mask s) = true ↔
      Disjoint (deps T d b) s := by
  rw [← disjoint_iff,disjoint,disjoint,allBelow_iff,allBelow_iff]
  simp only [dependencies_eq,mask_at]

end Semantics

end BeeKEMVariants.Dynamic.Embedding.Sensor
