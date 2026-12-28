module

public import Proofs.BeeKEM.Security.CommonPackLabelCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

structure Feature (m q W : Nat) where
  get : Slot q → List (Query (User m)) → Fin W

namespace Feature

variable {α : Type} {m q B W k n : Nat}

def key (m : Nat) (w : Fin W) : List (Query (User m)) := [.create 0 w.val]

def unpack (W : Nat) : List (Query (User m)) → Option (Fin W)
  | [.create _ d] => if h : d < W then some ⟨d,h⟩ else none
  | _ => none

theorem unpack_key (m : Nat) (w : Fin W) : unpack W (key m w) = some w := by
  simp [key,unpack,w.isLt]

variable (F : Feature m q W)

def cut : Slice m q := fun s xs ↦ key m (F.get s (throughRow s xs))

theorem causal : Causal F.cut := fun s _ _ eq ↦ congrArg (fun ys ↦ key m (F.get s ys)) eq

def book (m q B W : Nat) : Labeling.Words m q B W := fun _ _ ↦ key m

def data (trace : α → Transcript (User m)) (group : α → Fin B) (use : Access m) :
    Labeling α m q B := ⟨trace,group,F.cut,use⟩

theorem listed (trace : α → Transcript (User m)) (group : α → Fin B) (use : Access m) :
    (F.data trace group use).Listed (book m q B W) := by
  intro i s xs bit
  obtain ⟨a,_,rfl,_⟩ := (Labeling.demand_iff _ _ _ _).mp bit
  exact ⟨F.get s (throughRow s (trace a).log),rfl⟩

structure Table (m q B W : Nat) where
  initial : Vector (Vector Bool (m+1)) B
  bits : Vector (Vector (Vector Bool W) (q+1)) B

def Table.online (T : Table m q B W) (F : Feature m q W) : Online m q B where
  initial i u := T.initial[i.val][u.val]
  read i s xs := T.bits[i.val][s.val][(F.get s xs).val]

def tabulate (W : Nat) (D : Online m q B) : Table m q B W where
  initial := Vector.ofFn fun i ↦ Vector.ofFn (D.initial i)
  bits := Vector.ofFn fun i ↦ Vector.ofFn fun s ↦ Vector.ofFn fun w ↦ D.read i s (key m w)

def encode (W : Nat) (initial : Fin B → User m → Bool)
    (read : Fin B → Slot q → Fin W → Bool) : Online m q B where
  initial := initial
  read i s xs := ((unpack W xs).map (read i s)).getD false

theorem encode_row (initial : Fin B → User m → Bool) (read : Fin B → Slot q → Fin W → Bool)
    (i : Fin B) (s : Slot q) (w : Fin W) :
    (encode W initial read).read i s (key m w) = read i s w := by
  simp only [encode,unpack_key,Option.map_some,Option.getD_some]

theorem plan_eq (D : Online m q B) :
    ((tabulate W D).online F).planWith throughRow = D.planWith F.cut := by
  refine congrArg₂ RowPlan.mk ?_ ?_
  · funext i x
    simp only [Table.online,tabulate,Vector.getElem_ofFn,Fin.eta]
  funext i t s
  simp only [Table.online,tabulate,cut,Vector.getElem_ofFn,Fin.eta]

def learn (trace : Fin n → Transcript (User m)) (group : Fin n → Fin B) (use : Access m) :
    Table m q B W :=
  tabulate W (F.data trace group use).train.online

variable {trace : α → Transcript (User m)} {group : α → Fin B} {use : Access m}

theorem learn_iff {f : Fin n → α}
    (rep : (F.data trace group use).Represents f) :
    ((F.data trace group use).sample f).check k = true ↔
      ∀ a, ValidMask use k (trace a)
        ((((F.learn (trace ∘ f) (group ∘ f) use).online F).planWith throughRow).selected
          (group a) (trace a)) := by
  rw [learn,F.plan_eq]
  change _ ↔ (F.data trace group use).Covers ((F.data trace group use).sample f).train.online k
  rw [rep.check,Labeling.train_eq,rep.smallest,← Labeling.clear_iff]
  exact ⟨Labeling.Clear.covers,Labeling.Covers.clear⟩

theorem covers_iff (trace : α → Transcript (User m)) (group : α → Fin B) (use : Access m)
    (k : Nat) :
    (F.data trace group use).LocalChecks k ↔ ∃ T : Table m q B W, ∀ a,
      ValidMask use k (trace a) (((T.online F).planWith throughRow).selected (group a) (trace a)) := by
  rw [← Labeling.compatible_iff]
  constructor
  · rintro ⟨D,ok⟩
    refine ⟨tabulate W D,?_⟩
    rw [F.plan_eq]
    exact ok
  rintro ⟨T,ok⟩
  let D := encode W (T.online F).initial
    (fun i s w ↦ T.bits[i.val][s.val][w.val])
  have eq : D.planWith F.cut = (T.online F).planWith throughRow := by
    refine congrArg₂ RowPlan.mk rfl ?_
    funext i t s
    simp only [D,cut,encode_row]
    rfl
  refine ⟨D,fun a ↦ ?_⟩
  change ValidMask use k (trace a) ((D.planWith F.cut).selected _ _)
  rw [eq]
  exact ok a

end Feature
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
