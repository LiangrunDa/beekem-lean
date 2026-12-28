module

public import Proofs.BeeKEMVariants.D1.Machine.PoolEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Pool

variable {U V : Type} {s : State U V} {n i j : ℕ} {x y : U} {u v : V}

inductive Op (U V R : Type) where
  | done (a : R)
  | reg (next : Header → Op U V R)
  | ref (x : U) (next : Ref → Op U V R)
  | fetch (i : ℕ) (next : Cell U V → Op U V R)
  | header (h : Header) (next : Op U V R)
  | bindAt (x : U) (e : Ref) (next : Op U V R)
  | store (i : ℕ) (c : Cell U V) (next : Op U V R)
  | seq (p q : Op U V R)

variable {R : Type} [DecidableEq U]

structure Result (U V R : Type) where
  state : State U V
  value : R
  reads : ℕ
  writes : ℕ

def Result.rd (a : Result U V R) := {a with reads := a.reads+1}
def Result.wr (a : Result U V R) := {a with writes := a.writes+1}

def run : Op U V R → State U V → Result U V R
  | .done a, s => ⟨s,a,0,0⟩
  | .reg k, s => (run (k s.h) s).rd
  | .ref x k, s => (run (k (s.refs x)) s).rd
  | .fetch i k, s => (run (k (s.node i)) s).rd
  | .header h p, s => (run p {s with h}).wr
  | .bindAt x e p, s => (run p {s with refs := Function.update s.refs x e}).wr
  | .store i c p, s => (run p {s with node := Function.update s.node i c}).wr
  | .seq p q, s =>
    let a := run p s
    let b := run q a.state
    {b with reads := a.reads + b.reads, writes := a.writes + b.writes}

inductive Runs : Op U V R → State U V → State U V → R → ℕ → ℕ → Prop where
  | done {s a r w} : Runs (.done a) s s a r w
  | reg {s t a r w} {k : Header → Op U V R}
      (rest : Runs (k s.h) s t a r w) :
      Runs (.reg k) s t a (r+1) w
  | ref {s t a r w x} {k : Ref → Op U V R}
      (rest : Runs (k (s.refs x)) s t a r w) :
      Runs (.ref x k) s t a (r+1) w
  | fetch {s t a r w i} {k : Cell U V → Op U V R}
      (inside : i < s.h.cap) (rest : Runs (k (s.node i)) s t a r w) :
      Runs (.fetch i k) s t a (r+1) w
  | header {s t a r w h p} (mon : s.h.cap ≤ h.cap) (limit : h.cap ≤ s.h.cap+1)
      (rest : Runs p {s with h} t a r w) :
      Runs (.header h p) s t a r (w+1)
  | bindAt {s t a r w x e p}
      (rest : Runs p {s with refs := Function.update s.refs x e} t a r w) :
      Runs (.bindAt x e p) s t a r (w+1)
  | store {s t a r w i c p}
      (inside : i < s.h.cap)
      (rest : Runs p {s with node := Function.update s.node i c} t a r w) :
      Runs (.store i c p) s t a r (w+1)
  | seq {s t u a b r w d f p q} (fst : Runs p s t a r w) (snd : Runs q t u b d f) :
      Runs (.seq p q) s u b (r+d) (w+f)

theorem Runs.correct {s t : State U V} {r w : ℕ} {a : R} {p : Op U V R}
    (ok : Runs p s t a r w) :
    (run p s).state = t ∧ (run p s).value = a ∧
    (run p s).reads ≤ r ∧ (run p s).writes ≤ w := by
  induction ok with
  | done => exact ⟨rfl,rfl,Nat.zero_le _,Nat.zero_le _⟩
  | seq _ _ h k =>
    simp only [run,h.1]
    exact ⟨k.1,k.2.1,Nat.add_le_add h.2.2.1 k.2.2.1,Nat.add_le_add h.2.2.2 k.2.2.2⟩
  | reg _ h | ref _ h | fetch _ _ h =>
    simp only [run,Result.rd]
    exact ⟨h.1,h.2.1,Nat.succ_le_succ h.2.2.1,h.2.2.2⟩
  | header _ _ _ h | bindAt _ h | store _ _ h =>
    simp only [run,Result.wr]
    exact ⟨h.1,h.2.1,h.2.2.1,Nat.succ_le_succ h.2.2.2⟩

def clearCode : Op U V Unit :=
  .reg fun h ↦ .header ⟨h.epoch+1,0,none,h.cap⟩ (.done ())

def locateCode (x : U) : Op U V (Option ℕ) :=
  .reg fun h ↦ .ref x fun e ↦ .done (e.atEpoch h.epoch)

def readCode (x : U) : Op U V (Option V) :=
  .reg fun h ↦ .ref x fun e ↦
    match e.atEpoch h.epoch with
    | none => .done none
    | some i => .fetch i fun c ↦ .done c.value

def eraseCode (x : U) : Op U V Unit :=
  .reg fun h ↦ .ref x fun e ↦
    match e.atEpoch h.epoch with
    | none => .done ()
    | some i => .header {h with free := some i}
        (.bindAt x ⟨h.epoch,none⟩ (.store i (.hole h.free) (.done ())))

def replaceCode (x : U) (v : V) : Op U V Unit :=
  .reg fun h ↦ .ref x fun e ↦
    match e.atEpoch h.epoch with
    | none => .done ()
    | some i => .store i (.live x v) (.done ())

def addCode (x : U) (v : V) : Op U V Unit :=
  .reg fun h ↦
    let write := fun p : Slot ↦
      Op.header ⟨h.epoch,p.top,p.free,max h.cap p.top⟩
        (.bindAt x ⟨h.epoch,some p.index⟩ (.store p.index (.live x v) (.done ())))
    match h.free with
    | none => write ⟨h.top,h.top+1,none⟩
    | some i => .fetch i fun c ↦ write ⟨i,h.top,c.next⟩

theorem clear_cost (s : State U V) : Runs clearCode s (reset s) () 1 1 :=
  .reg (.header le_rfl (Nat.le_succ _) .done)

theorem locate_cost (s : State U V) (x : U) : Runs (locateCode x) s s (locate s x) 2 0 :=
  .reg (.ref .done)

theorem read_cost (ok : Valid s n) (x : U) : Runs (readCode x) s s (read s x) 3 0 := by
  apply Runs.reg
  apply Runs.ref
  unfold read locate
  cases h : (s.refs x).atEpoch s.h.epoch with
  | none => exact .done
  | some i => exact .fetch ((ok.live x i h).1.trans_le ok.capacity) .done

theorem erase_cost (ok : Valid s n) (x : U) :
    Runs (eraseCode x) s (erase s x) () 2 3 := by
  apply Runs.reg
  apply Runs.ref
  unfold erase locate
  cases h : (s.refs x).atEpoch s.h.epoch with
  | none => exact .done
  | some i =>
    exact .header le_rfl (Nat.le_succ _)
      (.bindAt (.store ((ok.live x i h).1.trans_le ok.capacity) .done))

theorem replace_cost (ok : Valid s n) (x : U) (v : V) :
    Runs (replaceCode x v) s (replace s x v) () 2 1 := by
  apply Runs.reg
  apply Runs.ref
  unfold replace locate
  cases h : (s.refs x).atEpoch s.h.epoch with
  | none => exact .done
  | some i => exact .store ((ok.live x i h).1.trans_le ok.capacity) .done

theorem add_cost (ok : Valid s n) (x : U) (v : V) :
    Runs (addCode x v) s (add s x v) () 2 3 := by
  apply Runs.reg
  unfold add pick
  have cap := ok.capacity
  cases h : s.h.free with
  | none =>
    apply Runs.header (le_max_left _ _)
    · exact max_le (Nat.le_succ _) (Nat.succ_le_succ cap)
    · exact .bindAt (.store ((Nat.lt_succ_self _).trans_le (le_max_right _ _)) .done)
  | some i =>
    have hi := ok.free_bounded h
    apply Runs.fetch (hi.trans_le cap)
    apply Runs.header (le_max_left _ _)
    · exact max_le (Nat.le_succ _) (cap.trans (Nat.le_succ _))
    · exact .bindAt (.store (hi.trans_le (le_max_right _ _)) .done)

end BeeKEMVariants.Dynamic.D1Pool
