import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.Defs
import Gln.GaussianModel.Foundations.Classes.Transport

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {L L' L'' : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

structure OpRing (L : Lin) where
  Mem {ι κ : Type} [Finite ι] [Finite κ] : L.Map ι κ → Prop
  ofMat {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) : Mem (.ofMat f)
  comp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {b : L.Map κ μ} {a : L.Map ι κ} : Mem b → Mem a → Mem (b.comp a)
  pair {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a : L.Map ι κ} {b : L.Map ι μ} : Mem a → Mem b → Mem (a.pair b)

namespace OpRing

def inter (P Q : OpRing L) : OpRing L :=
  ⟨fun a => P.Mem a ∧ Q.Mem a, fun f => ⟨P.ofMat f, Q.ofMat f⟩, fun h k => ⟨P.comp h.1 k.1, Q.comp h.2 k.2⟩, fun h k => ⟨P.pair h.1 k.1, Q.pair h.2 k.2⟩⟩

def ofClass (P : Class L) : OpRing L := ⟨P.HasMap, .ofMat, .comp, .pair⟩

protected def id (P : OpRing L) : OpHom L L where
  Rel a b := P.Mem a ∧ a = b
  unique h k := h.2.symm.trans k.2
  ofMat f := ⟨P.ofMat f, rfl⟩
  comp h k := ⟨P.comp h.1 k.1, by rw [h.2, k.2]⟩
  pair h k := ⟨P.pair h.1 k.1, by rw [h.2, k.2]⟩

end OpRing

theorem graph_pair (a : L.Map ι κ) (b : L.Map ι μ) :
    (a.pair b).graph = a.graph.comap (.pull (Sum.map id .inl)) ⊓ b.graph.comap (.pull (Sum.map id .inr)) := by
  ext; simp [Lin.Map.mem_graph, funext_iff]

namespace OpHom
variable (φ : OpHom L L')

def trans (ψ : OpHom L' L'') : OpHom L L'' where
  Rel a c := ∃ b, φ.Rel a b ∧ ψ.Rel b c
  unique := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ψ.unique k (φ.unique h' h ▸ k')
  ofMat f := ⟨_, φ.ofMat f, ψ.ofMat f⟩
  comp := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, φ.comp h h', ψ.comp k k'⟩
  pair := fun ⟨_, h, k⟩ ⟨_, h', k'⟩ => ⟨_, φ.pair h h', ψ.pair k k'⟩

def domain : OpRing L :=
  ⟨fun a => ∃ b, φ.Rel a b, fun f => ⟨_, φ.ofMat f⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, φ.comp h k⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, φ.pair h k⟩⟩

def range : OpRing L' :=
  ⟨fun b => ∃ a, φ.Rel a b, fun f => ⟨_, φ.ofMat f⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, φ.comp h k⟩, fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, φ.pair h k⟩⟩

def ofLax [Ranked L'] (x : Lax L L') (P : OpRing L) (r : ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ}, P.Mem a → rk (x a.graph) = Nat.card ι) :
    OpHom L L' :=
  have pair {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {a : L.Map ι κ} {b : L.Map ι μ} {a' : L'.Map ι κ} {b' : L'.Map ι μ} (p : P.Mem a) (q : P.Mem b)
      (e : x a.graph = a'.graph) (h : ∀ v ∈ x (a.pair b).graph, (a' fun i => v (.inl i)) = (fun k => v (.inr (.inl k))) →
        (b' fun i => v (.inl i)) = fun k => v (.inr (.inr k))) : x (a.pair b).graph = (a'.pair b').graph := by
    refine eq_of_le_of_rk_le (fun v m => ?_) (by rw [r (P.pair p q), Lin.Map.rk_graph])
    have k := x.le_comap ((graph_pair a b).le.trans inf_le_left) m
    rw [e] at k; rw [graph_pair]
    exact mem_inf.2 ⟨k, by simpa [Lin.Map.mem_graph] using h v m (by simpa [Lin.Map.mem_graph] using k)⟩
  { Rel a b := P.Mem a ∧ x a.graph = b.graph
    unique h k := Lin.Map.graph_injective (h.2.symm.trans k.2)
    ofMat {_ κ _ _} f := ⟨P.ofMat f, eq_of_le_of_rk_le 
      ((x.le_comap (Y := (⊥ : L.Sub κ)) (f := f.comp .fst - .snd) fun v => by simp [Lin.Map.mem_graph, sub_eq_zero]).trans
        fun v => by simp [Lin.Map.mem_graph, sub_eq_zero]) (by rw [r (P.ofMat f), Lin.Map.rk_graph])⟩
    comp {_ _ _ _ _ _ b a b' a'} h k := by
      have p := P.comp h.1 k.1
      have e := pair (b' := b'.comp a') k.1 p k.2 fun v m e => by
        simpa [h.2, Lin.Map.mem_graph, e] using x.le_comap (f := .snd) (Y := b.graph) (fun v m => by
          simp [graph_pair, Lin.Map.mem_graph] at m ⊢; exact m.1 ▸ m.2) m
      refine ⟨p, (eq_of_le_of_rk_le (fun v m => ?_) (by rw [r p, Lin.Map.rk_graph])).symm⟩
      have := x.le_comap ((graph_pair a (b.comp a)).le.trans inf_le_right)
        (x := Sum.elim (fun i => v (.inl i)) (Sum.elim (a' fun i => v (.inl i)) fun k => v (.inr k))) (by rw [e]; simpa [graph_pair, Lin.Map.mem_graph] using m)
      convert mem_comap.1 this using 1; ext (_ | _) <;> simp
    pair {_ _ _ _ _ _ a b _ _} h k := ⟨P.pair h.1 k.1, pair h.1 k.1 h.2 fun v m _ => by
      simpa [k.2, Lin.Map.mem_graph] using x.le_comap ((graph_pair a b).le.trans inf_le_right) m⟩ }

def ofSpec [Ranked L] [Ranked L'] (x : Spec L L') : OpHom L L' := ofLax x.toLax (.ofClass ⊤) fun _ => by rw [x.rk_eq, Lin.Map.rk_graph]

@[simp] theorem ofSpec_rel [Ranked L] [Ranked L'] {x : Spec L L'} {a : L.Map ι κ} {b} : (ofSpec x).Rel a b ↔ x a.graph = b.graph := and_iff_right trivial

def ofPSpec [Ranked L] [Ranked L'] {P : Class L} (x : PSpec P L') : OpHom L L' :=
  let φ := ofSpec (L := P.lin) ⟨⟨fun X => x (P.incl X), by simp, by simp, fun l => x.le_comap (P.incl_mem _) (P.incl_mem _) l⟩, fun X => x.rk_eq (P.incl_mem X)⟩
  have e {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} {b} (m : P.HasMap a) : φ.Rel (P.retract.onMap a) b ↔ x a.graph = b.graph := by
    rw [ofSpec_rel, PHom.graph_onMap _ m, P.retract_apply m]; rfl
  { Rel a b := P.HasMap a ∧ x a.graph = b.graph
    unique h k := Lin.Map.graph_injective (h.2.symm.trans k.2)
    ofMat f := ⟨.ofMat f, (e (.ofMat f)).1 (by simpa using φ.ofMat f)⟩
    comp h k := ⟨h.1.comp k.1, (e (h.1.comp k.1)).1 (by simpa [h.1, k.1] using φ.comp ((e h.1).2 h.2) ((e k.1).2 k.2))⟩
    pair h k := ⟨h.1.pair k.1, (e (h.1.pair k.1)).1 (by simpa [h.1, k.1] using φ.pair ((e h.1).2 h.2) ((e k.1).2 k.2))⟩ }

def ofHom (x : Hom L L') : OpHom L L' where
  Rel a b := x.onMap a = b
  unique h k := h.symm.trans k
  ofMat := by simp
  comp h k := by simp [h, k]
  pair h k := by simp [h, k]

@[simp] theorem ofHom_rel {x : Hom L L'} {a : L.Map ι κ} {b} : (ofHom x).Rel a b ↔ x.onMap a = b := .rfl

open Classical in
def val (a : L.Map ι κ) : L'.Map ι κ := if h : ∃ b, φ.Rel a b then h.choose else 0

namespace Rel
variable {φ} {a b : L.Map ι κ} {a' b' : L'.Map ι κ}

theorem val_eq (h : φ.Rel a a') : φ.val a = a' := (dite_eq_left ⟨a', h⟩).trans (φ.unique (Exists.choose_spec _) h)

theorem congr (h : φ.Rel a a') (e : ∀ u, a u = b u := by simp) (e' : ∀ u, a' u = b' u := by simp) : φ.Rel b b' := Lin.Map.ext e ▸ Lin.Map.ext e' ▸ h

protected theorem zero : φ.Rel (0 : L.Map ι κ) 0 := (φ.ofMat 0).congr
protected theorem one : φ.Rel (1 : L.Map ι ι) 1 := (φ.ofMat 1).congr
protected theorem add (h : φ.Rel a a') (k : φ.Rel b b') : φ.Rel (a + b) (a' + b') := (φ.comp (φ.ofMat (.fst + .snd)) (φ.pair h k)).congr
protected theorem sub (h : φ.Rel a a') (k : φ.Rel b b') : φ.Rel (a - b) (a' - b') := (φ.comp (φ.ofMat (.fst - .snd)) (φ.pair h k)).congr

protected theorem prod {b : L.Map μ ν} {b'} (h : φ.Rel a a') (k : φ.Rel b b') : φ.Rel (a.prod b) (a'.prod b') :=
  (φ.pair (φ.comp h (φ.ofMat .fst)) (φ.comp k (φ.ofMat .snd))).congr

protected theorem sum {α : Type*} {s : Finset α} {a : α → L.Map ι κ} {a' : α → L'.Map ι κ} (h : ∀ i, φ.Rel (a i) (a' i)) :
    φ.Rel (∑ i ∈ s, a i) (∑ i ∈ s, a' i) := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (h i).add ih

theorem of_rows (h : ∀ k, ∃ (b : L.Map ι Unit) (b' : _), φ.Rel b b' ∧ (∀ u, b u () = a u k) ∧ ∀ u, b' u () = a' u k) : φ.Rel a a' := by
  classical
  have := Fintype.ofFinite κ
  choose b b' r e e' using h
  exact (Rel.sum (s := .univ) fun k => φ.comp (φ.ofMat (.of fun x j => if j = k then x () else 0)) (r k)).congr
    (by simp [funext_iff, e]) (by simp [funext_iff, e'])

protected theorem pi {a : μ → L.Map ι κ} {a' : μ → L'.Map ι κ} (h : ∀ i, φ.Rel (a i) (a' i)) : φ.Rel (.pi a) (.pi a') :=
  of_rows fun p => ⟨_, _, φ.comp (φ.ofMat (.pull fun _ => p.2)) (φ.comp (h p.1) (φ.ofMat (.pull (p.1, ·)))), by simp, by simp⟩

protected theorem right (h : φ.Rel a a') : φ.Rel (a.right μ) (a'.right μ) := .pi fun _ => h
protected theorem left (h : φ.Rel a a') : φ.Rel (a.left μ) (a'.left μ) := φ.comp (φ.ofMat _) (φ.comp h.right (φ.ofMat _))

end Rel
end OpHom

namespace OpRing
variable (P : OpRing L)

protected theorem zero : P.Mem (0 : L.Map ι κ) := (OpHom.Rel.zero (φ := P.id)).1
protected theorem one : P.Mem (1 : L.Map ι ι) := (OpHom.Rel.one (φ := P.id)).1
protected theorem sub {a b : L.Map ι κ} (h : P.Mem a) (k : P.Mem b) : P.Mem (a - b) := (OpHom.Rel.sub (φ := P.id) ⟨h, rfl⟩ ⟨k, rfl⟩).1
protected theorem prod {a : L.Map ι κ} {b : L.Map μ ν} (h : P.Mem a) (k : P.Mem b) : P.Mem (a.prod b) := (OpHom.Rel.prod (φ := P.id) ⟨h, rfl⟩ ⟨k, rfl⟩).1

def expr : Class L :=
  let p {ι : Type} [Finite ι] (X : L.Sub ι) := ∃ (α β : Type) (_ : Finite α) (_ : Finite β) (a : L.Map α ι) (b : L.Map α β), P.Mem a ∧ P.Mem b ∧ a.image b.ker = X
  have key {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y} : p X → p Y → p (X ⊓ comap f Y) := by
    rintro ⟨α, β, _, _, a, b, h, k, rfl⟩ ⟨α', β', _, _, a', b', h', k', rfl⟩
    have m := P.comp h (P.ofMat (.fst : Mat (α ⊕ α') α))
    refine ⟨_, _, _, _, _, _, m, P.pair (P.prod k k') (P.sub (P.comp h' (P.ofMat .snd)) (P.comp (P.ofMat f) m)), ?_⟩
    ext x
    simp only [Lin.Map.mem_image, mem_inf, mem_comap, (Equiv.sumArrowEquivProdArrow α α' L.M).symm.surjective.exists]
    have z {α β : Type} (u : α → L.M) (v : β → L.M) : Sum.elim u v = 0 ↔ u = 0 ∧ v = 0 := by simp [funext_iff]
    simp [Equiv.sumArrowEquivProdArrow, z, sub_eq_zero]; grind
  have top {ι : Type} [Finite ι] : p (⊤ : L.Sub ι) := ⟨ι, ι, _, _, 1, 0, P.one, P.zero, by ext; simp⟩
  ⟨p, top, fun h k => by simpa using key 1 h k,
    fun {_ _ _ _ f _} ⟨_, _, _, _, a, b, h, k, e⟩ => ⟨_, _, _, _, _, b, P.comp (P.ofMat f) h, k, by simp [← e]⟩, fun h => by simpa using key _ top h⟩

theorem graph_mem {a : L.Map ι κ} (h : P.Mem a) : P.expr a.graph := ⟨ι, ι, _, _, _, 0, P.pair P.one h, P.zero, by
  ext v; simp only [Lin.Map.mem_image, Lin.Map.mem_graph]
  exact ⟨by rintro ⟨x, -, rfl⟩; simp, fun e => ⟨fun i => v (.inl i), by simp, by ext (_ | _) <;> simp [e]⟩⟩⟩

theorem expr_le {Q : Class L} (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ}, P.Mem a → Q.HasMap a) : P.expr ≤ Q :=
  fun _ _ _ ⟨_, _, _, _, _, _, a, b, e⟩ => e ▸ (h a).image ((h b).preimage Q.bot)

end OpRing
end RankTwoForms
