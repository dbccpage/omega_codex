import Gln.GaussianModel.TensorProducts.LocalCalculus.LinearAlgebra
import Gln.GaussianModel.AllRanks.Limit.BoundedSums

noncomputable section
namespace GaussianTensorProducts.Calculus
open Grand.Limit Finset Filter

abbrev Pred (ι M : Type) := ∀ ⦃κ : Type⦄, (κ → ι) → (κ → M) → Prop

variable {ι κ M N L : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup L] {R : ι → ℝ}

def Stable (B : Pred ι M) : Prop := ∀ ⦃κ μ : Type⦄ ⦃e : κ → ι⦄ ⦃y⦄ (g : μ → κ), B e y → B (fun k => e (g k)) fun k => y (g k)

structure Closed (R : ι → ℝ) (B : Pred ι M) : Prop where
  add {κ : Type} {e : κ → ι} {x y} : B e x → B e y → B e fun k => x k + y k
  sum {κ : Type} {e : κ → ι} {A : κ → Type} {s : ∀ k, Finset (A k)} (y : ∀ k, A k → M) : Bounded (fun k => R (e k)) (fun k => (#(s k) : ℝ)) →
    B (fun x : Σ k, s k => e x.1) (fun x => y x.1 x.2) → B e fun k => ∑ a ∈ s k, y k a

def Hull (R : ι → ℝ) (B : Pred ι M) : Pred ι M := fun _ e y => ∀ C : Pred ι M, Closed R C → (∀ ⦃κ⦄ (e : κ → ι) y, B e y → C e y) → C e y

variable {B : Pred ι M} {C : Pred ι N} {D : Pred ι L} {e : κ → ι} {x y : κ → M}

theorem Closed.comap (h : Closed R C) (f : ι → M →+ N) : Closed R fun _ e y => C e fun k => f (e k) (y k) :=
  ⟨fun a b => by simpa using h.add a b, fun {_ e _ _} y b a => by simpa using h.sum (fun k a => f (e k) (y k a)) b a⟩

theorem Closed.anchor (h : Closed R B) (a : κ → ι) : Closed (fun k => R (a k)) fun _ e => B fun k => a (e k) := ⟨h.add, fun y b c => h.sum y b c⟩

theorem Closed.ite (h : Closed R B) (st : Stable B) (q : κ → Prop) (a : B (fun k : {k // q k} => e k) (y ·)) (b : B (fun k : {k // ¬q k} => e k) (y ·)) : B e y := by
  classical
  have key (q : κ → Prop) (a : B (fun k : {k // q k} => e k) (y ·)) := h.sum (e := e) (s := fun k => {_u : Unit | q k}) (fun k _ => y k)
    (.of_le_const 1 fun k => by by_cases q k <;> simp [*]) (st (fun x : Σ k, ({_u : Unit | q k} : Finset _) => ⟨x.1, (mem_filter.1 x.2.2).2⟩) a)
  convert h.add (key _ a) (key _ b) using 2 with k
  by_cases q k <;> simp [*]

namespace Hull
theorem base (h : B e y) : Hull R B e y := fun _ _ l => l _ _ h
theorem closed : Closed R (Hull R B) := ⟨fun a b C c l => c.add (a C c l) (b C c l), fun y b a C c l => c.sum y b (a C c l)⟩
theorem congr (h : Hull R B e x) (k : ∀ k, x k = y k) : Hull R B e y := funext k ▸ h

theorem stable (st : Stable B) : Stable (Hull R B) := fun _ _ _ _ g h =>
  h (fun κ e y => ∀ {μ : Type} (g : μ → κ), Hull R B (fun k => e (g k)) fun k => y (g k))
    ⟨fun a b _ g => closed.add (a g) (b g), fun {_ _ _ s} y b a _ g => closed.sum (fun k => y (g k)) (b.comp g) (a fun x : Σ k, s (g k) => ⟨g x.1, x.2⟩)⟩
    (fun _ _ _ b _ g => base (st g b)) g

theorem anchor {μ : Type} {a : κ → ι} {g : μ → κ} {y : μ → M} (h : Hull (fun k => R (a k)) (fun _ e => B fun k => a (e k)) g y) : Hull R B (fun k => a (g k)) y :=
  h _ (closed.anchor a) fun _ _ _ b => base b

theorem mul {z : κ → N} (a : Hull R B e x) (b : Hull R C e z) (f : M →+ N →+ L) (sb : Stable B) (sc : Stable C)
    (l : ∀ ⦃κ⦄ (e : κ → ι) x z, B e x → C e z → D e fun k => f (x k) (z k)) : Hull R D e fun k => f (x k) (z k) := by
  refine a (fun _ e x => ∀ z, Hull R C e z → Hull R D e fun k => f (x k) (z k)) ⟨fun a b z c => (closed.add (a z c) (b z c)).congr (by simp), fun y b a z c =>
    (closed.sum (fun k a => f (y k a) (z k)) b (a _ (stable sc Sigma.fst c))).congr (by simp)⟩ (fun _ e x a z b => ?_) z b
  exact b (fun _ e z => ∀ x, B e x → Hull R D e fun k => f (x k) (z k)) ⟨fun a b x c => (closed.add (a x c) (b x c)).congr (by simp), fun y b a x c =>
    (closed.sum (fun k a => f (x k) (y k a)) b (a _ (sb Sigma.fst c))).congr (by simp)⟩ (fun _ e z b x a => base (l e x z a b)) x a
end Hull

def Fibres (R : ι → ℝ) (e : κ → ι) : Prop := ∃ s : ι → Finset κ, Bounded R (fun i => (#(s i) : ℝ)) ∧ ∀ i k, k ∈ s i ↔ e k = i

theorem Fibres.id : Fibres R fun i => i := ⟨({·}), .of_le_const 1 (by simp), by simp⟩

theorem Fibres.sigma {A : κ → Type} {t : ∀ k, Finset (A k)} (h : Fibres R e) (b : Bounded (fun k => R (e k)) fun k => (#(t k) : ℝ)) :
    Fibres R fun x : Σ k, t k => e x.1 := by
  obtain ⟨s, c, m⟩ := h
  obtain ⟨Q, q, -, l⟩ := Bounded.exists_uniform e b
  refine ⟨fun i => (s i).sigma fun _ => univ, (c.mul q).of_nonneg (fun _ => by positivity) fun i => ?_, by simp [m]⟩
  simpa using sum_le_card_nsmul (s i) (fun k => (#(t k) : ℝ)) (Q i) fun k h => by simpa [(m i k).1 h] using l k

theorem Closed.eventually {X : Type} {F : Filter X} {B : X → Pred ι M} (h : ∀ r, Closed R (B r)) : Closed R fun _ e y => Fibres R e → ∀ᶠ r in F, B r e y :=
  ⟨fun a b f => ((a f).and (b f)).mono fun r k => (h r).add k.1 k.2, fun y b a f => (a (f.sigma b)).mono fun r => (h r).sum y b⟩

variable [Module ℂ M] [Module ℂ N]

structure Choice (R : ι → ℝ) (K : ι → Submodule ℂ M) (B : Pred ι (M × N)) where
  stock : ι → Finset (M × N)
  card : Bounded R fun i => (#(stock i) : ℝ)
  mem : B (fun x : Σ i, stock i => x.1) (·.2)
  coord : ι → M × N → M →ₗ[ℂ] ℂ
  kills (i l) : ∀ v ∈ K i, coord i l v = 0
  le (i l) : ∀ v ∈ stock i, ‖coord i l v.1‖ ≤ 1
  eq (i) : ∀ v ∈ stock i, ∑ l ∈ stock i, coord i l v.1 • l.1 - v.1 ∈ K i

variable {K : ι → Submodule ℂ M} {B : Pred ι (M × N)}

def Choice.map (r : Choice R K B) (i : ι) : M →ₗ[ℂ] N := ∑ l ∈ r.stock i, (r.coord i l).smulRight l.2

theorem Choice.map_apply (r : Choice R K B) (i v) : r.map i v = ∑ l ∈ r.stock i, r.coord i l v • l.2 := by simp [map]
theorem Choice.map_eq_zero (r : Choice R K B) {i v} (h : v ∈ K i) : r.map i v = 0 := by simp [map_apply, r.kills i _ v h]

instance : Preorder (Choice R K B) := .lift Choice.stock

variable (K) in
theorem exists_choice {s : ι → Finset (M × N)} (b : Bounded R fun i => (#(s i) : ℝ)) (m : B (fun x : Σ i, s i => x.1) (·.2)) : ∃ r : Choice R K B, r.stock = s := by
  classical
  choose c le eq using fun i => exists_coords fun v : s i => (K i).mkQ v.1.1
  refine ⟨⟨s, b, m, fun i l => if h : l ∈ s i then c i ⟨l, h⟩ ∘ₗ (K i).mkQ else 0, fun i l v h => ?_, fun i l v h => ?_, fun i v h => ?_⟩, rfl⟩
  · split_ifs <;> simp [(Submodule.Quotient.mk_eq_zero _).2 h]
  · split_ifs; exacts [le i _ ⟨v, h⟩, by simp]
  rw [← Submodule.Quotient.eq, ← sum_coe_sort, ← Submodule.mkQ_apply, map_sum]
  simpa using eq i ⟨v, h⟩

variable (cl : Closed R B) (st : Stable B)
include cl st

theorem exists_larger (r : Choice R K B) {s : ι → Finset (M × N)} (b : Bounded R fun i => (#(s i) : ℝ)) (m : B (fun x : Σ i, s i => x.1) (·.2)) :
    ∃ r' ≥ r, s ≤ r'.stock := by
  classical
  obtain ⟨r', e⟩ := exists_choice K (B := B) (s := fun i => r.stock i ∪ s i) ((r.card.add b).of_nonneg (fun _ => by positivity) fun i => mod_cast card_union_le ..)
    (let q (x : Σ i, (r.stock i ∪ s i :)) := x.2.1 ∈ r.stock x.1
    cl.ite st q (st (fun x : Subtype q => ⟨x.1.1, x.1.2.1, x.2⟩) r.mem) (st (fun x : {x // ¬q x} => ⟨x.1.1, x.1.2.1, (mem_union.1 x.1.2.2).resolve_left x.2⟩) m))
  exact ⟨r', show r.stock ≤ r'.stock from e ▸ fun _ => subset_union_left, e ▸ fun _ => subset_union_right⟩

theorem neBot_choice (z : B (fun i => i) 0) : (atTop : Filter (Choice R K B)).NeBot := by
  obtain ⟨r, -⟩ := exists_choice K (R := R) (B := B) (s := fun _ => ∅) (.const _) (by convert st Sigma.fst z with x; exact (notMem_empty _ x.2.2).elim)
  exact atTop_neBot_iff.2 ⟨⟨r⟩, ⟨fun a b => exists_larger cl st a b.card b.mem⟩⟩

omit cl in
theorem eventually_mem {y : κ → M × N} (f : Fibres R e) (h : B e y) : ∀ᶠ r : Choice R K B in atTop, ∀ k, y k ∈ r.stock (e k) := by
  classical
  obtain ⟨s, b, m⟩ := f
  choose g a c using fun x : Σ i, (s i).image y => mem_image.1 x.2.2
  obtain ⟨r, eq⟩ := exists_choice K (B := B) (s := fun i => (s i).image y) (b.of_nonneg (fun _ => by positivity) fun _ => mod_cast card_image_le)
    (by simpa only [c, fun x => (m _ _).1 (a x)] using st g h)
  exact (eventually_ge_atTop r).mono fun r' l k => l (e k) (eq ▸ mem_image_of_mem y ((m _ _).2 rfl))

theorem eventually_map {v : κ → M} {w : κ → N} (smul : ∀ ⦃κ⦄ (e : κ → ι) y (c : κ → ℂ), (∀ k, ‖c k‖ ≤ 1) → B e y → B e fun k => c k • y k)
    (congr : ∀ (y : κ → M × N), B e y → (∀ k, (y k).1 - v k ∈ K (e k)) → B e fun k => (v k, (y k).2)) (f : Fibres R e) (h : B e fun k => (v k, w k)) :
    ∀ᶠ r : Choice R K B in atTop, B e fun k => (v k, r.map (e k) (v k)) := by
  filter_upwards [eventually_mem st f h] with r m
  have := congr _ (cl.sum (e := e) (s := fun k => r.stock (e k)) (fun k l => r.coord (e k) l (v k) • l) (r.card.comp e)
    (smul _ _ _ (fun x => r.le _ _ _ (m x.1)) (st (fun x : Σ k, r.stock (e k) => ⟨e x.1, x.2⟩) r.mem))) fun k => by simpa [Prod.fst_sum] using r.eq _ _ (m k)
  simpa [Choice.map_apply, Prod.snd_sum] using this

end GaussianTensorProducts.Calculus
