import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.Foundations.Classes.LinearRelations
import Gln.GaussianModel.Foundations.Classes.Metric

namespace SteinbergRankThree.Separation.Formula
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {L : Lin} {T T' ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

def Gives (F : T → L.Sub ι) (G : T → L.Sub κ) : Prop := ∃ X : L.Sub (ι ⊕ κ), ∀ x, G x = X.relImage (F x)

namespace Gives
variable {F : T → L.Sub ι} {G : T → L.Sub κ} {H : T → L.Sub μ}

theorem trans : Gives F G → Gives G H → Gives F H := fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨Y.relComp X, by simp [h, k]⟩
theorem of_map (f : Mat ι κ) (h : ∀ x, G x = (F x).map f) : Gives F G := ⟨relOfMat f, by simpa⟩
theorem of_comap (f : Mat κ ι) (h : ∀ x, G x = (F x).comap f) : Gives F G := ⟨(relOfMat f).relSymm, by simpa⟩

theorem prod {ν : Type} [Finite ν] {J : T → L.Sub ν} : Gives F G → Gives H J → Gives (fun x => (F x).prod (H x)) fun x => (G x).prod (J x) :=
  fun ⟨X, h⟩ ⟨Y, k⟩ => ⟨X.relProd Y, by simp [h, k]⟩

theorem select (B : κ → T → L.Sub Unit) {e : ι → κ} (h : e.Injective) : Gives (fun x => pi (B · x)) fun x => pi fun i => B (e i) x := by
  refine of_map (.pull fun p => (e p.1, p.2)) fun x => le_antisymm (fun z m => ?_) (map_le_iff.2 fun z m => by simp_all)
  refine mem_map.2 ⟨fun p => e.extend (fun i => z (i, ())) 0 p.1, mem_pi.2 fun k => ?_, by simp [h.extend_apply]⟩
  obtain ⟨i, rfl⟩ | n := em (∃ i, e i = k)
  · simpa [h.extend_apply] using mem_pi.1 m i
  · simp [Function.extend_apply' _ _ _ n]

end Gives

inductive Expr (B : Set (T → L.Sub Unit)) : ℕ → (T → L.Sub Unit) → Prop
  | const (n X) : Expr B n fun _ => X
  | base {f} : f ∈ B → Expr B 1 f
  | rel {n m f g h} : Expr B n f → Expr B m g → (X : L.Sub ((Unit ⊕ Unit) ⊕ Unit)) → (∀ x, h x = X.relImage ((f x).prod (g x))) → Expr B (n + m) h

inductive Made [Sited L] (B : Set (T → L.Sub Unit)) : ℕ → (T → L.Sub Unit) → Prop
  | const (n X) : Made B n fun _ => X
  | base {f} : f ∈ B → Made B 1 f
  | sup {n m f g} : Made B n f → Made B m g → Made B (n + m) fun x => f x ⊔ g x
  | inf {n m f g} : Made B n f → Made B m g → Made B (n + m) fun x => f x ⊓ g x
  | move {n f} (σ) : Made B n f → Made B n fun x => perm σ (f x)

variable {B : Set (T → L.Sub Unit)} {B' : Set (T' → L.Sub Unit)} {n m : ℕ} {f g : T → L.Sub Unit} {δ ε : ℝ}

namespace Expr

theorem sup (h : Expr B n f) (k : Expr B m g) : Expr B (n + m) fun x => f x ⊔ g x := h.rel k (relOfMat (.fst + .snd)) (by simp [← Lin.Sub.sup_eq_map])
theorem inf (h : Expr B n f) (k : Expr B m g) : Expr B (n + m) fun x => f x ⊓ g x := h.rel k (relOfMat (.pair 1 1)).relSymm fun _ => by ext; simp

theorem image (h : Expr B n f) (X : L.Sub (Unit ⊕ Unit)) : Expr B n fun x => X.relImage (f x) :=
  h.rel (.const 0 ⊤) (X.relComp (relOfMat .inl).relSymm) fun _ => by ext; simp

theorem mono (h : Expr B n f) (l : n ≤ m) : Expr B m f := by simpa [l] using h.inf (.const (m - n) ⊤)

theorem comp (h : Expr B n f) (e : T' → T) (k : ∀ b ∈ B, Expr B' 1 fun x => b (e x)) : Expr B' n fun x => f (e x) := by
  induction h with
  | const => exact .const ..
  | base h => exact k _ h
  | rel _ _ X q a b => exact a.rel b X fun _ => q _

theorem gives {β : Type} [Nonempty β] {B : β → T → L.Sub Unit} (h : Expr (.range B) n f) : ∃ b : Fin n → β, Gives (fun x => pi fun j => B (b j) x) f := by
  induction h with
  | const n X => exact ⟨Classical.ofNonempty, (⊤ : L.Sub _).prod X, fun _ => by ext; simpa using fun _ => ⟨0, by simp⟩⟩
  | base h => obtain ⟨b, rfl⟩ := h; exact ⟨fun _ => b, .of_comap (.pull Prod.snd) fun _ => by ext; simp⟩
  | rel _ _ X q a b =>
    obtain ⟨⟨a, h⟩, b, k⟩ := And.intro a b
    refine ⟨Fin.append a b, .trans ?_ ((h.prod k).trans ⟨X, q⟩)⟩
    exact .of_comap (.pull fun p => p.1.addCases (.inl ⟨·, p.2⟩) (.inr ⟨·, p.2⟩)) fun _ => by ext; simp [Fin.forall_fin_add]

theorem dist_le [Ranked L] (h : Expr B n f) {x y} (d : 0 ≤ δ) (k : ∀ b ∈ B, dist (b x) (b y) ≤ δ) : dist (f x) (f y) ≤ n * δ := by
  induction h with
  | const => rw [dist_self]; positivity
  | base h => simpa using k _ h
  | rel _ _ X q a b => grw [q, q, dist_relImage, dist_prod, a, b]; simp [add_mul]

theorem continuous [Ranked L] [TopologicalSpace T] (h : Expr B n f) (k : ∀ b ∈ B, Continuous b) : Continuous f := by
  induction h with
  | const => fun_prop
  | base h => exact k _ h
  | rel _ _ X q a b => rw [funext q]; fun_prop

end Expr

variable [Tensor L]

theorem Made.mono (h : Made B n f) (l : n ≤ m) : Made B m f := by simpa [l] using h.inf (.const (m - n) ⊤)

theorem Made.exists_expr [Complete L] [IsRich L] [Finite T] (h : Made B n f) (e : T → T') (d : 0 ≤ δ)
    (k : ∀ b ∈ B, ∃ b' ∈ B', ∀ x, dist (b' (e x)) (b x) ≤ δ) (p : 0 < ε) : ∃ f', Expr B' n f' ∧ ∀ x, dist (f' (e x)) (f x) ≤ n * δ + ε := by
  induction h generalizing ε with
  | const n X => exact ⟨_, .const n X, fun _ => by rw [dist_self]; positivity⟩
  | base h => obtain ⟨b, m, l⟩ := k _ h; exact ⟨b, .base m, fun x => by push_cast; linarith [l x]⟩
  | sup _ _ a b =>
    obtain ⟨⟨_, a, l⟩, _, b, l'⟩ := And.intro (a (half_pos p)) (b (half_pos p))
    exact ⟨_, a.sup b, fun x => by grw [dist_sup_sup, l, l']; push_cast; linarith⟩
  | inf _ _ a b =>
    obtain ⟨⟨_, a, l⟩, _, b, l'⟩ := And.intro (a (half_pos p)) (b (half_pos p))
    exact ⟨_, a.inf b, fun x => by grw [dist_inf_inf, l, l']; push_cast; linarith⟩
  | move g _ a =>
    obtain ⟨f, a, l⟩ := a (half_pos p)
    obtain ⟨Θ, -, -, -, s⟩ := rich_top.exists_swap_family (X := fun x => f (e x)) (fun _ => auxiliaryOperator_top) g Set.countable_empty (by simp) (half_pos p)
    have t (X : L.Sub Unit) : Θ.relImage X = turn Θ X := by ext; simp [mem_turn, Lin.Sub.Rel, Unique.forall_iff]
    exact ⟨_, a.image Θ, fun x => by grw [dist_triangle _ (perm g (f (e x))), t, s, Emb.dist_eq, l]; linarith⟩

end SteinbergRankThree.Separation.Formula
