import Gln.GaussianModel.Cohomology.Formula.Main
import Gln.GaussianModel.Varieties.Descent.DistributiveSubspaces
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula Slices Filter Topology Matrix
variable {N J J' ι κ : Type} [Ring N] {m : J → Submodule N N} {Λ Λ' : Subring N} {A C X Y : Submodule N N} {f o x y : N}

def solve [Fintype ι] (out : ι → N) (eqs : κ → ι → N) (Y : ι → Submodule N N) : Submodule N N where
  carrier := {x | ∃ v : ι → N, (∀ a, v a ∈ Y a) ∧ (∀ k, v ⬝ᵥ eqs k = 0) ∧ v ⬝ᵥ out = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨v, a, b⟩ ⟨w, c, d⟩ => ⟨v + w, fun i => add_mem (a i) (c i), by simp [b, d]⟩
  smul_mem' := fun r _ ⟨v, a, b⟩ => ⟨r • v, fun i => Submodule.smul_mem _ r (a i), by simp [b]⟩

theorem mem_solve [Fintype ι] {out : ι → N} {eqs : κ → ι → N} {Y} :
    x ∈ solve out eqs Y ↔ ∃ v : ι → N, (∀ a, v a ∈ Y a) ∧ (∀ k, ∑ a, v a * eqs k a = 0) ∧ ∑ a, v a * out a = x := .rfl

inductive Made (m : J → Submodule N N) (Λ : Subring N) : Submodule N N → Prop
  | top : Made m Λ ⊤
  | mark (j) : Made m Λ (m j)
  | solve {ι κ : Type} [Fintype ι] [Fintype κ] (out : ι → N) (eqs : κ → ι → N) {Y} :
    (∀ a, Made m Λ (Y a)) → (∀ a, out a ∈ Λ) → (∀ k a, eqs k a ∈ Λ) → Made m Λ (solve out eqs Y)

namespace Made
theorem congr (h : Made m Λ X) (e : ∀ x, x ∈ X ↔ x ∈ Y) : Made m Λ Y := Submodule.ext e ▸ h

protected theorem img (h : Made m Λ X) (l : f ∈ Λ) : Made m Λ (img X f) :=
  (solve (fun _ : Unit => f) Empty.elim (fun _ => h) (fun _ => l) (by simp)).congr fun x => by simp [mem_solve, (Equiv.funUnique Unit N).exists_congr_left]

theorem pull (h : Made m Λ X) (k : Made m Λ Y) (l : f ∈ Λ) : Made m Λ (X ⊓ pre Y f) :=
  (solve ![1, 0] (fun _ : Unit => ![f, -1]) (Y := ![X, Y]) (by simp [h, k]) (by simp) (by simp [l])).congr fun x => by
    simp [mem_solve, Fin.exists_fin_succ_pi, add_neg_eq_zero]

protected theorem inf (h : Made m Λ X) (k : Made m Λ Y) : Made m Λ (X ⊓ Y) := (h.pull k Λ.one_mem).congr (by simp)
protected theorem pre (h : Made m Λ X) (l : f ∈ Λ) : Made m Λ (pre X f) := by simpa using top.pull h l
protected theorem bot : Made m Λ ⊥ := by simpa using top.img (m := m) Λ.zero_mem

protected theorem sup (h : Made m Λ X) (k : Made m Λ Y) : Made m Λ (X ⊔ Y) :=
  (solve 1 Empty.elim (Y := ![X, Y]) (by simp [h, k]) (by simp) (by simp)).congr fun x => by
    simp [mem_solve, Fin.exists_fin_succ_pi, Submodule.mem_sup, and_assoc]

theorem trans {m' : J' → Submodule N N} (h : Made m Λ X) (k : ∀ j, Made m' Λ' (m j)) (l : Λ ≤ Λ') : Made m' Λ' X := by
  induction h with
  | top => exact top
  | mark j => exact k j
  | solve out eqs _ a b ih => exact solve out eqs ih (fun _ => l (a _)) fun _ _ => l (b ..)

theorem mono (h : Made m Λ X) (l : Λ ≤ Λ') : Made m Λ' X := h.trans mark l

theorem eventually {I : Type} {l : Filter I} {B : I → Subring N} (h : Made m Λ X) (e : ∀ c ∈ Λ, ∀ᶠ i in l, c ∈ B i) : ∀ᶠ i in l, Made m (B i) X := by
  induction h with
  | top => exact .of_forall fun _ => top
  | mark j => exact .of_forall fun _ => mark j
  | solve out eqs _ a b ih =>
    filter_upwards [eventually_all.2 ih, eventually_all.2 fun i => e _ (a i), eventually_all.2 fun k => eventually_all.2 fun i => e _ (b k i)] with i using solve out eqs

theorem keeps (h : Made m Λ X) (k : ∀ j, f ∈ keeping (m j)) (c : ∀ b ∈ Λ, Commute b f) : f ∈ keeping X := by
  induction h with
  | top => exact fun _ _ => trivial
  | mark j => exact k j
  | solve out eqs _ a b ih =>
    rintro _ ⟨v, p, q, rfl⟩
    exact mem_solve.2 ⟨(v · * f), fun i => ih i _ (p i), fun k => by simpa [dotProduct, Finset.sum_mul, (c _ (b ..)).right_comm] using congr($(q k) * f),
      by simp [dotProduct, Finset.sum_mul, (c _ (a _)).right_comm]⟩

theorem conj (h : Made m Λ X) (θ : Nˣ) (k : ∀ j, pre (m j) θ = m j) (c : ∀ b ∈ Λ, θ * b * θ⁻¹ ∈ Λ') : Made m Λ' (pre X θ) := by
  induction h with
  | top => exact top
  | mark j => exact (k j).symm ▸ mark j
  | solve out eqs _ a b ih =>
    refine (solve _ _ ih (fun i => c _ (a i)) fun k i => c _ (b k i)).congr fun x => ?_
    rw [mem_pre, mem_solve, mem_solve]
    exact (Equiv.piCongrRight fun _ => θ.mulRight).exists_congr (by simp [← mul_assoc, ← Finset.sum_mul, Units.mul_inv_eq_iff_eq_mul])

theorem flat (h : Made m Λ X) : ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (out : ι → N) (eqs : κ → ι → N) (j : ι → Option J),
    (∀ a, out a ∈ Λ) ∧ (∀ k a, eqs k a ∈ Λ) ∧ Descent.solve out eqs (fun a => (j a).elim ⊤ m) = X := by
  have one (X : Submodule N N) : Descent.solve (1 : Unit → N) Empty.elim (fun _ => X) = X := by ext; simp [mem_solve, (Equiv.funUnique Unit N).exists_congr_left]
  induction h with
  | top => exact ⟨_, _, _, inferInstance, _, _, fun _ => none, by simp, by simp, one _⟩
  | mark j => exact ⟨_, _, _, inferInstance, _, _, fun _ => j, by simp, by simp, one _⟩
  | @solve ι κ _ _ out eqs Y _ a b ih =>
    classical
    choose ι' κ' _ _ o e j mo me eq using ih
    obtain rfl := funext eq
    refine ⟨Sigma ι', κ ⊕ Sigma κ', inferInstance, inferInstance, fun p => o p.1 p.2 * out p.1,
      Sum.elim (fun k p => o p.1 p.2 * eqs k p.1) fun k p => Pi.single (M := fun i => ι' i → N) k.1 (e k.1 k.2) p.1 p.2, fun p => j p.1 p.2,
      fun _ => mul_mem (mo _ _) (a _), Sum.forall.2 ⟨fun k p => Λ.mul_mem (mo p.1 p.2) (b k p.1), fun k ⟨i, r⟩ => ?_⟩, Submodule.ext fun x => ?_⟩
    · change Pi.single (M := fun i => ι' i → N) k.1 (e k.1 k.2) i r ∈ Λ
      obtain rfl | n := eq_or_ne i k.1 <;> simp [*]
    have single (v : Sigma ι' → N) i (c : ι' i → N) : ∑ a, ∑ r, v ⟨a, r⟩ * Pi.single (M := fun i => ι' i → N) i c a r = ∑ r, v ⟨i, r⟩ * c r := by
      rw [Fintype.sum_eq_single i] <;> simp +contextual
    simp only [mem_solve, Sum.forall, Sum.elim_inl, Sum.elim_inr, Fintype.sum_sigma, Sigma.forall, single, ← mul_assoc, ← Finset.sum_mul]
    refine ⟨fun ⟨v, p, q, r⟩ => ⟨_, fun i => ⟨_, p i, q.2 i, rfl⟩, q.1, r⟩, fun ⟨v, p, q, r⟩ => ?_⟩
    choose w p z s using p
    obtain rfl := funext s
    exact ⟨fun p => w p.1 p.2, p, ⟨q, z⟩, r⟩

theorem of_definable (h : Definable Λ X) : Made m Λ X := by
  obtain ⟨@⟨ι, κ, _, _, out, eqs⟩, rfl⟩ := h
  exact (solve (fun a => (out a).1) (fun k a => (eqs a k).1) (fun _ => top) (by simp) (by simp)).congr (by simp [mem_solve, System.mem_mk])

theorem definable (h : Made m Λ X) (k : ∀ j, Definable Λ (m j)) : Definable Λ X := by
  obtain ⟨ι, κ, _, _, out, eqs, j, a, b, rfl⟩ := (h.trans (m' := Empty.elim) (fun j => of_definable (k j)) le_rfl).flat
  exact ⟨⟨fun i => ⟨_, a i⟩, .of fun i k => ⟨_, b k i⟩⟩, by ext; simp [mem_solve, System.mem_mk, Subsingleton.elim (j _) none]⟩
end Made

variable [Norm N] [Neumann N] {P Q : Submodule N N → Prop} {lo hi δ η : ℝ} {A' C' W W' : Submodule N N}

def Close (η : ℝ) (X Y : Submodule N N) : Prop := exc X Y ≤ η ∧ exc Y X ≤ η

namespace Close
theorem refl (X : Submodule N N) : Close 0 X X := by simp [Close]
theorem symm (h : Close η X Y) : Close η Y X := And.symm h
theorem trans (h : Close η X Y) (k : Close δ Y W) : Close (η + δ) X W := ⟨by linarith [h.1, k.1, relDim_triangle₃ X Y W], by linarith [h.2, k.2, relDim_triangle₃ W Y X]⟩
protected theorem img (h : Close η X Y) (f) : Close η (img X f) (img Y f) := ⟨(relDim_img_le ..).trans h.1, (relDim_img_le ..).trans h.2⟩

protected theorem sup (h : Close η X Y) (W) : Close η (W ⊔ X) (W ⊔ Y) :=
  have f (X Y) : exc (W ⊔ X) (W ⊔ Y) ≤ exc X Y := (relDim_sup_le ..).trans (by rw [relDim_of_le le_sup_left, zero_add]; exact relDim_mono le_rfl le_sup_right)
  ⟨(f ..).trans h.1, (f ..).trans h.2⟩

protected theorem inf (h : Close η X Y) (W) : Close η (W ⊓ X) (W ⊓ Y) :=
  have f (X Y) : exc (W ⊓ X) (W ⊓ Y) ≤ exc X Y := by rw [relDim_inf, relDim_of_le inf_le_left, zero_add]; exact relDim_mono (inf_le_left.trans inf_le_right) le_rfl
  ⟨(f ..).trans h.1, (f ..).trans h.2⟩

protected theorem exc (h : Close η A A') (k : Close δ C C') : |exc A C - exc A' C'| ≤ η + δ := abs_sub_le_iff.2
  ⟨by linarith [h.1, k.2, relDim_triangle₃ A A' C, relDim_triangle₃ A' C' C], by linarith [h.2, k.1, relDim_triangle₃ A' A C', relDim_triangle₃ A C C']⟩

protected theorem theta (h : Close η A A') (k : Close δ C C') (x y : N) {t : ℝ} (m : t ∈ Set.Icc 0 1) : |theta x y t A C - theta x y t A' C'| ≤ η + δ := by
  have a := abs_le.1 ((h.img x).exc k)
  have b := abs_le.1 ((h.img y).exc k)
  unfold theta; rw [abs_le]; constructor <;> nlinarith [m.1, m.2]
end Close

def Near (P : Submodule N N → Prop) (X : Submodule N N) : Prop := ∀ η > 0, ∃ Y, P Y ∧ Close η X Y

theorem Near.of (h : P X) : Near P X := fun _ p => ⟨X, h, by simp [Close, p.le]⟩
theorem Near.mono (h : Near P X) (l : ∀ X, P X → Q X) : Near Q X := fun η p => (h η p).imp fun _ => And.imp_left (l _)
protected theorem Near.img (h : Near (Made m Λ) X) (l : f ∈ Λ) : Near (Made m Λ) (img X f) := fun η p => let ⟨_, a, b⟩ := h η p; ⟨_, a.img l, b.img f⟩

def Balanced (P : Submodule N N → Prop) (x y : N) (lo hi δ : ℝ) (A C : Submodule N N) : Prop :=
  ∀ W, P W → theta x y hi A (W ⊔ C) ≤ δ ∧ -δ ≤ theta x y lo (W ⊓ A) C

theorem pre_sup_img : pre (W ⊔ img C f) f = pre W f ⊔ C := by
  refine le_antisymm (fun v m => ?_) (sup_le (fun _ m => Submodule.mem_sup_left m) fun _ m => Submodule.mem_sup_right (mul_mem_img m))
  obtain ⟨w, a, _, ⟨c, b, rfl⟩, (e : w + c * f = v * f)⟩ := Submodule.mem_sup.1 m
  exact Submodule.mem_sup.2 ⟨v - c, by simpa [sub_mul, ← e], c, b, by simp⟩

theorem inf_img : W ⊓ img A f = img (pre W f ⊓ A) f := by ext; simp; grind

namespace Balanced
variable (h : Balanced P x y lo hi δ A C)
include h

theorem close (a : Close η A A') (c : Close η C C') (l : lo ∈ Set.Icc 0 1) (u : hi ∈ Set.Icc 0 1) : Balanced P x y lo hi (δ + 2 * η) A' C' := fun W p =>
  ⟨by linarith [(h W p).1, (abs_le.1 (a.theta (c.sup W) x y u)).1], by linarith [(h W p).2, (abs_le.1 ((a.inf W).theta c x y l)).2]⟩

theorem near (l : lo ∈ Set.Icc 0 1) (u : hi ∈ Set.Icc 0 1) : Balanced (Near P) x y lo hi δ A C := fun W p => by
  constructor <;> refine le_of_forall_pos_le_add fun η pos => ?_ <;> obtain ⟨Y, p, c⟩ := p η pos <;> have := h Y p <;>
    simp only [sup_comm _ C, inf_comm _ A] at this ⊢
  exacts [by linarith [(abs_le.1 ((Close.refl A).theta (c.sup C) x y u)).2], by linarith [(abs_le.1 ((c.inf A).theta (.refl C) x y l)).1]]

theorem row (p : ∀ W, P W → P (pre W o) ∧ P (img W o)) (i : o * o = o) (a : o ∈ keeping A) (c : o ∈ keeping C) (cx : Commute o x) (cy : Commute o y) :
    Balanced P x y lo hi δ (img A o) (img C o) := fun W w => by
  refine ⟨by rw [theta_img cx cy, pre_sup_img]; exact (h _ (p W w).1).1, (h _ (p _ (p W w).1).2).2.trans_eq ?_⟩
  have : img (pre W o) o ⊓ A = img (pre W o ⊓ A) o := le_antisymm (by rintro _ ⟨⟨v, m, rfl⟩, k⟩; exact ⟨v * o, ⟨by simpa [mul_assoc, i] using m, k⟩, by simp [mul_assoc, i]⟩)
    (le_inf (img_mono inf_le_left) (img_le.2 fun _ m => a _ m.2))
  simp only [this, inf_img, theta, img_comm cx, img_comm cy, relDim_img_img_of_idempotent i c]
end Balanced

open GaussianFoundations.Laurent

private theorem continuous_mrank {F T : Type} [OpField F] [TopologicalSpace T] [Fintype ι] [Fintype κ] {f : T → Matrix ι κ F} (h : ∀ i j, Continuous (f · i j)) :
    Continuous fun t => mrank (f t) := by
  refine .comp' ?_ (continuous_matrix h)
  have le (A B : Matrix ι κ F) : mrank A - mrank B ≤ ∑ i, ∑ j, dist (A i j) (B i j) := by
    have := (mrank_add_le (A - B) B).trans (add_le_add_left (mrank_le_sum _) _); simpa [dist_eq_norm] using this
  exact continuous_iff_continuousAt.2 fun A => tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ => dist_nonneg)
    (fun B => abs_sub_le_iff.2 ⟨le B A, by simpa only [dist_comm] using le A B⟩) (Continuous.tendsto' (by fun_prop) _ _ (by simp))

theorem near_definable {F : Type} [OpField F] {B : Subring F} {X} (h : Definable B.topologicalClosure X) : Near (Definable B) X := by
  obtain ⟨t, rfl⟩ := h
  let s (p : t.ι → Option t.κ → F) : System F := ⟨(p · none), .of fun a k => p a (some k)⟩
  let p₀ (a) (k : Option t.κ) : F := (k.elim (t.out a) (t.eqs a)).1
  have mem : p₀ ∈ closure (Set.univ.pi fun _ => Set.univ.pi fun _ => B) := by simp only [closure_pi_set]; exact fun _ _ _ _ => Subtype.prop _
  have dim : Continuous fun p => (s p).dim (.id F) := by
    simp only [System.dim_eq]
    refine .sub (continuous_mrank (ι := t.ι) (κ := t.κ ⊕ Unit) ?_) (continuous_mrank (ι := t.ι) (κ := t.κ) (fun a k => continuous_apply_apply a (some k)))
    rintro a (k | k) <;> exact continuous_apply_apply ..
  have sup : Continuous fun p => ((s p).sup (s p₀)).dim (.id F) := by
    simp only [System.dim_eq]
    refine .sub (continuous_mrank (ι := t.ι ⊕ t.ι) (κ := (t.κ ⊕ t.κ) ⊕ Unit) ?_) (continuous_mrank (ι := t.ι ⊕ t.ι) (κ := t.κ ⊕ t.κ) ?_)
    · rintro (a | a) ((k | k) | k)
      exacts [continuous_apply_apply .., continuous_zero, continuous_apply_apply .., continuous_zero, continuous_const (y := p₀ a k), continuous_const (y := p₀ a none)]
    · rintro (a | a) (k | k)
      exacts [continuous_apply_apply .., continuous_zero, continuous_zero, continuous_const (y := p₀ a k)]
  have e p : exc ((s p).space (.id F)) ((s p₀).space (.id F)) + exc ((s p₀).space (.id F)) ((s p).space (.id F)) =
      2 * ((s p).sup (s p₀)).dim (.id F) - (s p).dim (.id F) - (s p₀).dim (.id F) := by
    rw [System.relDim_space, exc, sup_comm, ← System.space_sup]; unfold System.dim; ring
  intro η pos
  obtain ⟨p, m, l⟩ := ((mem_closure_iff_frequently.1 mem).and_eventually
    (((((sup.const_mul 2).sub dim).sub continuous_const).congr fun p => (e p).symm).continuousAt.eventually_lt_const (u := η) (by simpa))).exists
  exact ⟨(s p).space (.id F), ⟨⟨fun a => ⟨_, m a trivial none trivial⟩, .of fun a k => ⟨_, m a trivial (some k) trivial⟩⟩, rfl⟩,
    (le_add_of_nonneg_left (relDim_nonneg₃ ..)).trans l.le, (le_add_of_nonneg_right (relDim_nonneg₃ ..)).trans l.le⟩
end GaussianVarieties.Descent
