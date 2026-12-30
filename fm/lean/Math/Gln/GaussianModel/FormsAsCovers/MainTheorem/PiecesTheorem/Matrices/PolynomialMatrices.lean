import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Exchange

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Matrix
open Submodule (span)
open Fintype (card)

variable {K F α β γ : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] [Fintype γ] {u v : ℝ × ℝ} {r ε : ℝ}

variable (K) in
def lin (z : Matrix α β (Up F)) : (β → AmbientSpace K F) →ₗ[(Up K)ᵐᵒᵖ] α → AmbientSpace K F where
  toFun x a := ∑ b, z a b • x b
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  map_smul' c _ := funext fun _ => by simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm (z _ _) c]

omit [Fintype α] in
theorem lin_apply (z : Matrix α β (Up F)) (x a) : lin K z x a = ∑ b, z a b • x b := rfl

omit [Fintype α] in
theorem lin_mul (y : Matrix α β (Up F)) (z : Matrix β γ (Up F)) (x) : lin K (y * z) x = lin K y (lin K z x) := funext fun _ => by
  simp only [lin_apply, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

omit [Fintype α] in
theorem lin_sub (y z : Matrix α β (Up F)) (x) : lin K (y - z) x = lin K y x - lin K z x := funext fun _ => by simp [lin_apply, sub_smul]

omit [Fintype α] in
@[simp] theorem lin_zero (x) : lin K (0 : Matrix α β (Up F)) x = 0 := funext fun _ => by simp [lin_apply]

@[simp] theorem lin_one [DecidableEq α] (x) : lin K (1 : Matrix α α (Up F)) x = x := funext fun _ => by simp [lin_apply, one_apply]

theorem rk_add_rk_le {y : Matrix γ α K} {z : Matrix α β K} {p : Matrix β β K} (e : y * (z * p) = 0) : Mx.rk (y * z) + Mx.rk (z * p) ≤ Mx.rk z := by
  simpa [Matrix.mul_assoc, e, Mx.rk_zero] using rk_frobenius y z p

namespace Pads
variable (S : Pads K F)

variable (α) in
def cols (v : ℝ × ℝ) : Submodule (Up K)ᵐᵒᵖ (α → AmbientSpace K F) := .pi .univ fun _ => S.O v

omit [Fintype α] in
@[simp] theorem mem_cols {x} : x ∈ S.cols α v ↔ ∀ a, x a ∈ S.O v := by simp [cols]

theorem Rk_cols (v) : Rk (S.cols α v) ⊥ = .ofReal (card α * area v) := by
  rw [cols, ← Submodule.pi_univ_bot, Rk.pi]; simp [S.Rk_O]

abbrev image (z : Matrix α β (Up F)) (v : ℝ × ℝ) := (S.cols β v).map (lin K z)

theorem even_cols {X} (l : X ≤ S.cols α v) {z : Matrix α β (Up F)} (h : X ≤ (lin K z).range) : Rk X ⊥ ≤ .ofReal (Mx.rk z * area v) := by
  classical
  obtain ⟨s, o⟩ : ∃ s : Finset α, ∀ x ∈ X, ∀ a ∉ s, x a = 0 := ⟨.univ, by simp⟩
  induction s using Finset.induction generalizing X z with
  | empty => rw [show X = ⊥ from bot_unique fun x m => funext fun a => o x m a (by simp)]; simp
  | insert a s _ ih =>
  let y : Matrix Unit α (Up F) := .of fun _ => (1 : Matrix α α _) a
  have val (x) : lin K y x () = x a := congrFun (lin_one x) a
  obtain ⟨w, e, -⟩ := Mx.regular (y * z)
  have A := area_nonneg v
  rw [← Rk.map_add_ker (.proj a) X]
  grw [S.even (v := v) (y := (y * z * w) () ()) (X := X.map _), ih (z := z * (1 - w * (y * z))) (inf_le_left.trans l), ← rkOf_field, Mx.rkOf_le_rk, Mx.rk_mul_le_left,
    ← ENNReal.ofReal_add (mul_nonneg (Mx.rk_nonneg _) A) (mul_nonneg (Mx.rk_nonneg _) A), ← add_mul, rk_add_rk_le]
  · rw [← Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc _ w, e, Matrix.mul_one, sub_self]
  · rintro _ ⟨m, k⟩
    obtain ⟨t, rfl⟩ := h m
    exact ⟨t, by rw [lin_mul, lin_sub, lin_one, lin_mul, lin_mul, show lin K y (lin K z t) = 0 from funext fun _ => (val _).trans k, map_zero, sub_zero]⟩
  · exact fun x m b n => (eq_or_ne b a).elim (· ▸ m.2) fun k => o x m.1 b (by simp [k, n])
  · rintro _ ⟨x, m, rfl⟩; exact S.O_le _ (l m a trivial)
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨t, rfl⟩ := h m
    have := congrArg (lin K · t ()) e
    simp only [lin_mul _ (y * z), lin_apply (y * z * w), Fintype.sum_unique, lin_mul y, val] at this
    exact ⟨_, this⟩

theorem le_Rk_image (z : Matrix α β (Up F)) (v) : .ofReal (Mx.rk z * area v) ≤ Rk (S.image z v) ⊥ := by
  classical
  obtain ⟨w, e, -⟩ := Mx.regular z
  have l := rk_add_rk_le (y := z) (z := 1) (p := 1 - w * z) (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, e])
  rw [Matrix.mul_one, Matrix.one_mul, Mx.rk_one] at l
  have k := (Rk.map_add_ker (lin K z) (S.cols β v)).ge
  grw [S.even_cols (z := 1 - w * z) inf_le_left fun x m => ⟨x, by rw [lin_sub, lin_one, lin_mul, m.2, map_zero, sub_zero]⟩, Rk_cols, ← tsub_le_iff_right,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Mx.rk_nonneg _) (area_nonneg v))] at k
  exact le_trans (ENNReal.ofReal_le_ofReal (by nlinarith [area_nonneg v])) k

variable {S} in
omit [Fintype α] in
theorem image_le {z : Matrix α β (Up F)} (p : ∀ a b, S.IsPoly u (z a b)) : S.image z (v - u) ≤ S.cols α v := by
  rintro _ ⟨x, m, rfl⟩ a -; exact Submodule.sum_mem _ fun b _ => by simpa using (p a b).mem (m b trivial)

variable {S} in
theorem IsSample.comb {z : α → Up F} (h : ∀ j, S.IsSample v (z j)) (w : α → Up K) : S.IsSample v (∑ j, z j * emb _ _ (w j)) := by
  choose c e using h
  choose d k using fun j => mk₃_surjective (w j)
  refine ⟨fun q => ∑ j, op (d j q) • c j q, ?_⟩
  simp only [← e, ← k, emb_mk₃, ← RingHom.map_mul]
  rw [← map_sum, Finset.sum_fn]; simp only [map_sum, LinearMap.map_smul]; rfl

theorem exists_fraction [Serves K F] {y : Matrix γ β (Up F)} {z : Matrix γ α (Up F)} (h : Rk (S.image y v) (S.image z v) < .ofReal (r * area v)) :
    ∃ (q : Matrix β β (Up F)) (p : Matrix α β (Up F)), (∀ a b, S.IsSample v (q a b)) ∧ (∀ a b, S.IsSample v (p a b)) ∧ y * q = z * p ∧ card β - r ≤ Mx.rk q := by
  have zero : S.IsSample v 0 := ⟨0, .trans (congrArg _ (funext fun _ => map_zero _)) mk₃.map_zero⟩
  obtain le | lt := le_or_gt (card β : ℝ) r
  · exact ⟨0, 0, fun _ _ => zero, fun _ _ => zero, by simp, by simpa [Mx.rk_zero]⟩
  have pos := ENNReal.ofReal_pos.1 (bot_le.trans_lt h)
  have A : 0 < area v := (area_nonneg v).lt_of_ne' (right_ne_zero_of_mul pos.ne')
  obtain ⟨Z, le, g, l⟩ := Rk.exists_fg_of_lt (r := .ofReal ((card β - r) * area v)) (X := S.cols β v ⊓ (S.image z v).comap (lin K y)) (Y := ⊥) <| not_le.1 fun l => by
    have k := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top l) h l
    rw [Rk.map_add_comap (f := lin K y) (Y' := S.image z v) bot_le, Rk_cols, ← ENNReal.ofReal_add pos.le (by nlinarith)] at k
    exact k.ne (congrArg _ (by ring))
  obtain ⟨n, x, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  replace le (i) := le (Submodule.subset_span ⟨i, rfl⟩)
  choose x' m e using fun i => (le i).2
  obtain ⟨Q, sample, null, k⟩ := S.exists_solutions (v := fun _ => v) (fromCols y (-z)) (x := fun i => Sum.elim (x i) (x' i))
    (fun i => Sum.rec (fun b => S.O_le _ ((le i).1 b trivial)) fun a => S.O_le _ (m i a trivial)) fun i g => by
      simpa [add_neg_eq_zero, lin_apply] using (congrFun (e i) g).symm
  obtain ⟨w, t, same⟩ := exists_sample (Up K) Q.toRows₁
  replace sample (a b) : S.IsSample v ((Q * w.map (emb _ (Up F))) a b) := .comb (sample a) (w · b)
  rw [← fromRows_toRows Q, fromCols_mul_fromRows, Matrix.neg_mul, add_neg_eq_zero] at null
  refine ⟨Q.toRows₁ * w.map (emb _ (Up F)), Q.toRows₂ * w.map (emb _ (Up F)), (sample <| .inl ·), (sample <| .inr ·), by simp only [← Matrix.mul_assoc, null], ?_⟩
  grw [S.even_cols (v := v) (z := Q.toRows₁) (Submodule.span_le.2 (Set.range_subset_iff.2 (le · |>.1)))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (k i).imp fun _ h => funext (h <| .inl ·)))] at l
  exact (lt_of_mul_lt_mul_right (ENNReal.ofReal_lt_ofReal_iff'.1 l).1 A.le).le.trans ((congrArg Mx.rk same).ge.trans (Mx.rk_mul_le_left ..))

end Pads

variable (K F) in
structure Letters where
  M : ℝ × ℝ → Type
  [group : ∀ v, AddCommGroup (M v)]
  [module : ∀ v, Module (Up K)ᵐᵒᵖ (M v)]
  Λ : Type
  ψ : Λ → ∀ v, AmbientSpace K F →ₗ[(Up K)ᵐᵒᵖ] M v

attribute [instance] Letters.group Letters.module

namespace Letters
variable (R : Letters K F) (S : Twin K F)

def sum (e : α → R.Λ) (v : ℝ × ℝ) : (α → AmbientSpace K F) →ₗ[(Up K)ᵐᵒᵖ] R.M v := ∑ i, R.ψ (e i) v ∘ₗ .proj i

theorem sum_apply (e : α → R.Λ) (x) : R.sum e v x = ∑ i, R.ψ (e i) v (x i) := LinearMap.sum_apply ..

abbrev image (e : α → R.Λ) (v : ℝ × ℝ) := (S.cols α v).map (R.sum e v)

def Kills (e : α → R.Λ) (z : α → Up F) : Prop := ∀ᶠ D : ℝ in atTop, (∀ i, S.IsPoly (D, D) (z i)) ∧ ∀ v, ∀ x ∈ S.O (v - (D, D)), R.sum e v (z · • x) = 0

structure IsRow : Prop where
  relations {α : Type} [Fintype α] (e : α → R.Λ) (v : ℝ × ℝ) : ∃ z : Matrix α α (Up F), (∀ i j, Lies S.Aᶜ (z i j)) ∧ (∀ j, R.Kills S e (z · j)) ∧
    S.cols α v ⊓ (R.sum e v).ker ≤ (lin K z).range
  finite : Rk (⊤ : Submodule (Up K)ᵐᵒᵖ (R.M 1)) ⊥ ≠ ⊤

abbrev _root_.FormsAsCovers.Summit.Prime.Yoneda.mx {Λ A : Type} (G : Λ → β → A) (e : α → Λ) : Matrix β α A := .of fun r i => G (e i) r

def Obeys (G : R.Λ → β → Up F) : Prop := ∀ ⦃α : Type⦄ [Fintype α] ⦃e : α → R.Λ⦄ ⦃z⦄, R.Kills S e z → mx G e *ᵥ z = 0

variable {R S} {G : R.Λ → β → Up F}

omit [Fintype β] in
theorem Obeys.mul (h : R.Obeys S G) {e : α → R.Λ} {z : Matrix α γ (Up F)} (k : ∀ j, R.Kills S e (z · j)) : mx G e * z = 0 := Matrix.ext fun r j => congrFun (h (k j)) r

theorem Obeys.eq_zero (h : R.Obeys S G) (row : R.IsRow S) {e : α → R.Λ} {x} (m : x ∈ S.cols α v) (z : R.sum e v x = 0) : lin K (mx G e) x = 0 := by
  obtain ⟨Z, -, k, l⟩ := row.relations e v
  obtain ⟨t, rfl⟩ := l ⟨m, z⟩
  rw [← lin_mul, h.mul k, lin_zero]

theorem Obeys.Rk_le (h : R.Obeys S G) (row : R.IsRow S) (e : α → R.Λ) (f : γ → R.Λ) (v) :
    Rk (S.image (mx G e) v) (S.image (mx G f) v) ≤ Rk (R.image S e v) (R.image S f v) := by
  rw [Rk.map_left, Rk.map_left, ← Rk.self_inf _ (Submodule.comap (R.sum e v) _)]
  refine Rk.anti_right fun x ⟨m, y, n, k⟩ => ⟨y, n, funext fun r => ?_⟩
  have := h.eq_zero row (v := v) (e := Sum.elim f e) (x := Sum.elim y (-x)) (by simp_all) (by simpa [sum_apply, add_neg_eq_zero] using k)
  simpa [lin_apply, add_neg_eq_zero] using congrFun this r

theorem Obeys.Rk_image_le (h : R.Obeys S G) (row : R.IsRow S) (e : α → R.Λ) (v) : Rk (S.image (mx G e) v) ⊥ ≤ Rk (R.image S e v) ⊥ := by
  simpa only [Pads.image, image, Subsingleton.elim (S.cols Empty v) ⊥, Submodule.map_bot] using h.Rk_le row e Empty.elim v

end Letters
end FormsAsCovers.Summit.Prime.Yoneda
