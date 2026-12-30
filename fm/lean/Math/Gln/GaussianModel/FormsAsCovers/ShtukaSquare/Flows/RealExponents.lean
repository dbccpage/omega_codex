import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.MixedLengths

noncomputable section

namespace FormsAsCovers.Blur.Flows
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open scoped Pointwise ENNReal
open FormsAsCovers.Blur.Long (HasVolumes)
open MvPolynomial (eval)

variable {K F σ ι : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] [Fintype ι] {d : ℕ} {X : Tower K F late σ d} {φ : Flow X} {t : σ → ℝ}
local notation "𝔫" => d * Fintype.card σ

attribute [local irreducible] size

theorem exists_denominator {x : ι → ℚ} (p : 0 ≤ x) : ∃ k : ℕ, k ≠ 0 ∧ ∃ m : ι → ℕ, ∀ i, (m i : ℝ) = k * x i := by
  lift x to ι → ℚ≥0 using p
  choose c e using fun i => Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
  refine ⟨∏ i, (x i).den, Finset.prod_ne_zero_iff.2 (by simp), fun i => c i * (x i).num, fun i => ?_⟩
  have : ((x i : ℚ) : ℝ) * (x i).den = (x i).num := by exact_mod_cast congrArg (fun q : ℚ≥0 => ((q : ℚ) : ℝ)) (x i).mul_den_eq_num
  rw [e i, Nat.cast_mul, Nat.cast_mul, ← this]; ring

theorem exists_above {P : (ι → ℝ) → Prop} {t} (h : ∀ᶠ a in 𝓝 t, P a) : ∃ a, P (real a) ∧ Pos (real a - t) := by
  obtain ⟨a, x, y⟩ := exists_below ((continuous_neg.tendsto' (-t) t (neg_neg t)).eventually h)
  have : real (-a) = -real a := by ext; simp [real]
  exact ⟨-a, by rwa [this], by rwa [this, neg_sub_comm]⟩

variable [NeZero d] [Serves K F]

theorem Flow.IsFiltration.size_le {E D Y} (h : φ.IsFiltration E D) (y : IsIdeal X Y) {θ δ : ℝ} (l : θ ≤ δ) : Flows.size X (E θ * Y) t ≤ Flows.size X (E δ * Y) t := by
  obtain ⟨u, m, unit⟩ := h.unit (sub_nonneg.2 l)
  rw [← size_unit unit, ← mul_assoc]
  exact ((h.ideal δ).mul y).1.size_le (mul_subset_mul_right ((mul_subset_mul_right (singleton_subset_iff.2 m)).trans (by simpa using h.mul (δ - θ) θ)))

section
variable {E : Fin 2 → ℝ → Set (UltraPower F late)} {D : Fin 2 → σ → ℝ} (h : ∀ j, φ.IsFiltration (E j) (D j)) {θ : Fin 2 → ℝ}
include h

theorem squeeze {W : (Fin 2 → ℝ) → (σ → ℝ) → ℝ} (cont : Continuous W.uncurry) (p : 0 ≤ θ) {O} (near : O ∈ 𝓝 t)
    (rat : ∀ (a : Fin 2 → ℚ) q, 0 ≤ a → real q ∈ O → size X (E 0 (a 0) * E 1 (a 1)) (real q) = W (real a) (real q)) : size X (E 0 (θ 0) * E 1 (θ 1)) t = W θ t := by
  have mono {a b : Fin 2 → ℝ} {t t'} (l : a ≤ b) (p : Pos (t' - t)) : size X (E 0 (a 0) * E 1 (a 1)) t ≤ size X (E 0 (b 0) * E 1 (b 1)) t' := by
    have x := (h 0).ideal; have y := (h 1).ideal
    grw [((x _).mul (y _)).1.size_mono p, (h 0).size_le (y _) (l 0), (x _).size_comm (y _), (h 1).size_le (x _) (l 1), (y _).size_comm (x _)]
  refine le_antisymm (le_of_forall_gt fun c l => ?_) (le_of_forall_lt fun c l => ?_)
  · obtain ⟨a, k, lt⟩ := exists_above ((cont.tendsto (θ, t)).eventually_lt_const l).curry_nhds
    obtain ⟨q, ⟨k, o⟩, pos⟩ := exists_above (k.and near)
    have le : θ ≤ real a := fun j => (sub_pos.1 (lt j)).le
    exact ((mono le pos).trans_eq (rat a q (fun j => Rat.cast_nonneg.1 (p.trans le j)) o)).trans_lt k
  · have lim : Tendsto (fun a : Fin 2 → ℝ => a ⊔ 0) (𝓝 θ) (𝓝 θ) := (continuous_pi fun j => (continuous_apply j).max continuous_const).tendsto' _ _ (sup_eq_left.2 p)
    obtain ⟨a, k, lt⟩ := exists_below (lim.eventually ((cont.tendsto (θ, t)).eventually_const_lt l).curry_nhds)
    obtain ⟨q, ⟨k, o⟩, pos⟩ := exists_below (k.and near)
    have le : real a ⊔ 0 ≤ θ := sup_le (fun j => (sub_pos.1 (lt j)).le) p
    rw [show real a ⊔ 0 = real (a ⊔ 0) by ext; simp [real]] at k le
    exact k.trans_le ((rat (a ⊔ 0) q le_sup_right o).ge.trans (mono le pos))

variable [Nonempty σ] (H : HasVolumes X)
include H

theorem exists_cone {η : ℚ} (p : 0 < η) (small : η * Fintype.card σ < 1) : ∃ P : MvPolynomial (Fin 2 ⊕ σ) ℝ, P.IsHomogeneous 𝔫 ∧
    ∀ θ ≥ 0, ∀ t : σ → ℝ, (∀ j, η * ∑ i, t i < t j) → size X (E 0 (θ 0) * E 1 (θ 1)) t = eval (Sum.elim θ t) P := by
  classical
  have cont (P : MvPolynomial (Fin 2 ⊕ σ) ℝ) : Continuous (Function.uncurry fun θ t => eval (Sum.elim θ t) P) :=
    P.continuous_eval.comp (continuous_pi (by rintro (_ | _) <;> dsimp <;> fun_prop))
  have q := sub_pos.2 small
  obtain ⟨c, e⟩ := exists_form H h (T := fun i j : σ => (if i = j then 1 else 0) + η / (1 - η * Fintype.card σ)) fun i j => by positivity
  let ℓ : Fin 2 ⊕ σ → MvPolynomial (Fin 2 ⊕ σ) ℝ := Sum.elim (.X <| .inl ·) fun j => .X (.inr j) - .C (η : ℝ) * ∑ i, .X (.inr i)
  have one (i) : (ℓ i).IsHomogeneous 1 := by
    have x := MvPolynomial.isHomogeneous_X (σ := Fin 2 ⊕ σ) ℝ
    cases i; exacts [x _, (x _).sub (.C_mul (.sum _ _ _ fun _ _ => x _) _)]
  have deg (f : Fin 𝔫 → Fin 2 ⊕ σ) : (∏ j, ℓ (f j)).IsHomogeneous 𝔫 := by simpa using MvPolynomial.IsHomogeneous.prod .univ _ _ fun j _ => one (f j)
  refine ⟨∑ f, MvPolynomial.C (c f) * ∏ j, ℓ (f j), .sum _ _ _ fun f _ => (deg f).C_mul (c f), fun θ pos t cone => ?_⟩
  refine squeeze h (W := fun θ t => eval (Sum.elim θ t) (∑ f, MvPolynomial.C (c f) * ∏ j, ℓ (f j))) (cont _) pos
    (O := {t | ∀ j, η * ∑ i, t i < t j}) (eventually_all.2 fun j => (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (cone j)) fun a t pos cone => ?_
  have lt (j) : 0 < t j - η * ∑ i, t i := sub_pos.2 (by have := cone j; simp only [real] at this; exact_mod_cast this)
  obtain ⟨k, ne, m, eq⟩ := exists_denominator (x := Sum.elim a fun j => t j - η * ∑ i, t i) (Sum.forall.2 ⟨pos, fun j => (lt j).le⟩)
  have nonzero : m ∘ .inr ≠ 0 := fun z => by
    obtain ⟨j⟩ := ‹Nonempty σ›
    exact (mul_pos (by positivity) (Rat.cast_pos.2 (lt j))).ne' ((eq (.inr j)).symm.trans (Nat.cast_eq_zero.2 (congrFun z j)))
  refine mul_left_cancel₀ (a := (k : ℝ) ^ 𝔫) (by positivity) (((h 0).scale (h 1) ne ..).symm.trans (.trans ?_ ((e (m ∘ .inl) _ nonzero).trans ?_)))
  · simp only [Function.comp_apply, eq, Sum.elim_inl]
    have q : (0 : ℝ) < 1 - η * Fintype.card σ := by exact_mod_cast q
    refine congrArg (size X _) (funext fun j => ?_)
    simp [real, eq, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    field_simp; ring
  · have ev (i) : (m i : ℝ) = k * eval (Sum.elim (real a) (real t)) (ℓ i) := by cases i <;> simp [eq, ℓ, real]
    simp [ev, Finset.prod_mul_distrib, Finset.mul_sum, mul_left_comm]

theorem exists_polynomial : ∃ P : MvPolynomial (Fin 2 ⊕ σ) ℝ, P.IsHomogeneous 𝔫 ∧ ∀ θ ≥ 0, ∀ t, Pos t → size X (E 0 (θ 0) * E 1 (θ 1)) t = eval (Sum.elim θ t) P := by
  have wide {t : σ → ℝ} (p : Pos t) : ∃ η > (0 : ℚ), η * Fintype.card σ < 1 ∧ ∀ j, η * ∑ i, t i < t j :=
    (((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simp)).and
      (eventually_all.2 fun j => ((Rat.continuous_coe_real.mul continuous_const).tendsto 0).eventually_lt_const (by simpa using p j))).exists_gt
  have near {η : ℚ} (l : η * Fintype.card σ < 1) : ∀ᶠ x : Fin 2 ⊕ σ → ℝ in 𝓝 1, ∀ j, η * ∑ i, x (.inr i) < x (.inr j) :=
    eventually_all.2 fun j => (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using (Rat.cast_lt (K := ℝ)).2 l)
  obtain ⟨η, p, l, -⟩ := wide (t := 1) fun _ => one_pos
  refine (exists_cone h H p l).imp fun P ⟨deg, e⟩ => ⟨deg, fun θ pos t p => ?_⟩
  obtain ⟨η', p, l', cone⟩ := wide p
  obtain ⟨Q, -, e'⟩ := exists_cone h H p l'
  refine (e' θ pos t cone).trans (congrFun ((AnalyticOnNhd.eval_mvPolynomial Q).eq_of_eventuallyEq (AnalyticOnNhd.eval_mvPolynomial P) (z₀ := 1) ?_) _)
  filter_upwards [near l, near l', isOpen_pos.mem_nhds (x := 1) fun _ => one_pos] with x a b c
  simpa using (e' (x ∘ .inl) (fun _ => (c _).le) (x ∘ .inr) b).symm.trans (e (x ∘ .inl) (fun _ => (c _).le) (x ∘ .inr) a)

end

theorem Flow.IsFiltration.size_self [Nonempty σ] {E D} (h : φ.IsFiltration E D) (H : HasVolumes X) {θ δ : ℝ} (x : 0 ≤ θ) (y : 0 ≤ δ) (p : Pos t) :
    Flows.size X (E θ * E δ) t = Flows.size X (E (θ + δ)) t := by
  obtain ⟨P, -, e⟩ := exists_polynomial (fun _ => h) H
  have one {θ t} (x : 0 ≤ θ) (p : Pos t) : Flows.size X (E θ) t = eval (Sum.elim ![θ, 0] t) P := by
    refine .trans ?_ (e ![θ, 0] (Fin.forall_fin_two.2 ⟨x, le_rfl⟩) t p)
    simpa using size_congr (t := t) (h.ideal θ).1 (h.ideal 0).1 (one_subset.2 h.one) (((h.ideal 0).1.size_le (one_subset.2 h.one)).antisymm
      ((size_le_len (h.sec 0)).trans (by simpa using (IsIdeal.one (X := X)).1.len_le ⟨1, rfl, isUnit_one⟩)))
  rw [one (add_nonneg x y) p]
  refine squeeze (fun _ => h) (θ := ![θ, δ]) (W := fun θ t => eval (Sum.elim ![θ 0 + θ 1, 0] t) P)
    ((MvPolynomial.continuous_eval _).comp (continuous_pi (by rintro (_ | _) <;> dsimp <;> fun_prop))) (Fin.forall_fin_two.2 ⟨x, y⟩) (isOpen_pos.mem_nhds p) fun a t pos p => ?_
  obtain ⟨k, ne, m, eq⟩ := exists_denominator pos
  have q : Pos (k • t) := pos_nsmul ne fun j => Rat.cast_pos.1 (p j)
  refine .trans (mul_left_cancel₀ (a := (k : ℝ) ^ 𝔫) (by positivity) ?_) (one (add_nonneg (Rat.cast_nonneg.2 (pos 0)) (Rat.cast_nonneg.2 (pos 1))) p)
  rw [← h.scale h ne, ← eq, ← eq, ← real_nsmul, ← h.size_both h H q, ← pow_add, h.size_pow H q, Nat.cast_add, eq, eq, ← mul_add, real_nsmul, φ.size ne (h.ideal _).1, h.root ne]
  rfl

end FormsAsCovers.Blur.Flows
