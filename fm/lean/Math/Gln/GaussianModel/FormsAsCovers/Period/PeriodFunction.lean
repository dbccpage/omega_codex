import Gln.GaussianModel.FormsAsCovers.Period.Measure

namespace FormsAsCovers.Period

open GaussianFoundations FormsAsCovers.Close MeasureTheory Filter Topology Polynomial
open GaussianFoundations.Ideles (Place pnorm DegOne)

variable {F : Type} [Field F] [NumberField F] {Z : Flow} {ι : Type*} {B : Boxes F Z ι} {S : Finset (Place F)} {A : Set ι} {𝒯 : AddSubmonoid (Z → ℝ)}
  {r s : ℝ} {t : ℝ → ι → (Z → ℝ) → ℝ} {ν : (Z → ℝ) → ℝ} {φ ψ χ f g : Z → ℝ} {𝔭 : Place F} {θ : Z} {H : ℂ[X]} {I : Finset ℕ} {c : ℕ → ℝ}

theorem Inside.move (h : Inside φ ψ) (θ : Z) : Inside (move θ φ) (move θ ψ) := fun _ m =>
  h _ ((continuous_const_mul θ⁻¹).closure_preimage_subset φ.support m)

theorem Inside.of_le (h : Inside φ ψ) (a : Profile χ) (l : χ ≤ φ) : Inside χ ψ := fun σ m => (l σ).trans_lt (h σ (closure_mono (a.support_le l) m))

theorem Inside.le_trans (h : Inside φ ψ) (l : ψ ≤ χ) : Inside φ χ := fun σ m => (h σ m).trans_le (l σ)

theorem Inside.le (h : Inside φ ψ) (a : Profile ψ) : φ ≤ ψ := fun σ => if z : φ σ = 0 then z.trans_le (a.1 σ) else (h σ (subset_closure z)).le

theorem Window.exists_above (w : Window r s ψ) {δ : ℝ} (p : 0 < δ) : ∃ χ, Window (r + δ) s χ ∧ Inside ψ χ ∧ ∀ σ, χ σ ≤ ψ σ + δ := by
  let b (σ : Z) := min δ (max (r + δ - |Z.pos σ - s|) 0)
  have n {σ} (z : b σ ≠ 0) : |Z.pos σ - s| < r + δ := not_le.1 fun l => z (by simp [b, l, p.le])
  refine ⟨ψ + b, .add ⟨w.1, fun z => by linarith [w.near z]⟩ ⟨⟨fun _ => by positivity, by fun_prop, .intro (isCompact_abs_pos_sub_le (r + δ) s) fun _ m =>
    by_contra fun z => m (n z).le⟩, n⟩, fun σ m => ?_, fun σ => by simp [b]⟩
  have : |Z.pos σ - s| ≤ r := closure_minimal (fun _ z => (w.near z).le) (isCompact_abs_pos_sub_le r s).isClosed m
  exact lt_add_of_pos_right _ (lt_min p (lt_max_of_lt_left (by linarith)))

theorem sum_eq_zero_iff (l : H.support ⊆ I) {x : ℕ → ℝ} : (H.sum fun j c => c * x j) = 0 ↔ ∀ A : ℂ →L[ℝ] ℝ, ∑ j ∈ I, A (H.coeff j) * x j = 0 := by
  have e (A : ℂ →L[ℝ] ℝ) : A (H.sum fun j c => c * x j) = ∑ j ∈ I, A (H.coeff j) * x j := by
    rw [sum_eq_of_subset _ (by simp) l]
    simp only [map_sum, mul_comm (H.coeff _), ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm (x _)]
  simp only [← e]
  exact ⟨by simp +contextual, fun k => Complex.ext (k Complex.reCLM) (k Complex.imCLM)⟩

variable (A 𝒯 r t) in
structure HasDensity (f : Z → ℝ) : Prop where
  continuous : Continuous f
  eq : ∀ J ∈ A, ∀ ψ ∈ 𝒯, ∀ s, Window r s ψ → t s J ψ = ∫ σ, ψ σ * f σ

theorem HasDensity.unique (a : HasDensity A 𝒯 r t f) (b : HasDensity A 𝒯 r t g) (h : IsDenseProfileMonoid 𝒯) (p : 0 < r) {J} (m : J ∈ A) : f = g := by
  have e {ψ} (k : Profile ψ) : ∫ σ, ψ σ * (f σ - g σ) = (∫ σ, ψ σ * f σ) - ∫ σ, ψ σ * g σ := by
    simp only [mul_sub, integral_sub (k.integrable_mul a.1) (k.integrable_mul b.1)]
  refine funext fun σ => sub_eq_zero.1 (eq_zero_of_profiles (f := fun σ => f σ - g σ) (a.1.sub b.1) (fun ψ k => (e k).trans ?_) σ)
  refine ((isRadon_integral a.1).sub (isRadon_integral b.1)).eq_zero p (fun s ψ w δ p => ?_) k
  obtain ⟨φ, n, u⟩ := h.exists_under w.1 p
  replace w := w.mono (h.profile n) fun σ => (u σ).1
  exact ⟨φ, w.1, u, sub_eq_zero.2 ((a.eq J m φ n s w).symm.trans (b.eq J m φ n s w))⟩

namespace Boxes.IsLocal

variable (h : B.IsLocal S A 𝒯 r t)
include h

theorem exists_measure : ∃ ν, IsRadon ν ∧ ∀ J ∈ A, ∀ ψ ∈ 𝒯, ∀ s, Window r s ψ → t s J ψ = ν ψ := by
  obtain rfl | ⟨J, j⟩ := A.eq_empty_or_nonempty
  · exact ⟨_, isRadon_integral continuous_zero, by simp⟩
  have P {ψ} := h.supply.profile (ψ := ψ)
  choose m rad e using fun s => h.supply.exists_radon (t := t s J) (fun _ a _ => h.add j a) fun K k => (h.near (B.prime J) s k).imp
    fun C l φ a ψ b o δ p u => l J j rfl φ a ψ b ψ b (B.of_le J (P a) (P b) fun σ => (u σ).1) (B.of_le J (P b) (P b) le_rfl)
      (((P a).support_le fun σ => (u σ).1).trans o) o o δ p fun σ => (u σ).2
  obtain ⟨ν, b, k⟩ := exists_glue h.pos rad fun {s s' ψ} w w' => by
    obtain ⟨C, l⟩ := ((rad s).sub (rad s')).exists_near w.1
    refine sub_eq_zero.1 (eq_zero_of_le_mul (C := C) (eventually_nhdsWithin_of_forall fun δ p => ?_))
    obtain ⟨φ, n, u⟩ := h.supply.exists_under w.1 p
    simpa [e _ φ n, h.same j j n (w.mono (P n) fun σ => (u σ).1) (w'.mono (P n) fun σ => (u σ).1)] using l δ p φ (P n) u
  exact ⟨ν, b, fun J' j' ψ n s w => by rw [← k w, e s ψ n, h.same j j' n w w]⟩

theorem relation (b : IsRadon ν) (e : ∀ J ∈ A, ∀ ψ ∈ 𝒯, ∀ s, Window r s ψ → t s J ψ = ν ψ) (n : 𝔭 ∉ S) (p : B.IsPeriod 𝔭 θ)
    (z : B.Relates A 𝒯 r t 𝔭 I c (Z.pos θ)) (a : Profile ψ) : ∑ j ∈ I, c j * ν (move (θ ^ j) ψ) = 0 := by
  classical
  have P {ψ} := h.supply.profile (ψ := ψ)
  suffices ∀ s, ∀ ψ ∈ 𝒯, Window (r / 2) s ψ → ∑ j ∈ I, c j * ν (move (θ ^ j) ψ) = 0 from (b.moves I c (θ ^ ·)).eq_zero (half_pos h.pos)
    (fun s ψ w δ p => let ⟨φ, m, u⟩ := h.supply.exists_under w.1 p; ⟨φ, P m, u, this s φ m (w.mono (P m) fun σ => (u σ).1)⟩) a
  intro s ψ m w
  obtain ⟨l, _, prime, div⟩ := p
  refine abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε pos => ?_)
  obtain ⟨v, near, z⟩ := z s ψ m ε pos
  choose! C near using fun j k => near j k ((isCompact_abs_pos_sub_le r s).union (isCompact_abs_pos_sub_le r (s + j * Z.pos θ)))
  choose D rad using fun θ : Z => b.le ((Homeomorph.mulLeft θ⁻¹).isCompact_preimage.2 (isCompact_abs_pos_sub_le r s))
  refine ge_of_tendsto (f := fun δ => (∑ j ∈ I, 4 * (C j + |c j| * D (θ ^ j))) * δ + ε) (x := 𝓝[>] 0)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (mem_of_superset (Ioo_mem_nhdsGT (show 0 < r / 8 by linarith [h.pos])) fun δ ⟨q, lt⟩ => ?_)
  obtain ⟨ψ₁, w₁, i₁, l₁⟩ := w.exists_above q
  obtain ⟨ψ₂, w₂, i₂, l₂⟩ := w₁.exists_above q
  obtain ⟨ψ₃, w₃, i₃, l₃⟩ := w₂.exists_above q
  obtain ⟨ψ₄, w₄, i₄, l₄⟩ := w₃.exists_above q
  replace w₂ : Window r s ψ₂ := ⟨w₂.1, fun z => by linarith [w₂.near z]⟩
  obtain ⟨χ, x, lo', hi'⟩ := h.supply.between w₃.1 w₄.1 i₄
  choose φ f lo hi using fun j : ℕ => h.supply.between (w₁.1.move (θ ^ j)) (w₂.1.move _) (i₂.move _)
  obtain ⟨J, rfl, d⟩ := (prime.and ((I.eventually_all (l := l)).2 fun j _ => (div j w.1 (P (f j)) (by simpa using (i₁.move _).le_trans (lo j))).and <|
    div (-j) (P (f j)) (P x) ((i₃.le_trans lo').of_le ((P (f j)).move _) fun σ => by simpa [move] using hi j (θ ^ j * σ)))).exists
  obtain ⟨J', j', o, d⟩ := h.enough J (I.biUnion fun j => {(⟨ψ, m⟩, ⟨_, f j⟩), (⟨_, f j⟩, ⟨χ, x⟩)}) n <| by
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    rintro _ ⟨j, k, rfl | rfl⟩; exacts [(d j k).1, (d j k).2]
  rw [Set.mem_ofPred_eq]
  grw [← (z J' j' o).1, ← sub_le_iff_le_add, abs_sub_abs_le_abs_sub, ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
  refine Finset.sum_le_sum fun j k => ?_
  have own : Window r (s + j * Z.pos θ) (φ j) := by simpa using (w₂.move (θ ^ j)).mono (P (f j)) (hi j)
  have x := near j k J' j' o ψ m _ (f j) χ x (d (⟨ψ, m⟩, ⟨_, f j⟩) (Finset.mem_biUnion.2 ⟨j, k, by simp⟩)) (d (⟨_, f j⟩, ⟨χ, x⟩) (Finset.mem_biUnion.2 ⟨j, k, by simp⟩))
    (fun σ z => .inl ((w.near z).le.trans (by linarith))) (fun σ z => .inr (own.near z).le)
    (fun σ z => .inl ((w₄.near ((P x).support_le hi' z)).le.trans (by linarith))) (4 * δ) (by positivity) fun σ => by linarith [hi' σ, l₁ σ, l₂ σ, l₃ σ, l₄ σ]
  have a := w.1.move (θ ^ j)
  have u : Profile (φ j - move (θ ^ j) ψ) := ⟨fun σ => sub_nonneg.2 ((i₁.le w₁.1 _).trans (lo j σ)), (P (f j)).2.sub a.2, (P (f j)).3.sub a.3⟩
  have y := rad (θ ^ j) _ u (fun σ z => (w₂.near (u.support_le ((sub_le_self _ a.1).trans (hi j)) z)).le) (4 * δ) (by positivity) fun σ => by
    have := hi j σ; dsimp [move] at this ⊢; linarith [l₁ ((θ ^ j)⁻¹ * σ), l₂ ((θ ^ j)⁻¹ * σ)]
  rw [(z J' j' o).2 j k _ (f j) own, e J' j' _ (f j) _ own, ← sub_add_cancel (φ j) (move (θ ^ j) ψ), b.add u a] at x
  exact abs_le.2 (by constructor <;> linarith [abs_le.1 x, abs_le.1 ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left y (abs_nonneg (c j))))])

theorem relation_density (d : HasDensity A 𝒯 r t f) (n : 𝔭 ∉ S) (p : B.IsPeriod 𝔭 θ)
    (z : B.Relates A 𝒯 r t 𝔭 I c (Z.pos θ)) (σ) : ∑ j ∈ I, c j * f (θ ^ j * σ) = 0 := by
  have k := d.continuous
  refine eq_zero_of_profiles (f := fun σ => ∑ j ∈ I, c j * f (θ ^ j * σ)) (by fun_prop) (fun ψ a => ?_) σ
  simp only [Finset.mul_sum, mul_left_comm (ψ _)]
  rw [integral_finsetSum _ fun j _ => (a.integrable_mul (by fun_prop)).const_mul _]
  simpa only [integral_const_mul, integral_move] using h.relation (isRadon_integral k) d.eq n p z a

theorem inertia (d : HasDensity A 𝒯 r t f) (n : 𝔭 ∉ S) (p : B.IsPeriod 𝔭 θ) (z : Z.pos θ = 0) (σ) : f (θ * σ) = f σ := by
  simpa [neg_add_eq_zero] using h.relation_density (I := {1, 0}) (c := ((-1) ^ ·)) d n p
    (fun s _ _ _ e => ⟨fun j J ψ => (-1) ^ j * t s J ψ, fun j _ => by simpa [IsLipschitz, ← mul_sub] using h.near 𝔭 s, by simp [z, e.le]⟩) σ

theorem recurrence (d : HasDensity A 𝒯 r t f) (n : 𝔭 ∉ S) (p : B.IsPeriod 𝔭 θ) (z : Z.pos θ = Real.log (pnorm 𝔭)) (k : B.SatisfiesHeckeRecurrence A 𝒯 r t 𝔭 H) (σ) :
    (H.sum fun j c => c * f (θ ^ j * σ)) = 0 :=
  let ⟨_, l, k⟩ := k; (sum_eq_zero_iff l).2 fun L => h.relation_density d n p (z ▸ k L) σ

theorem exists_density (R : Recurrence F) {Fr : DegOne F → Z} (c : IsChebotarev Fr) (lie : Z.Lie)
    (p : ∀ᶠ v : DegOne F in cofinite, ∀ θ, IsConj (Fr v) θ → B.IsPeriod v.1 θ) (k : ∀ᶠ v : DegOne F in cofinite, B.SatisfiesHeckeRecurrence A 𝒯 r t v.1 (R.h v)) :
    ∃ f, HasDensity A 𝒯 r t f ∧ R.Holds Fr f := by
  obtain ⟨ν, b, e⟩ := h.exists_measure
  obtain ⟨f, k, i⟩ := b.exists_density R c lie <| by
    filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually S.eventually_cofinite_notMem, p, k] with v n p ⟨_, l, k⟩ θ j ψ a
    have z : Z.pos θ = Real.log (pnorm v.1) := by obtain ⟨g, rfl⟩ := isConj_iff.1 j; simp [c.pos]
    exact (sum_eq_zero_iff l).2 fun L => h.relation b e n (p θ j) (z ▸ k L) a
  exact ⟨f, ⟨k.1, fun J j ψ m s w => i _ w.1 ▸ e J j ψ m s w⟩, k⟩

end Boxes.IsLocal

end FormsAsCovers.Period
