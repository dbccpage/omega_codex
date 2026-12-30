import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.ThetaKoszul.OpenLattices
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Sources.Existence

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P]
  [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  {ρ : σ → H → P → ℝ≥0} {𝕜 : Coef} {t v : ℝ}

namespace Cuts

structure Test (L : Cuts K P H) (𝕜 : Coef) (ρ : σ → H → P → ℝ≥0) where
  set : Set H
  measurable : MeasurableSet set
  points : Finset P
  mat : P → ∀ i, Matrix (L.Idx i) (L.Idx i) Cl
  ordinary : ∀ z ∈ points, Ordinary (mat z)
  le : ∃ R, ∀ g ∈ set ∩ L.window, ∃ C, ∀ᶠ i in σ.𝒰, ∀ f ∈ Sec 𝕜 (region P R) (ρ i g), ‖L.test points mat i f‖₊ ≤ C

namespace Test
variable {L : Cuts K P H} (T : L.Test 𝕜 ρ) {s : L.Fun}

def coef (z : P) : Bop K := ordOp K L.chart (T.mat z) * L.cut T.set

def form : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ z ∈ T.points, T.coef z • L.jetAt z

theorem form_apply (s) : T.form s = ∑ z ∈ T.points, T.coef z * s z := by simp [form]

variable [OpensMeasurableSpace H]

theorem norm_le (w : IsWeight ρ) (h : L.LeOver 𝕜 s (bulk t * ρ)) : ‖T.form s‖ ≤ (ℓ : ℝ) ^ t := by
  obtain ⟨R, l⟩ := T.le
  simp only [form_apply, coef, mul_assoc]
  refine fine_induction (fun a => ‖∑ z ∈ T.points, ordOp K L.chart (T.mat z) * (a * s z)‖ ≤ (ℓ : ℝ) ^ t) T.measurable (by simp; positivity) (fun a b x y => ?_) ?_
  · simp only [add_mul, mul_add, Finset.sum_add_distrib]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le x y)
  filter_upwards [fine_weight w R] with Y e m
  obtain ⟨C, l⟩ := l Y.pt ⟨m Y.mem, Y.subset Y.mem⟩
  have := (h R Y.set (fun i z => size t i * ρ i Y.pt z) Y.measurable (.of_forall fun i g m z n => by simp [e i g m.1 n])).mul_right
    (τ := (ρ · Y.pt)) (norm_dilate (K := K) (-t)).le (by simp)
  have := this.size_le (t := 0) T.ordinary C (l.mono fun i l f m => by simpa [L.test_eq m.1] using l f m)
  simp only [← mul_assoc _ _ (dilate K _), ← Finset.sum_mul] at this
  rwa [norm_mul_dilate, Real.rpow_zero, Real.rpow_neg ell_pos_real.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ell_pos_real _), one_mul] at this

theorem leOver (h : ∀ T : L.Test 𝕜 ρ, ‖T.form s‖ ≤ (ℓ : ℝ) ^ t) : L.LeOver 𝕜 s (bulk t * ρ) := by
  have : L.LeOver 𝕜 (op (dilate K (-t)) • s : L.Fun) ρ := fun R Z τ m l S q o k => by
    let T : L.Test 𝕜 ρ := ⟨Z, m, S, q, o, R, fun g m => ⟨1, by
      filter_upwards [l, k] with i l k f n
      rw [L.test_eq n.1]; exact k _ ⟨f, Sec_mono .rfl (l g m) n, rfl⟩⟩⟩
    have : ‖T.form (op (dilate K (-t)) • s)‖ ≤ 1 := by
      grw [map_smul, op_smul_eq_mul, norm_mul_dilate, h T, ← Real.rpow_add ell_pos_real]; simp
    simpa only [form_apply, coef, mul_assoc] using this
  have := this.smul (norm_dilate (K := K) t).le
  rwa [smul_smul, ← op_mul, ← dilate_add, neg_add_cancel, dilate_zero, op_one, one_smul] at this

end Test
end Cuts

namespace Label
variable [X : IsLamination P Γ H] {L : Label K P Γ H} {j : Cocycle σ P Γ} {s : L.Fun} {φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K}

theorem dilate_neg_mem_lat : op (dilate K (-t)) • s ∈ L.lat j ρ ↔ s ∈ L.lat j (bulk t * ρ) := by
  rw [← dilate_mem_lat (s := s) (t := -t), bulk_bulk]; simp

theorem norm_form_lt (h : ∀ s ∈ L.lat j ρ, ‖φ s‖ ≤ 1) (m : s ∈ L.lat j (bulk t * ρ)) : ‖φ s‖ < (ℓ : ℝ) ^ t := by
  obtain ⟨m, u, l, b⟩ := mem_lat_bulk.1 m
  obtain ⟨v, l, k⟩ := exists_between l
  have := h _ (dilate_neg_mem_lat.2 (mem_lat_bulk.2 ⟨m, u, l, b⟩))
  rw [map_smul, op_smul_eq_mul, norm_mul_dilate, Real.rpow_neg ell_pos_real.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos ell_pos_real _), one_mul] at this
  exact this.trans_lt (Real.rpow_lt_rpow_of_exponent_lt one_lt_ell_real k)

theorem mem_lat_of_forms (f : IsNefApproximable j ρ) (m : s ∈ L.sections j)
    (h : ∀ φ : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K, (∀ s ∈ L.lat j ρ, ‖φ s‖ ≤ 1) → ‖φ s‖ ≤ (ℓ : ℝ) ^ t) (l : t < v) : s ∈ L.lat j (bulk v * ρ) := by
  have := X.transversal.borel
  obtain ⟨δ, p, l⟩ : ∃ δ > 0, δ + t + δ < v := ⟨(v - t) / 3, by linarith, by linarith⟩
  obtain ⟨τ, n, -, c⟩ := f δ p
  obtain ⟨𝕜, k⟩ := L.exists_field n
  refine mem_lat_bulk.2 ⟨m, _, l, Cuts.Le.close ⟨(mem_sections.1 m).1, 𝕜, Cuts.Test.leOver fun T => ?_⟩ c.symm le_rfl⟩
  have e (s) (t : ℝ) : ‖(dilate K (-δ) • T.form) s‖ ≤ (ℓ : ℝ) ^ t ↔ ‖T.form s‖ ≤ (ℓ : ℝ) ^ (δ + t) := by
    rw [LinearMap.smul_apply, smul_eq_mul, (commute_dilate ..).eq, norm_mul_dilate, Real.rpow_neg ell_pos_real.le,
      mul_inv_le_iff₀' (Real.rpow_pos_of_pos ell_pos_real _), Real.rpow_add ell_pos_real]
  exact (e ..).1 (h _ fun s ⟨_, u, l, b⟩ => ((e s 0).2 (T.norm_le n.1 (k _ _ (Cuts.Le.close b c (by linarith))))).trans (by simp))

theorem exists_schwarz (f : IsNefApproximable j ρ) {F} (c : L.Controls F (L.sections j)) :
    ∃ B, ∀ t, ∀ s ∈ L.lat j (bulk t * ρ), (∀ z ∈ F, ‖s z‖ ≤ 1) → s ∈ L.lat j (bulk B * ρ) := by
  have := X.transversal.borel
  obtain ⟨τ, n, k, d⟩ := f 1 one_pos
  obtain ⟨R, u⟩ := X.cocompact L.isOpen_window L.nonempty
  obtain ⟨𝕜₀, o⟩ := L.exists_field n
  obtain ⟨𝕜, l, S⟩ := ((eventually_ge_atTop 𝕜₀).and n.schwarz).exists
  obtain ⟨A, S⟩ := S R _ L.bounded
  choose b c using fun R => c 1 (R + 1)
  have μ := isMetric_stair (σ := σ) (H := H) (P := P) b
  obtain ⟨B, M⟩ := (μ.1.eventually_le R L.bounded).exists
  refine ⟨B + A + 2, fun t s m e => mem_lat_bulk.2 ⟨m.1, B + A + 1, by simp, Cuts.Le.close ?_ d.symm le_rfl⟩⟩
  have a := (le_of_mem_lat m).close d le_rfl
  refine le_of_schwarz m.1 (n.isSchwarz.mul_left (.size _)) (k.mul_left (.const _)) (isMetric_stair fun r => if r ≤ R then 0 else t + 1 - (B + A))
    ⟨a.1, 𝕜, ?_⟩ subset_rfl u (.of_forall fun i p m => by simp [stair, level_le, m.2])
  nth_rw 1 [show s = L.app (fun _ f => f) s by simp]
  refine (((o s _ a).enlarge l).inf (Cuts.leOver_stair fun R => c R s m.1 e) (n.1.bulk _) μ).app ((n.1.bulk _).inf μ.1) .id fun R' ε p => ⟨R ⊔ R', ?_⟩
  filter_upwards [S, M] with i S M g w f h
  refine ⟨h.1, fun z r => le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_⟩
  simp only [Pi.mul_apply, bulk, stair, Lam.level_le, ← mul_assoc, ← size_add]
  split_ifs with x
  · rw [zero_add, size_add]
    exact S g (subset_closure w) _ _ f ⟨h.1, fun z m => (h.2 z (region_mono le_sup_left m)).trans inf_le_left⟩
      (fun z m => ((h.2 z (region_mono le_sup_left m)).trans inf_le_right).trans (M g (subset_closure w) z m)) z (by first | exact x | exact level_le.1 x)
  · rw [sub_add_cancel]; exact (h.2 z (region_mono le_sup_right r)).trans inf_le_left

theorem exists_norm_jet_le (w : IsNearWeight ρ) (z) : ∀ᶠ t : ℝ in atTop, ∀ s ∈ L.lat j ρ, ‖s z‖ ≤ (ℓ : ℝ) ^ t := by
  have := X.transversal.borel
  obtain ⟨⟨τ, w, c⟩, R, m⟩ := And.intro (w 1 one_pos) (exists_region z)
  obtain ⟨t, l⟩ := ((w.bulk 1).eventually_le R L.bounded).exists
  exact (eventually_ge_atTop _).mono fun u k s n => (((le_of_mem_lat (lat_close c n)).bdd (l.mono fun _ l g m => l g (subset_closure m))).norm_le m).trans
    (Real.rpow_le_rpow_of_exponent_le one_lt_ell_real.le k)

end Label
end SteinbergRankThree.Lam
