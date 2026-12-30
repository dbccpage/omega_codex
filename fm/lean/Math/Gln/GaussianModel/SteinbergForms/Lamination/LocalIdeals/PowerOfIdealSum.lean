import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.Skoda
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.TaylorOneVariable
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [SteinbergRankThree.Datum] {σ : Scale} {P H κ : Type} [Leaf P] {θ : P → ℝ≥0}

theorem nef_height (𝕜) : Nef 𝕜 (height (P := P)) := fun R => by
  obtain ⟨N, sub, fin, net⟩ := Rees.exists_net P (2 * R + 1)
  refine (NefOn.one.sup ((NefOn.finsetSup (s := univ) fun i _ => (isFn_coord i).nefOn).sup
    (.finsetSup (s := fin.toFinset) fun a m => (isFn_wall_inv (sub (fin.mem_toFinset.1 m))).nefOn))).congr fun z r => ?_
  simp only [Pi.sup_apply, Finset.sup_apply, Pi.one_apply]
  refine le_antisymm (sup_le (by simp) (sup_le (Finset.sup_le fun i _ => coord_le_height z i)
    (Finset.sup_le fun a m => le_height (.inr ⟨a, sub (fin.mem_toFinset.1 m), rfl⟩) z))) (height_le_iff_walls.2 ⟨le_sup_left,
      fun i => le_sup_of_le_right (le_sup_of_le_left (Finset.le_sup_of_le (mem_univ i) le_rfl)), fun a m => ?_⟩)
  obtain ⟨v, k, b, l, e⟩ := net a m
  refine le_sup_of_le_right (le_sup_of_le_right (Finset.le_sup_of_le (fin.mem_toFinset.2 k) (le_of_eq ?_)))
  have x : ‖Rees.affine b (coord z)‖₊ ≤ ℓ ^ R := (IsUltrametricDist.nnnorm_add_le_max ..).trans (sup_le
    ((nnnorm_algebraMap' ..).trans_le (le_trans (b := 1) ((norm_fst_le b).trans l) (one_le_pow₀ one_lt_ell.le)))
    (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ => (nnnorm_smul ..).trans_le
      (mul_le_of_le_one_of_le ((norm_le_pi_norm b.2 i).trans ((norm_snd_le b).trans l)) (r.1 i))))
  have y : ‖-(ℓ ^ (2 * R + 1) * Rees.affine b (coord z))‖₊ < ‖v (coord z)‖₊ := by
    refine lt_of_lt_of_le ?_ (inv_le_of_inv_le₀ (nnnorm_pos.2 (wall_ne_zero (sub k) z)) ((nnnorm_inv _).ge.trans (r.2 v (sub k))))
    grw [nnnorm_neg, nnnorm_mul, x, nnnorm_pow, nnnorm_ell]
    have := ell_pos
    exact lt_of_eq_of_lt (by rw [inv_pow]; field_simp; ring) (mul_lt_of_lt_one_right (by positivity) (inv_lt_one_of_one_lt₀ one_lt_ell))
  rw [nnnorm_inv, nnnorm_inv, e, sub_eq_add_neg, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm y.ne', max_eq_left y.le]

variable [TopologicalSpace H] [MeasureSpace H]

theorem exists_nef_ge {τ : σ → H → P → ℝ≥0} (w : IsWeight τ) {C} (c : IsCompact C) :
    ∃ μ : σ → H → P → ℝ≥0, IsNef μ ∧ ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ C, ∀ z ∈ region P R, τ i g z ≤ μ i g z := by
  choose n h using fun R => (tendsto_natCast_atTop_atTop.eventually (w.eventually_le R c)).exists
  let f (k : ℕ) (z : P) := ((ℓ : ℝ≥0) ^ (2 - k : ℤ) * height z) ^ n k
  have e (k z) : f k z = (ℓ ^ 2 * height z / ℓ ^ k) ^ n k := by simp [f, zpow_sub₀ ell_pos.ne', div_mul_eq_mul_div, zpow_ofNat]
  have N : Nef ⊥ fun z : P => 1 ⊔ (range (level z + 2)).sup (f · z) := fun R =>
    (NefOn.one.sup (.finsetSup (s := range (R + 2)) (ρ := f) fun k _ => ((Nef.ell _).mul (nef_height ⊥)).pow (n k) R)).congr fun z r => by
      simp only [Pi.sup_apply, Finset.sup_apply, Pi.one_apply]
      refine le_antisymm (sup_le le_sup_left (Finset.sup_le fun k _ => ?_)) (by gcongr; exact level_le.2 r)
      obtain l | l := lt_or_ge k (level z + 2)
      · exact le_sup_of_le_right (Finset.le_sup_of_le (mem_range.2 l) le_rfl)
      refine le_sup_of_le_left (e k z ▸ pow_le_one' (div_le_one_of_le₀ ?_ zero_le) _)
      grw [mem_region_iff_height.1 (level_le.1 le_rfl), ← pow_add]; exact pow_le_pow_right' one_lt_ell.le (by omega)
  refine ⟨_, N.isNef.power .N, fun R => ((Iic R).eventually_all.2 fun R _ => h R).mono fun i h g m z r => ?_⟩
  refine (h _ (mem_Iic.2 (level_le.2 r)) g m z (level_le.1 le_rfl)).trans ?_
  rw [size_natCast, pow_mul]
  refine pow_le_pow_left' (le_sup_of_le_right (Finset.le_sup_of_le (b := level z) (by simp) (e _ z ▸ pow_le_pow_left' ?_ _))) _
  rw [le_div_iff₀ (pow_pos ell_pos _), sq, mul_assoc]; refine mul_le_mul_right ?_ _
  rcases k : level z with _ | R
  · exact one_le_mul one_lt_ell.le (one_le_height z)
  · rw [pow_succ']; exact mul_le_mul_right (le_of_not_ge fun l => by have := level_le.2 (mem_region_iff_height.2 l); omega) _

structure IsIdeal (θ : P → ℝ≥0) : Prop where
  le_one (z) : θ z ≤ 1
  out : ∃ (𝕜 : Coef) (ω : P → ℝ≥0), (∀ z, 0 < ω z) ∧ Nef 𝕜 ω ∧ Nef 𝕜 fun z => ω z * θ z

theorem IsIdeal.pow (h : IsIdeal θ) (n : ℕ) : IsIdeal (θ · ^ n) :=
  ⟨fun z => pow_le_one' (h.1 z) n, let ⟨𝕜, ω, p, a, b⟩ := h.2; ⟨𝕜, ω ^ n, fun z => pow_pos (p z) n, a.pow n, by simpa only [Pi.pow_def, mul_pow] using b.pow n⟩⟩

variable [OpensMeasurableSpace H] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K P H} {w : ℝ}

omit [OpensMeasurableSpace H] in
theorem vanishTo_pow (θ : P → ℝ≥0) (n : ℕ) (t) : L.vanishTo (θ · ^ n) t = L.vanishTo θ (n * t) := by
  apply le_antisymm <;> exact vanish_mono ((eventually_exponent_nat_mul n t).mono fun i e _ z => by rw [e, pow_mul])

theorem vanishTo_sup [Fintype κ] {θ : κ → P → ℝ≥0} (h : ∀ k, IsIdeal (θ k)) {t : κ → ℝ} (o : 0 ≤ w) (l : ∑ k, t k < w) :
    L.vanishTo (fun z => univ.sup (θ · z)) w ≤ L.boxIdeal θ t := fun s ⟨τ, a, b⟩ => by
  classical
  choose 𝕜 ω p n k using fun k => (h k).out
  have N : IsNef fun (_ : σ) (_ : H) z => ∏ k, ω k z := .prod fun k _ => (n k).isNef
  obtain ⟨μ, m, le⟩ := exists_nef_ge (a.div ((IsMetric.prod (s := univ) fun k _ => (n k).isMetric (p k)).power (.expo w))) L.bounded
  have pay := IsNefTimesTwistPower.of_nef m N w
  refine pay.skoda_single (r := fun k _ => θ k) (fun x => ⟨isWeight_of_le_one fun _ => (h x).1, fun _ => (h x).1, .of_nef ?_⟩) o l
    (b.mono fun R => (le R).mono fun i l g m z r => mul_le_mul_left ?_ _) (A := (L.boxIdeal θ t).toAddSubmonoid)
    fun k s h => vanishTo_le_boxIdeal θ t k ⟨_, pay.1, h⟩
  · simpa only [← mul_assoc, prod_erase_mul _ _ (mem_univ x)] using (IsNef.prod (σ := σ) (H := H) (s := univ.erase x) fun k _ => (n k).isNef).mul (k x).isNef
  · exact (div_le_iff₀ (pow_pos (prod_pos fun k _ => p k z) _)).1 (l g (subset_closure m) z r)

theorem vanishTo_le_sup {η η' : P → ℝ≥0} (a : IsIdeal η) (b : IsIdeal η') (h : ∀ z, θ z ≤ η z ⊔ η' z) {t u} (o : 0 ≤ w) (l : t + u < w) :
    L.vanishTo θ w ≤ L.vanishTo η t ⊔ L.vanishTo η' u :=
  (vanishTo_mono (by simpa using h) w).trans ((vanishTo_sup (θ := fun k => bif k then η else η') (t := fun k => bif k then t else u) (Bool.rec b a) o
    (by simpa)).trans_eq iSup_bool_eq)

end SteinbergForms.Lam
