import Gln.GaussianModel.QuaternionForms.Zeros.Limit.Measure
import Gln.GaussianModel.QuaternionForms.Zeros.Limit.CommutingMonomials

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace Variety
open Zeros

variable {E B B' R R' ι ι' κ : Type} [VField E] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] [Fintype κ]
  {Z : Variety B R ι} {y : Pt B} {K : Set (Pt B)} {i : ι} {n n' s s' : ι → ℝ≥0} {m m' c : ℝ≥0} {ψ ψ' : ι → Pt R → ℝ≥0∞} {u f g : Pt R → ℝ≥0∞}

variable [y.IsAnchored]

theorem exists_ladders {J : Type} [Fintype J] {w : J → Pt R → ℝ≥0∞} (j₀ : J) (pos : 0 < m) (first : ∀ x ∈ Z.space y, w j₀ x = m * Z.depth i x)
    (rest : ∀ j ≠ j₀, ∃ c > (0 : ℝ≥0), ∃ f, Z.Coord y f ∧ ∀ x ∈ Z.space y, w j x = c + f x) :
    ∃ (L : J → ℕ → Pt R → ℝ≥0∞) (M : ℕ → ℝ≥0), Tendsto M atTop (𝓝 1) ∧
      (∀ j, Rises (Z.space y) (fun k x => m * L j k x) (w j) ∧ ∀ k, LowerSemicontinuous (L j k)) ∧ ∀ k, ∃ N ≠ (0 : ℕ), ∃ β : J → R,
        Z.Monic {y} i (N * M k) (∑ j, β j) ∧ (∀ j l, Commute (β j) (β l)) ∧ (∀ (x : Pt R) j, x.len (∑ j, β j) ≤ x.len (β j)) ∧
          ∀ j, Z.Between y (fun x => N * L j k x) (fun x => N * L j (k + 1) x) (β j) := by
  classical
  have this j : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ∃ f, Z.Coord y f ∧ (j ≠ j₀ → ∀ x ∈ Z.space y, m * (ε + f x) = w j x) := by
    by_cases o : j = j₀
    · exact .of_forall fun _ => ⟨_, .zero, by simp [o]⟩
    obtain ⟨c, p, f, k, e⟩ := rest j o
    filter_upwards [Ioc_mem_nhdsGT (div_pos p pos)] with ε l
    obtain ⟨d, rfl⟩ := exists_add_of_le ((le_div_iff₀' pos).1 l.2)
    exact ⟨_, ((Coord.const d).add k).const_mul m⁻¹, fun _ x s => by simp [e x s, mul_add, pos.ne', ENNReal.mul_inv_cancel_left, add_assoc]⟩
  obtain ⟨ε, (p : 0 < ε), q⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 this)).exists
  choose f coord e using q
  choose l r ladder using fun j => (coord j).exists_ladder
  obtain ⟨s, sm, -, st⟩ := exists_seq_strictMono_tendsto' p
  obtain ⟨ξ, n, t, h⟩ := Z.exists_params i
  have d : Z.IsDivisor y ξ := ⟨fun j => (h j).2.1 y, fun j x _ => (h j).2.2 x⟩
  refine ⟨fun j k x => if j = j₀ then x.len (ξ (2 * k)) else s k + l j k x, fun k => n (2 * k + 1),
    t.comp (tendsto_atTop_mono (fun k => show k ≤ _ by omega) tendsto_id), fun j => ?_, fun k => ?_⟩
  · by_cases o : j = j₀ <;> simp only [o, ite_true, ite_false]
    · refine ⟨(d.rises.const_mul m).congr fun x s => ?_, fun _ => Pt.lowerSemicontinuous_len _⟩
      refine (congrArg _ (iSup_eq_of_tendsto (monotone_nat_of_le_succ fun j => ((h j).2.2 x).len_le) ?_)).trans (first x s).symm
      simpa [(h _).1.len_eq] using ENNReal.Tendsto.mul_const (b := Z.depth i x) (ENNReal.tendsto_coe.2 t) (by simp)
    · exact ⟨(((rises_of_tendsto (f := fun k _ => s k) (fun _ _ k => ENNReal.coe_le_coe.2 (sm k.lt_succ_self).le) fun _ _ =>
        ENNReal.tendsto_coe.2 st).add (r j)).const_mul m).congr (e j o), fun k => lowerSemicontinuous_const.add (ladder j k).1⟩
  obtain ⟨N, o, b⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun j => (ladder j k).2)).exists
  choose b q using b
  obtain ⟨ϖ, pos, c⟩ := exists_between_alg (Z := Z) (y := y) (mul_lt_mul_of_pos_left (sm k.lt_succ_self) (show (0 : ℝ≥0) < N by positivity))
  obtain ⟨β, monic, comm, le, b₁, b₂⟩ := exists_monomials j₀ ((h _).1.isPow (isPow_tensorPower default N _) o) ((d.between k).isPow (isPow_tensorPower ..)) pos c q
  refine ⟨N, o, β, monic, comm, le, fun j => ?_⟩
  by_cases o : j = j₀
  · simpa only [o, ite_true] using b₁
  · simpa [o, mul_add] using b₂ j o

theorem walls (h : ∀ i, Z.Proper y i (n i) (ψ i)) {J : Type} [Finite J] {w : J → Pt R → ℝ≥0∞} (j₀ : J)
    (first : ∀ x ∈ Z.space y, w j₀ x = n i * Z.depth i x)
    (rest : ∀ j ≠ j₀, ∃ c > (0 : ℝ≥0), ∃ f, Z.Coord y f ∧ ∀ x ∈ Z.space y, w j x = c + f x) (e : ∀ x ∈ Z.space y, ψ i x = ⨅ j, w j x) :
    ∀ᵐ x ∂Z.zeros y ψ, ∀ j, UpperSemicontinuousWithinAt (w j) (Z.space y) x → w j x ≠ ∞ → ∃ l ≠ j, w l x ≤ w j x := by
  classical
  have := Fintype.ofFinite J
  have pos := (h i).pos
  obtain ⟨L, M, t, r, q⟩ := exists_ladders j₀ pos first rest
  choose N o β monic comm le b using q
  have cancel k (z : ℝ≥0∞) : (n i / N k : ℝ≥0) * (N k * z) = n i * z := by
    rw [← mul_assoc, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, div_mul_cancel₀ _ (by simpa using o k)]
  have rises : Rises (Z.space y) (fun k x => ⨅ j, n i * L j k x) (ψ i) := fun x s =>
    ⟨fun _ _ l => iInf_mono fun j => ((r j).1 x s).1 l, by simp only [iSup_iInf_of_monotone fun j => ((r j).1 x s).1, ((r _).1 x s).2, e x s]⟩
  let A₀ : Z.Approx {y} i (n i) (ψ i) := by
    refine ⟨_, fun k => n i / N k, _, monic, by simpa [← mul_assoc, o] using t.const_mul (n i), rises.squeeze fun k x s => ⟨?_, le_iInf fun j => ?_⟩⟩
    · have : Nonempty J := ⟨j₀⟩
      obtain ⟨j, l⟩ := Finite.exists_min (L · k x)
      refine iInf_le_of_le j ((cancel k _).ge.trans (mul_le_mul_right (EReal.coe_ennreal_le_coe_ennreal_iff.1 ?_) _))
      rw [← Pt.len_hom, ← ell_eq_len (𝒪.v_nonneg _), ← 𝒪.incl_apply, map_sum, map_sum]
      exact (le_v_sum fun j' _ => (EReal.coe_ennreal_le_coe_ennreal_iff.2 (mul_le_mul_right (l j') _)).trans ((b k j').le_v x s)).trans (v_le_ell _)
    · exact (mul_le_mul_right ((le k x j).trans ((b k j).len_le x s)) _).trans (cancel ..).le
  obtain ⟨A, same⟩ : ∃ A : ∀ i, Z.Approx {y} i (n i) (ψ i), A i = A₀ := ⟨update (fun i => (exists_approx (h i)).some) i A₀, update_self ..⟩
  filter_upwards [ae_mem_space, Measure.support_mem_ae_of_regular] with x s supp j usc fin
  by_contra! less
  obtain ⟨c, lo, hi⟩ : ∃ c, w j x < c ∧ ∀ l ≠ j, c < w l x := by
    simpa using exists_between ((Finset.lt_inf_iff (s := {j}ᶜ) (f := (w · x)) fin.lt_top).2 (by simpa using less)) |>.imp fun c k =>
      And.intro k.1 ((Finset.lt_inf_iff k.2.lt_top).1 k.2)
  obtain ⟨k₀, big⟩ := (eventually_all.2 fun l => eventually_imp_distrib_left.2 fun o => ((r l).1.tendsto s).eventually_const_lt (hi l o)).exists
  obtain ⟨U, near, op, mem⟩ := eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1 (usc c lo)).and (eventually_all.2 fun l =>
    eventually_imp_distrib_left.2 fun o => (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp_lowerSemicontinuous ((r l).2 k₀)
      (fun _ _ l => mul_le_mul_right l _) x c (big l o)))
  refine Measure.subset_compl_support_of_isOpen op (Approx.zeros_null A h op ((eventually_ge_atTop k₀).mono fun k late => ?_)) mem supp
  choose a d₁ l₁ using fun j => (b k j).below
  choose a' d₂ l₂ using fun j => (b k j).above
  refine measure_eq_zero_iff_ae_notMem.2 (Measure.ae_smul_measure ?_ _)
  filter_upwards [ae_mem_space_common fun i => (A i).monic k,
    ae_walls_common (i := i) (fun i => (A i).monic k) (congrArg (·.a k) same) (comm k) d₁ d₂ j] with z s wall m
  refine ((near z m).1 s).not_ge (le_trans ?_ ((r j).1.le (k + 1) s))
  have := o k
  grw [← cancel k, ← l₂ j z s, ← wall]
  simp only [ENNReal.mul_iInf_of_ne (ENNReal.coe_ne_zero.2 (show n i / N k ≠ 0 by positivity)) ENNReal.coe_ne_top, le_iInf_iff]
  intro l o
  grw [← l₁ l z s, cancel]
  exact ((near z m).2 l o).le.trans (((r l).1 z s).1 late)

theorem ae_depth_eq (h : ∀ i, Z.Proper y i (n i) (ψ i)) (o : n i = 1) (p : 0 < c) (e : ∀ x, ψ i x = min (Z.depth i x) c) :
    ∀ᵐ x ∂Z.zeros y ψ, Z.depth i x = c := by
  filter_upwards [walls (i := i) h (w := fun b : Bool => if b then Z.depth i else fun _ => c) true (by simp [o])
    (fun _ q => ⟨c, p, _, .zero, by simp [q]⟩) fun x _ => by simp [e, iInf_bool_eq]] with x w
  have a : Z.depth i x ≤ c := by simpa using w false upperSemicontinuousWithinAt_const (by simp)
  exact a.antisymm (by simpa using w true (Z.continuous_depth i).continuousWithinAt.upperSemicontinuousWithinAt (ne_top_of_le_ne_top (by simp) a))

theorem ae_le_depth (h : ∀ i, Z.Proper y i (n i) (ψ i)) (l : ∀ x ∈ Z.space y, n i * min (Z.depth i x) c ≤ ψ i x) :
    ∀ᵐ x ∂Z.zeros y ψ, c ≤ Z.depth i x := by
  classical
  obtain rfl | p := eq_zero_or_pos c
  · simp
  have k : Z.Proper y i 1 _ := isProper_min p
  have h' := proper_update (fun j _ => h j) k
  refine (ae_eq_of_ae_le_of_lintegral_le (f := fun x => min (Z.depth i x) c) (g := fun _ => c) (.of_forall fun _ => min_le_right ..)
    (ne_top_of_le_ne_top (by simp [ENNReal.mul_eq_top]) (lintegral_mono fun _ => min_le_right ..)) aemeasurable_const ?_).mono fun _ => min_eq_right_iff.1
  have := reciprocity (fun j _ => h j) k (h i)
  rw [update_eq_self] at this
  refine le_trans ?_ ((lintegral_mono_ae (f := fun _ => n i * c) ?_).trans this.ge)
  · rw [lintegral_const, lintegral_const, zeros_univ h, zeros_univ h', Finset.prod_update_of_mem (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    push_cast; apply le_of_eq; ring
  · filter_upwards [ae_mem_space, ae_depth_eq (i := i) h' (by simp) p (by simp)] with x s e
    simpa [e] using l x s

theorem support_zeros (h : ∀ i, Z.Proper y i (n i) (ψ i)) : (Z.zeros y ψ).support ⊆ Z.space y := fun _ m =>
  ⟨Measure.support_subset_of_isClosed (isClosed_singleton.preimage (Pt.continuous_comap Z.alg)) (ae_mem_space.mono fun _ s => s.1) m, fun i =>
    let ⟨_, p, l⟩ := (h i).exists_le
    (ENNReal.coe_pos.2 p).trans_le (Measure.support_subset_of_isClosed (isClosed_le continuous_const (Z.continuous_depth i)) (ae_le_depth h l) m)⟩

theorem gauss_univ (p : ∀ i, 0 < s i) : Z.gauss y s univ = 1 := (zeros_univ fun i => isProper_min (p i)).trans (by simp)

theorem ae_depth_gauss (p : ∀ i, 0 < s i) : ∀ᵐ x ∂Z.gauss y s, ∀ i, Z.depth i x = s i :=
  ae_all_iff.2 fun i => ae_depth_eq (fun i => isProper_min (p i)) rfl (p i) fun _ => rfl

theorem lintegral_gauss_le (p : ∀ i, 0 < s i) (q : ∀ i, 0 < s' i) (k : IsPot (Z.space y) u) :
    ∫⁻ x, u x ∂Z.gauss y s ≤ (∏ i, max 1 (s i / s' i) : ℝ≥0) * ∫⁻ x, u x ∂Z.gauss y s' := by
  have o i : 0 < max 1 (s i / s' i) := by positivity
  refine (lintegral_zeros_mono (fun i => isProper_min (p i)) (fun i => (isProper_min (q i)).const_mul (o i)) (fun i x _ => ?_) k).trans ?_
  · rw [mul_min]
    refine min_le_min (le_mul_of_one_le_left' (by simp)) ?_
    norm_cast; exact (div_le_iff₀ (q i)).1 (le_max_right ..)
  · rw [zeros_mul (fun i => isProper_min (q i)) o, lintegral_smul_measure]; rfl

theorem continuousAt_integral_gauss (p : ∀ i, 0 < s i) {f : Pt R → ℝ} (c : Continuous f) : ContinuousAt (fun s => ∫ x, f x ∂Z.gauss y s) s := by
  refine Pt.tendsto_integral (fun u b => ?_) c
  have le {s s'} (p : ∀ i, 0 < s i) (q : ∀ i, 0 < s' i) : ∫ x, u x ∂Z.gauss y s ≤ (∏ i, max 1 (s i / s' i : ℝ)) * ∫ x, u x ∂Z.gauss y s' := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ((b.isContinuousPotential₂ (K := univ)).integrable (by simp)).lintegral_lt_top.ne)
      (lintegral_gauss_le (Z := Z) (y := y) p q b.isContinuousPotential₂.isPot)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at this
    simpa [integral_basic b] using this
  have near : ∀ᶠ r in 𝓝 s, ∀ i, 0 < r i := eventually_all.2 fun i => (continuous_apply i).continuousAt.eventually (lt_mem_nhds (p i))
  have o i : (s i : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 (p i).ne'
  have t i : Tendsto (fun r : ι → ℝ≥0 => (r i : ℝ)) (𝓝 s) (𝓝 (s i)) := Continuous.tendsto (by fun_prop) _
  have t₁ := tendsto_finsetProd .univ fun i _ => (tendsto_const_nhds (x := 1)).max ((tendsto_const_nhds (x := (s i : ℝ))).div (t i) (o i))
  have t₂ := tendsto_finsetProd .univ fun i _ => (tendsto_const_nhds (x := 1)).max ((t i).div_const (s i : ℝ))
  simp only [div_self (o _), max_self, Finset.prod_const_one] at t₁ t₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_const_nhds.div t₁ one_ne_zero).trans_eq (congrArg _ (div_one _)))
    ((t₂.mul_const _).trans_eq (congrArg _ (one_mul _))) (near.mono fun _ q => (div_le_iff₀' (by positivity)).2 (le p q)) (near.mono fun _ q => le q p)

end Variety
end QuaternionForms
