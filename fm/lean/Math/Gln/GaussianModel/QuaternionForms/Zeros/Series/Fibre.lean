import Gln.GaussianModel.QuaternionForms.Zeros.Series.Model
import Gln.GaussianModel.QuaternionForms.Zeros.Series.Evaluation
import Gln.GaussianModel.QuaternionForms.Zeros.Limit.Theorems
import Gln.GaussianModel.QuaternionForms.Length.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Products SeriesFamily
open scoped ENNReal NNReal

variable {E R ι κ α : Type} [VField E] [NRing R] [Fintype ι] [Countable κ]

instance SeriesFamily.hasConst_int : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩

def SeriesFamily.fibre (F : SeriesFamily (𝒪 E) ι κ) (z : ι → Scalar E) : Act F.Alg (𝒪 E) := (evalAt z).toAct.comp F.variety.act

namespace Products

theorem eventually_integral [HasConst R] {l : Filter α} [CountableInterFilter l] {μ : α → Measure (Pt R)} {ν : Measure (Pt R)}
    [∀ z, IsProbabilityMeasure (μ z)] [IsProbabilityMeasure ν] {K} (k : Pt.Anchored K) (m : ∀ z, ∀ᵐ x ∂μ z, x ∈ K) (n : ∀ᵐ x ∂ν, x ∈ K)
    (h : ∀ b C, (∀ x ∈ K, Within 0 C (x b)) → ∀ᶠ z in l, ∫⁻ x, x.len b ∂μ z = ∫⁻ x, x.len b ∂ν) {u : Pt R → ℝ} (c : Continuous u) :
    ∀ᶠ z in l, ∫ x, u x ∂μ z = ∫ x, u x ∂ν := by
  have int {u : Pt R → ℝ} (c : Continuous u) (μ : Measure (Pt R)) [IsFiniteMeasure μ] : Integrable u μ :=
    c.integrable_of_hasCompactSupport (.of_compactSpace u)
  have near {u : Pt R → ℝ} (c : Continuous u)
      (h : ∀ ε > 0, ∃ w : Pt R → ℝ, Measurable w ∧ (∀ x ∈ K, |u x - w x| ≤ ε) ∧ ∀ᶠ z in l, ∫ x, w x ∂μ z = ∫ x, w x ∂ν) :
      ∀ᶠ z in l, ∫ x, u x ∂μ z = ∫ x, u x ∂ν := by
    choose w p q r using fun n : ℕ => h _ (Nat.one_div_pos_of_nat (n := n))
    have t (μ : Measure (Pt R)) [IsProbabilityMeasure μ] (m : ∀ᵐ x ∂μ, x ∈ K) : Tendsto (fun n => ∫ x, w n x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
      have i : Integrable (u - w n) μ := .of_bound (c.measurable.sub (p n)).aestronglyMeasurable _ (m.mono (q n))
      rw [norm_sub_rev, ← integral_sub (int c μ) (by simpa using (int c μ).sub i)]
      simpa using norm_integral_le_of_norm_le_const (f := fun x => u x - w n x) (m.mono (q n))
    filter_upwards [eventually_countable_forall.2 r] with z e
    exact tendsto_nhds_unique ((t _ (m z)).congr e) (t ν n)
  have pot {u : Pt R → ℝ} (p : IsBasicPotential u) : ∀ᶠ z in l, ∫ x, u x ∂μ z = ∫ x, u x ∂ν := near p.continuous fun ε q => by
    obtain ⟨b, C, w, e⟩ := p.isContinuousPotential₂.exists_len k subset_rfl q
    have fin x (m : x ∈ K) : x.len b < ∞ := (e x m).2.trans_lt ENNReal.ofReal_lt_top
    refine ⟨fun x => (x.len b).toReal, by fun_prop, fun x m => ?_, (h b C w).mono fun z e => ?_⟩
    · have := (ENNReal.ofReal_le_iff_le_toReal (fin x m).ne).1 (e x m).1
      have := ENNReal.toReal_le_of_le_ofReal (add_nonneg (p.nonneg x) q.le) (e x m).2
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [integral_toReal (by fun_prop) ((m z).mono fin), integral_toReal (by fun_prop) (n.mono fin), e]
  refine near c fun ε q => ?_
  obtain ⟨f, g, p, q, e⟩ := Pt.exists_sub_near c q
  refine ⟨fun x => f x - g x, (p.continuous.sub q.continuous).measurable, fun x _ => e x, ?_⟩
  filter_upwards [pot p, pot q] with z a b
  rw [integral_sub (int p.continuous _) (int q.continuous _), integral_sub (int p.continuous _) (int q.continuous _), a, b]

theorem len_le_of_dvd {x : Pt R} {a b : R} (h : x.hom a ∣ x.hom b) : x.len a ≤ x.len b := by
  obtain ⟨c, e⟩ := h
  simp [← Pt.len_hom, e, len_mul]

theorem min_le_len {a b : R} (p : ∀ g : 𝔖, g • a = a) (q : ∀ g : 𝔖, g • b = b) (c : R) (x : Pt R) : min (x.len a) (x.len b) ≤ x.len (a + b * c) := by
  obtain e | ⟨s, w, k, -⟩ := scalar_cases (fixed_at p x)
  · exact min_le_of_right_le (len_le_of_dvd (by simp [show x.hom a = 0 from 𝒪.ext e]))
  have d {a b : 𝒪 x.Field} {s} (w : Within s s a.val) (l : s ≤ v b.val) : a ∣ b := let ⟨c, p, e⟩ := w.divides l; ⟨.mk c p, 𝒪.ext e⟩
  obtain l | l := le_or_gt (s : EReal) (v (x b))
  · exact min_le_of_left_le (len_le_of_dvd (by simpa using (d w l).mul_right _))
  obtain e | ⟨r, w, e, -⟩ := scalar_cases (fixed_at q x)
  · simp [e] at l
  · exact min_le_of_right_le (len_le_of_dvd (by simpa using dvd_add (d w (e ▸ k ▸ l.le)) (dvd_mul_right _ _)))

section
variable {Z : Variety (𝒪 E) R ι} {i : ι} {t : R} {a : ι → R} {s n : ℝ≥0} {c : 𝒪 E}

theorem monic_ground (h : Z.Param i n t) (p : 0 < s) (e : v c.val = (s : ℝ)) (γ) : Z.Monic {.ground E} i n (t + Z.alg c * γ) :=
  ⟨t, c, γ, h, ⟨s, p, by simp [Pt.ground, e]⟩, rfl⟩

theorem len_above {x : Pt R} (m : x ∈ Pt.above Z.alg) (f : ∀ g : 𝔖, g • c = c) (e : v c.val = (s : ℝ)) : x.len (Z.alg c) = s := by
  rw [Pt.len_of_above m, len_scalar fun g => by rw [← 𝒪.coe_smul, f], e]; simp

theorem eventually_common [DecidableEq ι] (h : ∀ j, Z.Monic {.ground E} j 1 (a j)) (ht : Z.Param i 1 t) (ft : ∀ g : 𝔖, g • t = t) (p : 0 < s)
    {γ : R} (form : a i = t + Z.alg c * γ) (fc : ∀ g : 𝔖, g • c = c) (vc : v c.val = (s : ℝ))
    (la : ∀ x ∈ Pt.above Z.alg, x.len (a i) = min (x.len t) s) {ζ : α → 𝒪 E}
    (fix : ∀ z (g : 𝔖), g • ζ z = ζ z) (val : ∀ z, v (ζ z).val = (s : ℝ)) (sub : Pairwise fun z w => v (ζ z - ζ w).val = (s : ℝ))
    {u : Pt R → ℝ} (cont : Continuous u) :
    ∀ᶠ z in cocountable, ∫ x, u x ∂Z.common (.ground E) (update a i (t - Z.alg (ζ z))) = ∫ x, u x ∂Z.common (.ground E) a := by
  have := Z.hasConst
  have : CountableInterFilter (cocountable : Filter α) := CardinalInterFilter.toCountableInterFilter _ Cardinal.aleph0_lt_aleph_one
  have up {n β} (k : Z.Monic {.ground E} i n β) j : Z.Monic {.ground E} j (update (1 : ι → ℝ≥0) i n j) (update a i β j) := by
    by_cases e : j = i <;> simp [e, k, h]
  have lin z : Z.Monic {.ground E} i 1 (t - Z.alg (ζ z)) := by simpa [sub_eq_add_neg] using monic_ground ht p (val z) (-1)
  have above {n : ι → ℝ≥0} {a : ι → R} (h : ∀ j, Z.Monic {.ground E} j (n j) (a j)) : ∀ᵐ x ∂Z.common (.ground E) a, x ∈ Pt.above Z.alg :=
    (Variety.isCommon_common (y := .ground E) h).comap
  have prob z : IsProbabilityMeasure (Z.common (.ground E) (update a i (t - Z.alg (ζ z)))) := ⟨by simp [Variety.common_univ (up (lin z))]⟩
  have : IsProbabilityMeasure (Z.common (.ground E) a) := ⟨by simp [Variety.common_univ h]⟩
  refine eventually_integral (Pt.anchored_above Z.alg) (fun z => above (up (lin z))) (above h) (fun b C w => ?_) cont
  obtain ⟨N, big⟩ := Archimedean.arch C (show (0 : ℝ) < s from p)
  obtain ⟨δ, row⟩ := Pt.exists_row (t ^ (N + 1)) (Z.alg c * b)
  have par N : Z.Param i ((N : ℕ) + 1) (t ^ (N + 1)) := by
    induction N with
    | zero => simpa
    | succ N k => simpa [pow_succ _ (N + 1)] using k.mul ht (Apart.of_fixed ft).symm
  have mon := mul_assoc (Z.alg c) b δ ▸ monic_ground (par N) p vc (b * δ)
  generalize eβ : t ^ (N + 1) + Z.alg c * b * δ = β at mon row
  have shift {n : ι → ℝ≥0} {a : ι → R} (h : ∀ j, Z.Monic {.ground E} j (n j) (a j)) {c' γ} (form : a i = t + Z.alg c' * γ) (e : v c'.val = (s : ℝ))
      [IsProbabilityMeasure (Z.common (.ground E) a)] : ∫⁻ x, x.len β ∂Z.common (.ground E) a = s + ∫⁻ x, x.len b ∂Z.common (.ground E) a := by
    refine (lintegral_congr_ae (g := fun x : Pt R => s + x.len b) ?_).trans (by simp [lintegral_add_left])
    filter_upwards [above h, Variety.ae_le_len_common (s := s) h form ((Pt.v_pt _).trans e).ge
      (.of_dvd (.of_fixed ft) (.of_fixed ft) (.of_fixed ft) dvd_rfl)] with x m l
    rw [← len_above m fc vc, ← Pt.len_mul]
    refine (len_le_of_dvd (row _ x.hom).2).antisymm (len_le_of_dvd ?_)
    have le : (s : ℝ) ≤ v (x t) := by
      obtain e | ⟨r, -, e, k⟩ := scalar_cases (fixed_at ft x)
      · simp [e]
      · rw [← Pt.len_hom, k] at l
        exact e ▸ EReal.coe_le_coe ((ENNReal.ofReal_le_ofReal_iff'.1 l).resolve_right (not_le.2 p))
    obtain ⟨d, o, e⟩ := (((Pt.within_of_above m).2 (within_scalar (fun g => by rw [← 𝒪.coe_smul, fc]) vc)).mul (w x m)).divides
      (le_v_of_le (le_v_pow le (N + 1)) (by simp at big ⊢; linarith))
    rw [← eβ, map_add, map_mul _ _ δ]
    exact dvd_add ⟨.mk d o, 𝒪.ext (by simpa using e)⟩ (dvd_mul_right ..)
  have : IsFiniteMeasure (Z.common (.ground E) (update a i β)) := ⟨Variety.common_univ (up mon) ▸ ENNReal.coe_lt_top⟩
  have fz z (g : 𝔖) : g • Z.alg (ζ z) = Z.alg (ζ z) := by rw [← map_smul, fix]
  have fl z (g : 𝔖) : g • (t - Z.alg (ζ z)) = t - Z.alg (ζ z) := by rw [smul_sub, ft, fz]
  have few := Measure.countable_meas_pos_of_disjoint_iUnion (μ := Z.common (.ground E) (update a i β))
    (As := fun z => Pt.above Z.alg ∩ {x | s < x.len (t - Z.alg (ζ z))})
    (fun z => (Pt.isClosed_above _).measurableSet.inter (measurableSet_lt measurable_const (by fun_prop))) fun z w n =>
      disjoint_left.2 fun x a b => ((lt_min b.2 a.2).trans_le (min_le_len (fl w) (fl z) (-1) x)).ne' <|
        .trans (by simp) (len_above a.1 (by simp [smul_sub, fix]) (sub n))
  filter_upwards [mem_cocountable.2 (few.mono (compl_compl _).le)] with z o
  rw [← ENNReal.add_right_inj (ENNReal.coe_ne_top (r := s)), ← shift h form vc, ← shift (up (lin z)) (γ := -1) (by simp [sub_eq_add_neg]) (val z),
    Variety.common_symm h mon, Variety.common_symm (up (lin z)) mon, update_idem, update_self]
  refine lintegral_congr_ae ?_
  filter_upwards [above (up mon), measure_eq_zero_iff_ae_notMem.1 (nonpos_iff_eq_zero.1 (not_lt.1 o))] with x m k
  have l : x.len (t - Z.alg (ζ z)) ≤ s := not_lt.1 fun h => k ⟨m, h⟩
  rw [la x m]
  rw [← len_above m (fix z) (val z)] at l ⊢
  exact (le_min (by simpa [l] using min_le_len (fl z) (fz z) 1 x) l).antisymm (by simpa [sub_eq_add_neg] using min_le_len ft (fz z) (-1) x)

end

variable [VComplete E] (F : SeriesFamily (𝒪 E) ι κ) {z : ι → Scalar E}

theorem common_fibre (p : ∀ i, 0 < v (algebraMap _ E (z i))) {a : ι → F.Alg} (h : ∀ i, F.variety.Monic {.ground E} i 1 (a i))
    (e : ∀ i, a i = F.var i - F.variety.alg (evalAt z (.X i))) : F.variety.common (.ground E) a = (F.fibre z).measure := by
  have := F.variety.hasConst
  have fix i (g : 𝔖) : g • a i = a i := by simp only [e, smul_sub, smul_var, ← map_smul, Series.copy_X]
  have act i : F.variety.act (a i) = .X i - .C (evalAt z (.X i)) := by rw [e, map_sub, act_var, F.variety.act_alg (by apart)]
  refine Pt.measure_ext_len (Pt.anchored_above F.variety.alg) (Variety.isCommon_common h).comap (mem_of_superset Measure.support_mem_ae_of_regular
    (Act.support_subset_above (z := F.variety.act) fun c q => by simp [fibre, F.variety.act_alg q, evalAt_C p])) fun b _ _ => ?_
  obtain ⟨g, q⟩ := exists_apart_copy b F.variety.act
  simp only [← Pt.len_smul _ g (a := b)]
  generalize g • b = b at q
  rw [fibre, ← Act.len_apply (by apart), Variety.lintegral_len_common h (fun i _ _ => .of_fixed (fix i)) (fun i => .of_fixed (fix i))
    (fun i => (Apart.of_fixed (fix i)).symm) q (φ := .id _) rfl, Variety.length, iSup_insert, iSup_range, ← Len_top_img]
  simp only [NHom.series_id, act]
  have rem f := mem_iSup_img.2 (sub_evalAt p f)
  rw [Len.along_eq_pull le_top fun f _ => ⟨_, Submodule.mem_sup_right (rem f)⟩]
  congr 1
  refine le_antisymm (fun c m => ?_) (img_le.2 (mem_img_sup.2 ⟨1, by simpa using neg_mem (rem (F.variety.act b))⟩))
  obtain ⟨x, m⟩ := mem_img_sup.1 ((RIdeal.mem_pull _).1 m)
  obtain ⟨y, m⟩ := mem_iSup_img.1 m
  exact mem_img.2 ⟨evalAt z x, by simpa [evalAt_C p, sub_eq_zero] using congrArg (evalAt z) m⟩

end Products

variable [VComplete E] (F : SeriesFamily (𝒪 E) ι κ) {s : ι → ℝ≥0} {Λ : ι → Set (Scalar E)}

theorem SeriesFamily.exists_fibre (p : ∀ i, 0 < s i) (h : ∀ i, IsCircle (s i) (Λ i)) {U : Set (Pt F.Alg → ℝ)} (c : U.Countable)
    (k : ∀ u ∈ U, Continuous u) :
    ∃ z : ι → Scalar E, (∀ i, z i ∈ Λ i) ∧ ∀ u ∈ U, ∫ x, u x ∂F.variety.gauss (.ground E) s = ∫ x, u x ∂(F.fibre z).measure := by
  classical
  have := F.variety.hasConst
  have pos i (z : Λ i) : 0 < v (algebraMap _ E z.1) := (h i).v_eq _ z.2 ▸ EReal.coe_pos.2 (p i)
  let ζ i (z : Λ i) : 𝒪 E := .mk _ (pos i z).le
  have fix i z (g : 𝔖) : g • ζ i z = ζ i z := 𝒪.ext (smul_scalar g _)
  have val i z : v (ζ i z).val = (s i : ℝ) := (h i).v_eq _ z.2
  have z₀ i : Λ i := (Set.Infinite.nonempty fun f => (h i).uncountable f.countable).to_subtype.some
  choose γ row using fun i => Pt.exists_row (F.var i) (F.variety.alg (ζ i (z₀ i)))
  let b i := F.var i + F.variety.alg (ζ i (z₀ i)) * γ i
  have len i x (m : x ∈ Pt.above F.variety.alg) : x.len (b i) = min (x.len (F.var i)) (s i) := by
    rw [← len_above m (fix i (z₀ i)) (val ..)]
    exact (le_min (len_le_of_dvd (row i _ x.hom).1) (len_le_of_dvd (row i _ x.hom).2)).antisymm
      (min_le_len (by simp) (fun g => by rw [← map_smul, fix]) _ x)
  have step (S : Finset ι) : ∃ a : ι → F.Alg, (∀ i, F.variety.Monic {.ground E} i 1 (a i)) ∧ (∀ i ∉ S, a i = b i) ∧
      (∀ i ∈ S, ∃ z, a i = F.var i - F.variety.alg (ζ i z)) ∧
      ∀ u ∈ U, ∫ x, u x ∂F.variety.gauss (.ground E) s = ∫ x, u x ∂F.variety.common (.ground E) a := by
    induction S using Finset.induction with
    | empty =>
      have m i := monic_ground (F.param_var i) (p i) (val i (z₀ i)) (γ i)
      refine ⟨b, m, by simp, by simp, fun u _ => ?_⟩
      rw [Variety.gauss, Variety.zeros_eq_common (fun i => isProper_min (p i)) m fun i x o => F.depth_eq i x ▸ len i x o.1]
    | insert i S o ih =>
      obtain ⟨a, m, old, new, e⟩ := ih
      have few := c.biUnion fun u hu => mem_cocountable.1 (eventually_common m (F.param_var i) (by simp) (p i) (old i o) (fix i _) (val ..)
        (old i o ▸ len i) (fix i) (val i) (fun z w n => (h i).v_sub z.2 w.2 (Subtype.coe_ne_coe.2 n)) (k u hu))
      obtain ⟨z, good⟩ := (ne_univ_iff_exists_notMem _).1 fun e => (h i).uncountable (countable_univ_iff.1 (e ▸ few))
      refine ⟨update a i (F.var i - F.variety.alg (ζ i z)), fun j => ?_, by simp +contextual [old], fun j n => ?_,
        fun u hu => (e u hu).trans (not_not.1 fun n => good (mem_biUnion hu n)).symm⟩ <;> obtain rfl | ne := eq_or_ne j i
      · simpa [sub_eq_add_neg] using monic_ground (F.param_var j) (p j) (val j z) (-1)
      · simpa [ne] using m j
      · exact ⟨z, by simp⟩
      · rw [update_of_ne ne]; exact new j (by simpa [ne] using n)
  obtain ⟨a, m, -, new, e⟩ := step .univ
  choose z new using fun i => new i (Finset.mem_univ i)
  refine ⟨fun i => z i, fun i => (z i).2, ?_⟩
  rwa [← common_fibre F (fun i => pos i (z i)) m fun i => by rw [new, 𝒪.ext (d := ζ i (z i)) (evalAt_X (fun i => pos i (z i)) i)]]

end QuaternionForms
