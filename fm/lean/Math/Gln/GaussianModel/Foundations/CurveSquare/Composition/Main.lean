import Gln.GaussianModel.Foundations.CurveSquare.Composition.LowerBound
import Gln.GaussianModel.Foundations.CurveSquare.Composition.Chain

noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology MeasureTheory Finset GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {φ φ' : Z → ℝ} {c q : ℝ} {m M : ℕ} [C.Wide]

variable (C) in
theorem exists_leaves : ∃ (F : Factor C) (F' : ℕ → Factor C), F.width = 1 ∧ (∀ j, ∃ g, F.Copy (F' j) g) ∧ Pairwise fun i j => Disjoint (F' i).sites (F' j).sites := by
  obtain ⟨F, e, k⟩ := Square.Wide.out (C := C) one_pos
  choose G k using k
  obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty F.countable Set.countable_empty (by simp)
  exact ⟨F, fun j => G (g j), by simpa using e, fun j => ⟨_, k _⟩, by simpa only [(k _).sites] using c.pairwise⟩

namespace Setting
variable (s : Setting C) {F : Factor C}

theorem sum_move : (∑ i, s.weight F i • s.move F i).2 = (ht (F.K s.φ), ht (F.K (s.ψ s.r))) := by
  have e {X Y : L.Sub Unit} (q : IsSubbundlePair X Y) : (rk Y - rk X) * ⨍ x, x ∂slopes X Y = ht X - ht Y := by
    rw [← slopes_univ q, ← integral_slopes q]; exact measure_smul_average ..
  simp only [Fintype.sum_option, weight, move, Prod.smul_mk, smul_eq_mul, fun i => e (s.cell F i).isSubbundlePair_of_cell, Prod.snd_add, Prod.snd_sum, ← prod_mk_sum,
    ← sum_range fun i => ht (F.K (s.ψ (i + 1))) - ht (F.K (s.ψ i)), sum_range_sub fun i => ht (F.K (s.ψ i))]
  simpa [s.zero] using e (isSubbundlePair_top (F.bundle_kernel_of_finite s.fin))

variable (one : F.width = 1) (e : mass s.φ + mass (s.ψ s.r) = q) (q₁ : q < 1)
include one e q₁

theorem weight_eq : s.weight F = fun i => i.elim (mass s.φ) fun i => mass (s.ψ (i + 1)) - mass (s.ψ i) := by
  have r {φ} (f : C.Fin φ) (l : mass φ ≤ 1) : rk (F.K φ) = 1 - mass φ := by simpa [one, l] using F.rk_K f.profile
  have r' {i} (l : i ≤ s.r) := r (s.fin_ψ i) (by linarith [mass_nonneg s.fin.profile, mass_mono (s.fin_ψ _).profile (s.fin_ψ _).profile (s.mono l)])
  ext (_ | i)
  · simp [weight, r s.fin (by linarith [mass_nonneg (s.fin_ψ s.r).profile])]
  · simp [weight, r' i.2, r' i.2.le]

theorem compare [C.Subadditive] [C.Flat] {F' : ℕ → Factor C} (copy : ∀ j, ∃ g, F.Copy (F' j) g) (dF : Pairwise fun i j => Disjoint (F' i).sites (F' j).sites)
    (q₀ : 0 < q) (m₀ : 0 < m) (M₀ : 0 < M) {v w : ℝ} (hv : v = q / m) (hw : w = q * M)
    (near : ∀ᶠ k in 𝓝 (s.weight F), 0 ≤ k → let x := ∑ i, k i • s.move F i; IsOpenProfile x.1 → C.V x.1 (v + |x.2.1|) (w + |x.2.2|) ≤ c) :
    w * (v + ((1 - q) * comass s.φ + C.E s.φ)) ≤ c := by
  have v₀ : 0 < v := by rw [hv]; positivity
  have w₀ : 0 < w := by rw [hw]; positivity
  let x (k : Option (Fin s.r) → ℝ) := ∑ i, k i • s.move F i
  let a k := v + |(x k).2.1|; let a' k := w + |(x k).2.2|
  have ca : Continuous a := by fun_prop
  have ca' : Continuous a' := by fun_prop
  have o {k} (p : 0 ≤ k) : IsOpenProfile (x k).1 := by
    rw [Prod.fst_sum]; exact (fin_sum (C := C) _ fun i => (Square.Fin.smul (by cases i; exacts [.zero, s.fin_R _]) (p i)).1).1
  suffices h : ∀ ε > 0, w * (v + ((1 - q) * comass s.φ + C.E s.φ)) ≤ c + ε * ((a + a') (s.weight F) + 1 + ε) + ε + w * ε from
    ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall h)
  intro ε p
  obtain ⟨T, -, upper⟩ := s.upper F (by positivity : 0 < ε / q / 2)
  obtain ⟨K, bdd⟩ := (isCompact_Icc (a := 0) (b := fun _ => q)).bddAbove_image ((ca.add_const ε).mul (ca'.add_const ε)).continuousOn
  have lln := walk_le (p := s.weight F) (f := fun k => bound C v w ε (x k)) (K := K) (c := c + ε * ((a + a') (s.weight F) + 1 + ε)) (s.move F)
    (by rintro (_ | i); exacts [sub_nonneg.2 (rk_le_one _), sub_nonneg.2 (rk_mono (s.cell F i).le)])
    (by simp only [s.weight_eq one e q₁, Fintype.sum_option, Option.elim, ← sum_range fun i => mass (s.ψ (i + 1)) - mass (s.ψ i),
          sum_range_sub fun i => mass (s.ψ i)]; simpa [s.zero]) q₀
    (fun k k₀ e => le_trans (by
      have : C.V (x k).1 (a k) (a' k) ≤ a k * a' k := (C.V_le (o k₀) ..).trans (by
        gcongr <;> exact max_le (by simp [mass_nonneg (o k₀).profile, comass_nonneg (o k₀).profile]) (by positivity))
      show C.V (x k).1 (a k) (a' k) + ε * (a k + a' k + ε) ≤ (a k + ε) * (a' k + ε); linarith)
      (bdd ⟨k, ⟨k₀, fun i => e ▸ single_le_sum (fun i _ => k₀ i) (mem_univ i)⟩, rfl⟩))
    (by filter_upwards [near, ((ca.add ca').tendsto _).eventually_le_const (lt_add_one _)] with k h l k₀
        exact add_le_add (h k₀ (o k₀)) (mul_le_mul_of_nonneg_left (add_le_add_left l _) p.le)) (lt_add_of_pos_right _ p)
  obtain ⟨N, N₀, lln, lower, large⟩ := ((eventually_gt_atTop 0).and <| (tendsto_id.const_mul_atTop' m₀).eventually <| lln.and <|
    (s.lower e q₀ q₁ v₀ p (fun j => (copy j).elim fun _ h => h.width.trans one) dF).and <|
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < ε / q / 2)).eventually_ge_atTop T).exists
  have cS := Set.countable_iUnion fun j => (F' j).countable
  obtain ⟨X, wx, dx⟩ := C.exists_factor_eq cS N₀
  obtain ⟨Y, wy, dy⟩ := C.exists_factor_eq (cS.union X.countable) (by positivity : 0 < m * N * M)
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left, id] at dx dy lln lower large
  replace wx : X.width = (m * N : ℕ) / q * v := by rw [wx, hv]; push_cast; field_simp
  replace wy : Y.width = (m * N : ℕ) / q * w := by rw [wy, hw]; push_cast; field_simp
  have t : 0 < (m * N : ℕ) / q := by positivity
  generalize m * N = n at *
  have h := (upper F' X Y copy dF dx dy.1 dy.2 n (n / q * ε) (by linear_combination large)).trans (lln _ ((n / q) ^ 2) (sq_nonneg _) fun k k₀ => by
    simp only [bound, wx, wy, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos t, ← mul_add]
    rw [C.V_smul (o k₀) t]; linarith)
  have h' := mul_le_mul_of_nonneg_left (lower X Y wx dx dy.1 dy.2) Y.width_pos.le
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < q ^ n * (n / q) ^ 2)
  rw [wy] at h h'; linarith

end Setting

variable [C.Subadditive] [C.Flat] (f : C.Fin φ) (f' : C.Fin φ')
include f f'

theorem le_V (e : mass φ + mass φ' = q) (q₀ : 0 < q) (q₁ : q < 1) (m₀ : 0 < m) (M₀ : 0 < M) : q * M * (q / m + ((1 - q) * comass φ + C.E φ)) ≤
    C.V (conv (Z.adj φ) φ') (q / m + ((1 - mass φ) * comass φ + C.E φ)) (q * M + ((1 - mass φ') * comass φ' + C.E φ')) := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  have o := isOpen_conv f.1.adj f'.profile; have mχ := mass_conv f.1.adj f'.profile
  obtain ⟨δ, p, usc⟩ := C.exists_V_le o (q / m + ((1 - mass φ) * comass φ + C.E φ)) (q * M + ((1 - mass φ') * comass φ' + C.E φ')) p
  obtain ⟨s, rfl, rfl, l, big⟩ := exists_setting f f' p
  generalize conv (Z.adj s.φ) (s.ψ s.r) = χ at *
  obtain ⟨F, F', one, copy, dF⟩ := exists_leaves C
  refine s.compare one e q₁ copy dF q₀ m₀ M₀ rfl rfl ?_
  have μ := mass_nonneg f.profile; have μ' := mass_nonneg f'.profile
  have h {φ} (f : C.Fin φ) (l : mass φ ≤ 1) : |ht (F.K φ)| < (1 - mass φ) * comass φ + C.E φ + δ := by
    have := (F.bundle_kernel_inf_truncation f le_rfl).2; rw [Factor.T_width] at this
    exact lt_add_of_le_of_pos (by simpa [one, l, abs_of_nonneg (ht_nonneg (F.bundle_kernel_of_finite f))] using this) p
  have t := Continuous.tendsto' (f := fun k : _ → ℝ => (∑ i, k i • s.move F i).2) (.snd (by fun_prop)) _ _ s.sum_move
  have t' := (Continuous.tendsto (f := fun k : _ → ℝ => ∑ i : Fin s.r, min (k (some i)) (s.weight F i) * mass (s.R i)) (by fun_prop)
    (s.weight F)).eventually_const_le (u := mass χ - δ) (by
      simp only [min_self, s.weight_eq one e q₁, Option.elim, ← sum_range fun i => (mass (s.ψ (i + 1)) - mass (s.ψ i)) * mass (s.R i)]
      refine lt_of_lt_of_le ?_ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (big i)
        (sub_nonneg.2 (mass_mono (s.fin_ψ _).profile (s.fin_ψ _).profile (s.mono i.le_succ))))
      rw [← sum_mul, sum_range_sub fun i => mass (s.ψ i), s.zero, mχ, mass_adj, mass_zero]; nlinarith)
  filter_upwards [t.fst_nhds.abs.eventually_le_const (h f (by linarith)), t.snd_nhds.abs.eventually_le_const (h f' (by linarith)), t'] with k h₁ h₂ h₃ k₀ x o'
  refine usc _ _ _ o' ?_ (by linarith) (by linarith)
  have pr (i : Fin s.r) := (s.fin_R i).profile.smul (c := min (k i) (s.weight F i)) (le_min (k₀ _) (sub_nonneg.2 (rk_mono (s.cell F i).le)))
  have := mass_mono (.sum (s := univ) fun i _ => pr i) (o'.profile.inf o.profile) (le_inf
    (by simpa [x, Setting.move, Prod.fst_sum] using sum_le_sum fun (i : Fin s.r) _ => smul_le_smul_of_nonneg_right (min_le_left ..) (s.fin_R i).1.1)
    (le_trans (by rw [sum_range, s.weight_eq one e q₁]; exact sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (min_le_right ..) (s.fin_R i).1.1) l))
  rw [mass] at this; simp only [Finset.sum_apply] at this; rw [integral_finsetSum _ fun i _ => (pr i).2] at this
  simp only [← mass.eq_1, mass_smul] at this
  linarith [mass_sup_add_inf o'.profile o.profile]

variable [C.OneWidth]

theorem E_le (e : mass φ + mass φ' = q) (q₀ : 0 < q) (q₁ : q < 1) :
    C.Fin (conv (Z.adj φ) φ') ∧ C.E (conv (Z.adj φ) φ') ≤ ((1 - q) * comass φ + C.E φ) * ((1 - q) * comass φ' + C.E φ') := by
  have o := isOpen_conv f.1.adj f'.profile
  have := sub_pos.2 q₁; have := f.nonneg; have := f'.nonneg; have := comass_nonneg f.profile; have := comass_nonneg f'.profile
  have h {m : ℕ} (m₀ : 0 < m) : ∀ a' ≥ 0, C.defect (conv (Z.adj φ) φ') (q / m + ((1 - q) * comass φ + C.E φ)) a' ≤
      (q / m + ((1 - q) * comass φ + C.E φ)) * ((1 - q) * comass φ' + C.E φ') := fun a' p => by
    obtain ⟨M, M₀, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop q₀).eventually_ge_atTop a')).exists
    refine (C.defect_mono o (by positivity) p le_rfl (le_add_of_le_of_nonneg l (by positivity : 0 ≤ (1 - q) * comass φ' + C.E φ'))).trans ?_
    rw [Square.defect, mass_conv f.1.adj f'.profile, comass_conv f.1.adj f'.profile,
      mass_adj, comass_adj, sub_le_comm]
    convert le_V f f' e q₀ q₁ m₀ M₀ using 1
    · ring
    · subst e; congr 1 <;> ring
  have fin := Square.OneWidth.out o (by positivity) (h one_pos)
  exact ⟨fin, ge_of_tendsto (by simpa using ((tendsto_const_div_atTop_nhds_zero_nat q).add_const _).mul_const _) <| (eventually_gt_atTop 0).mono fun m m₀ =>
    le_of_tendsto (Square.Flat.out fin (by positivity)) ((eventually_ge_atTop 0).mono (h m₀))⟩

theorem E_adj_conv (p : 0 < mass φ + mass φ') : C.Fin (conv (Z.adj φ) φ') ∧ C.E (conv (Z.adj φ) φ') ≤ C.E φ * C.E φ' := by
  suffices h : ∀ b > 0, C.Fin (conv (Z.adj φ) φ') ∧ C.E (conv (Z.adj φ) φ') ≤ (b * comass φ + C.E φ) * (b * comass φ' + C.E φ') from
    ⟨(h 1 one_pos).1, ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b p => (h b p).2)⟩
  intro b b₀
  obtain ⟨t, t₀, e⟩ : ∃ t > 0, 1 - t * (mass φ + mass φ') = t * b := ⟨(mass φ + mass φ' + b)⁻¹, by positivity, by field_simp; ring⟩
  obtain ⟨g, h⟩ := f.smul t₀.le; obtain ⟨g', h'⟩ := f'.smul t₀.le
  obtain ⟨fin, l⟩ := E_le (q := t * (mass φ + mass φ')) g g' (by simp [mul_add]) (by positivity) (by linarith [mul_pos t₀ b₀])
  rw [adj_smul, conv_smul] at fin l
  replace fin := inv_smul_smul₀ (mul_pos t₀ t₀).ne' (conv (Z.adj φ) φ') ▸ (fin.smul (by positivity : 0 ≤ (t * t)⁻¹)).1
  rw [(fin.smul (by positivity)).2, h, h', e, comass_smul, comass_smul] at l
  exact ⟨fin, le_of_mul_le_mul_left (by linarith) (pow_pos t₀ 4)⟩

theorem fin_conv : C.Fin (conv φ φ') ∧ C.E (conv φ φ') ≤ C.E φ * C.E φ' := by
  obtain e | p := (mass_nonneg f'.profile).eq_or_lt'
  · have z := (integral_eq_zero_iff_of_nonneg f'.1.1 f'.profile.2).1 e
    rw [show conv φ φ' = 0 from funext fun _ => integral_eq_zero_of_ae (z.mono fun _ => mul_eq_zero_of_right _), Square.E_zero]
    exact ⟨.zero, mul_nonneg f.nonneg f'.nonneg⟩
  · simpa [Square.E_adj f.1] using E_adj_conv f.adj f' (add_pos_of_nonneg_of_pos (mass_nonneg f.profile.adj) p)

instance : C.Composes := ⟨fun f _ f' _ => fin_conv f f'⟩

end GaussianFoundations.Rules.Compose
