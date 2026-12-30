import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.MatchingIsogeny
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.MatchingAwayFromPrime
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.CollapsingPrime
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.ApproximatePeriodCount

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Filter Topology Isogeny

variable [Datum] {ρ : ℝ}

theorem Isogeny.eventually_unit (p : 0 < ρ) : ∀ᶠ μ in 𝓝 (1 : Addr), (∃ ν : Addrˣ, realMat ν.1 = realMat μ) ∧
    ∀ ν : Addrˣ, realMat ν.1 = realMat μ → size (ν.1 - 1) < ρ ∧ size (ν⁻¹.1 - 1) < ρ := by
  filter_upwards [(Continuous.tendsto' (f := fun μ => size (μ - 1)) (by fun_prop) 1 0 (by simp)).eventually_lt_const (lt_min (half_pos p) (inv_pos.2 (Nat.ofNat_pos (n := 6)))),
    eventually_all.2 fun w => (Continuous.tendsto' (f := fun μ => (realMat μ w).det) (by fun_prop) 1 1 (by simp)).eventually_ne one_ne_zero] with μ l d
  refine ⟨?_, fun ν e => ?_⟩
  · obtain ⟨m, e⟩ := Pi.isUnit_iff.2 fun w => (Matrix.isUnit_iff_isUnit_det _).2 (d w).isUnit
    have k {a b} (h : a * b = 1) : (1 + realAddr (a - 1)) * (1 + realAddr (b - 1)) = 1 := by
      rw [one_add_mul, mul_one_add, ← map_mul, add_assoc, ← map_add, ← map_add, show b - 1 + (a - 1 + (a - 1) * (b - 1)) = a * b - 1 by noncomm_ring, h]; simp
    exact ⟨⟨_, _, k m.mul_inv, k m.inv_mul⟩, by simp [e]⟩
  rw [size_eq, map_sub, ← realPart₂_eq_iff.2 e, ← map_sub, ← size_eq, lt_min_iff] at l
  have a := size_add_le (ν.1 - 1) ((ν⁻¹.1 - 1) * (ν.1 - 1))
  rw [show ν.1 - 1 + (ν⁻¹.1 - 1) * (ν.1 - 1) = ν⁻¹.1 * ν.1 - ν⁻¹.1 by noncomm_ring, ν.inv_mul, size_sub_comm] at a
  exact ⟨by linarith, by nlinarith [size_mul_le (ν⁻¹.1 - 1) (ν.1 - 1), size_nonneg (ν⁻¹.1 - 1)]⟩

theorem Isogeny.exists_cell {U : Set Addrˣ} (h : U ∈ 𝓝 1) : ∃ N ≠ 0, ∃ ρ > 0, ∀ k : Addrˣ, k.1 - 1 ∈ levelCell N ρ → k⁻¹.1 - 1 ∈ levelCell N ρ → k ∈ U := by
  have t : Tendsto id (comap (fun k : Addrˣ => (k.1 - 1, k⁻¹.1 - 1)) (𝓝 0 ×ˢ 𝓝 0)) (𝓝 1) := Units.isInducing_embedProduct.tendsto_nhds_iff.2 <|
    have t := tendsto_comap (f := fun k : Addrˣ => (k.1 - 1, k⁻¹.1 - 1)) (x := 𝓝 0 ×ˢ 𝓝 0)
    (tendsto_sub_nhds_zero_iff.1 t.fst).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (tendsto_sub_nhds_zero_iff.1 t.snd))
  obtain ⟨V, n, k⟩ := ((basis_sets _).prod_self.comap _).mem_iff.1 (t h)
  obtain ⟨N, z, ρ, p, l⟩ := exists_levelCell_subset n
  exact ⟨N, z, ρ, p, fun _ a b => k ⟨l a, l b⟩⟩

variable {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} {Z : Flow} {W : Weil Z} {σ : Action Z K}

theorem Coords.NoTinyMaps.distinct (𝒯 : 𝒞.NoTinyMaps good) (al : 𝒞.IsAlgebraic) (law : 𝒞.HasLaw W σ) (ch : 𝒞.Charts Unit) (𝒲 : 𝒞.Windows good)
    (ma : 𝒞.Matching good) (co : 𝒞.Commutes good) : 𝒞.Distinct good W σ := fun V n => by
  classical
  obtain ⟨U, n, UV⟩ := (mem_nhds_subtype ..).1 n
  obtain ⟨O, n, OU⟩ := exists_nhds_one_split (M := Addrˣ) n
  obtain ⟨M, M0, MO⟩ := exists_level_subset n
  obtain ⟨N, N0, ρ, ρ0, cell⟩ := exists_cell (inter_mem n ((continuous_modulus.tendsto' 1 1 (map_one _)).eventually_const_le two_inv_lt_one))
  obtain ⟨A, lev, ε₁, p₁, away⟩ := exists_multiples 𝒲 (fewPeriods al ch 𝒲) N0
  obtain ⟨ε₂, p₂, r, r0, sp⟩ := exists_spaced 𝒯
  obtain ⟨ε₃, p₃, co⟩ := co
  obtain ⟨R, sp, co, ma⟩ := (sp.and <| co.and <| ma (insert 𝒞.ruler A) (Finset.forall_mem_insert .. |>.2 ⟨𝒞.ruler_add, lev⟩) _ (lt_min p₁ (lt_min p₂ p₃))).exists
  obtain ⟨ρ', ρ0', away⟩ := away R
  obtain ⟨t, δ, d, ma⟩ := ma _ (co.and (eventually_unit (lt_min ρ0 ρ0')))
  refine ⟨t, δ, d, ?_⟩
  filter_upwards [eventually_integral r0, eventually_gt_atTop M] with p int big _ P H 𝒟 s v at' i f y y' g g' o o' near
  obtain ⟨μ, ⟨co, ⟨ν, e⟩, small⟩, fits⟩ := ma P y y' g g' near
  simp only [Fits, le_min_iff, forall_and, Finset.forall_mem_insert] at fits
  obtain ⟨_, _, _, _, _, w, w'⟩ := law.exists_weil 𝒟 i f o o'
  obtain ⟨h, x, e', c⟩ := (sp P y y' _ g (fits_congr fits.2.1.1 e)).rational r0 o o' w w'
    (by simpa only [map_mul, e] using co P y y' g g' fits.2.2.1 _ _ _ w.1 w'.1)
  rw [e] at e'
  obtain ⟨k, t, a, a', b, b'⟩ := exists_first c
  have x' : h⁻¹ • y = y' := inv_smul_eq_iff.2 x.symm
  have F (a m) := fits_congr (fits.1.2 a m) e'
  have F' := fits_congr fits.2.1.1 e'
  replace small := (small _ e').imp lt_min_iff.1 lt_min_iff.1
  have l : corner s ∈ Addr.lattice 1 := single_mem_lattice i norm_one.le
  have sz (u) : size (u * (1 - corner s)) = size u := by
    rw [mul_one_sub, size_eq, map_sub, corner, realPart₂_eq_zero.2 (mul_mem_finite _ (i.single_mem_finite _)), sub_zero, size_eq]
  have m : k.1 - 1 ∈ Addr.multiples N := by
    simpa only [b, inv_inv] using away P y' y h⁻¹ g' x' small.2.2 (fits_symm <| F · ·) _ l (collapse 𝒲 𝒯 P y' g' _ _ _ _ w' l corner_mul_self)
  have m' : k⁻¹.1 - 1 ∈ Addr.multiples N := b' ▸ away P y y' h g x small.1.2 F _ l (collapse 𝒲 𝒯 P y g _ _ _ _ w l corner_mul_self)
  have u : k.1 - 1 ∈ levelCell N ρ := ⟨m, by rw [b, sz]; exact small.1.1⟩
  have u' : k⁻¹.1 - 1 ∈ levelCell N ρ := ⟨m', by rw [b', sz]; exact small.2.1⟩
  have k' := cell k⁻¹ u' (by rwa [inv_inv])
  have t1 : ‖t⁻¹.1‖ = 1 := (int s v at' i y' y h⁻¹ _ _ x' (sp P _ _ _ g' (fits_symm F')) a' (Addr.multiples_le (one_dvd _) m') k'.2).antisymm <| by
    simpa [one_le_inv₀] using int s v at' i y y' h _ _ x (sp P _ _ _ g F') a (Addr.multiples_le (one_dvd _) m) (cell k u u').2
  refine ⟨h⁻¹, UV (show h.1⁻¹ ∈ U from a' ▸ OU _ k'.1 _ (MO (i.gl_mem_level (fun a b => ?_) ?_ ?_))), x'⟩
  · generalize t⁻¹ = t at t1; fin_cases a <;> fin_cases b <;> simp [firstGL, t1]
  · generalize t⁻¹ = t at t1; simp [firstGL, t1]
  · exact Padic.norm_natCast_eq_one_iff.2 (Nat.coprime_of_lt_prime M0 big Fact.out)

end SteinbergRankThree.Separation
