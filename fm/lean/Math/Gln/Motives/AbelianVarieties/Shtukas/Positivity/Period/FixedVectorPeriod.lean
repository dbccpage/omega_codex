import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.LeadingDigits
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.RealDigitCount
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.RealDigits
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Setting
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Fibre

variable {W : HeightedPlaceSystem} {I : Index} {m : Motive} (S : Setting W I m)

namespace Adic
variable {M Q : Type} [AddCommGroup M] [Module ℤ_[2] M] [AddCommGroup Q] [Module ℤ_[2] Q]

theorem exists_line [Module.Free ℤ_[2] M] [Module.Finite ℤ_[2] M] {e : I → M} (ne : ∀ᶠ i in I.𝒰, e i ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (g : I → M →ₗ[ℤ_[2]] κ → ℤ_[2]), ∀ᶠ i in I.𝒰, Function.Surjective (g i) ∧
      ∃ (c : ℤ_[2]) (b : M), c ≠ 0 ∧ e i = c • b ∧ g i b = 0 ∧ ∀ y, g i y = 0 → ∃ t : ℤ_[2], y = t • b := by
  classical
  let B := (Module.finBasis ℤ_[2] M).equivFun
  obtain ⟨l, h⟩ := (Ultrafilter.eventually_exists_iff (f := I.𝒰) (P := fun l i => B (e i) l ≠ 0 ∧ ∀ l', B (e i) l ∣ B (e i) l')).1 <|
    ne.mono fun i ne => by
      obtain ⟨l₀, h₀⟩ := Function.ne_iff.1 (B.map_ne_zero_iff.2 ne)
      have : Nonempty _ := ⟨l₀⟩
      obtain ⟨l, h⟩ := Finite.exists_max fun l => Ideal.span {B (e i) l}
      have h (l') := Ideal.span_singleton_le_span_singleton.1 (h l')
      exact ⟨l, fun z => h₀ (zero_dvd_iff.1 (z ▸ h l₀)), h⟩
  have ex (i l') : ∃ c, B (e i) l ∣ B (e i) l' → B (e i) l' = B (e i) l * c := by
    by_cases h : B (e i) l ∣ B (e i) l'
    exacts [h.imp fun _ h _ => h, ⟨0, fun k => (h k).elim⟩]
  choose c hc using ex
  refine ⟨{l' // l' ≠ l}, inferInstance, fun i => LinearMap.pi fun l' =>
    LinearMap.proj l'.1 ∘ₗ B.toLinearMap - c i l' • (LinearMap.proj l ∘ₗ B.toLinearMap), h.mono fun i ⟨nz, dv⟩ => ?_⟩
  have one : c i l = 1 := (mul_eq_left₀ nz).1 (hc i l (dv l)).symm
  refine ⟨fun y => ⟨B.symm fun l' => if h : l' = l then 0 else y ⟨l', h⟩, funext fun l' => by simp [l'.2]⟩,
    B (e i) l, B.symm (c i), nz, B.injective (funext fun l' => by simpa using hc i l' (dv l')), funext fun l' => by simp [one],
    fun y hy => ⟨B y l, B.injective (funext fun l' => ?_)⟩⟩
  by_cases h : l' = l
  · simp [h, one]
  · simpa [sub_eq_zero, mul_comm] using congrFun hy ⟨l', h⟩

theorem map_eq_zero {g : M →ₗ[ℤ_[2]] Q} (h : Function.Surjective g) {n : ℕ} {y : Res ℤ_[2] M n} (z : Res.map n g y = 0) :
    ∃ x, g x = 0 ∧ Res.mk ℤ_[2] n x = y := by
  obtain ⟨y, rfl⟩ := Res.mk_surjective y
  obtain ⟨q, hq⟩ := mem_mults ℤ_[2] Q |>.1 (Res.mk_eq_zero.1 z)
  obtain ⟨q, rfl⟩ := h q
  exact ⟨y - (Adic.L ℤ_[2] : ℤ_[2]) ^ n • q, by rw [map_sub, map_smul, hq]; exact sub_self _,
    (Res.mk_eq_mk.2 ⟨q, (sub_sub_cancel _ _).symm⟩).symm⟩

end Adic

variable [StateTheory] [HeightAverageLaws] [ElementFunctorNoiseTheory] [Chebotarev] [W.HasShtukas] [Shtuka.HasCross W]
  {φ : W.Fibre I} {τ ε u : ℝ} {ω : I → W.Place} {M : Type} [AddCommGroup M] [Module ℤ_[2] M] [Module.Free ℤ_[2] M]
  [Module.Finite ℤ_[2] M] {Y : I → W.Boxes ℤ_[2] M}

theorem eq_zero_of_times (l : φ.IsLattice Y) (h0 : 0 ≤ τ) (le : τ ≤ 100 * S.top) {c : I → ℤ} (hc : I.IntSize c 0) {y}
    (mem : y ∈ φ.N (S.box Y τ)) (z : times φ c y = 0) : y = 0 := by
  obtain ⟨y, hy, rfl⟩ := (S.N_box l h0 le).le mem
  rw [← proj_times] at z
  rw [smul_injective hc ((l.eq_zero S.size_n ((l.smul_mem_iff hc).2 hy) le z).trans (smul_zero c).symm), map_zero]

theorem ray_zsmul (c : I → ℤ) (x : I → M) (y) : φ.hom (Lang.ray ℤ_[2] S.n fun i => c i • x i) y =
    times φ c (φ.hom (Lang.ray ℤ_[2] S.n x) y) := by
  rw [times, hom_hom]
  exact hom_ext (fun i => Res.mk_surjective.forall.2 fun t => congrArg (Res.mk _ _) (smul_comm t (c i) (x i))) y

theorem ray_congr {x x' : I → M} (h : ∀ᶠ i in I.𝒰, x i - x' i ∈ mults ℤ_[2] M (S.n i)) :
    ∀ᶠ i in I.𝒰, Lang.ray ℤ_[2] S.n x i = Lang.ray ℤ_[2] S.n x' i :=
  h.mono fun i h => Res.hom_ext fun t => Res.mk_eq_mk.2 (smul_sub t (x i) (x' i) ▸ Submodule.smul_mem _ t h)

theorem map_ray {M' : Type} [AddCommGroup M'] [Module ℤ_[2] M'] (f : I → M →ₗ[ℤ_[2]] M') (x : I → M) (y) :
    φ.hom (fun i => Res.map (S.n i) (f i)) (φ.hom (Lang.ray ℤ_[2] S.n x) y) = φ.hom (Lang.ray ℤ_[2] S.n fun i => f i (x i)) y := by
  rw [hom_hom]
  exact hom_ext (fun i => Res.mk_surjective.forall.2 fun t => congrArg (Res.mk _ _) ((f i).map_smul t (x i))) y

theorem divide_β (hu : 0 < u) (hε : 0 ≤ ε) (h0 : 0 ≤ τ) (le : τ + ε ≤ 100 * S.top) {c : I → ℤ} (hc : I.IntSize c ε) :
    (φ.N fun i => ((u : ℝ) • S.β (τ + ε) i)) ≤ (φ.N fun i => ((u : ℝ) • S.β ε i)).map (φ.hom fun _ => .id _) ⊔
      (φ.N fun i => ((u : ℝ) • S.β τ i)).map (φ.hom fun i => c i • .id _) := by
  have l := isLattice_β (φ := φ) ℤ_[2]
  have st := S.state_β φ
  have su (τ) := (st τ).smul hu.le
  have key : φ.N (S.β (τ + ε)) ≤ (φ.N (S.β ε)).map (φ.hom fun _ => .id _) ⊔ (φ.N (S.β τ)).map (φ.hom fun i => c i • .id _) := by
    intro y mem
    obtain ⟨y, mem', rfl⟩ := (S.N_box l (by linarith) le).le mem
    obtain ⟨y, hy, z, hz, rfl⟩ := l.balls.divide hc mem'
    rw [map_add, proj_times]
    exact AddSubgroup.add_mem_sup ⟨_, (S.N_box l hε (by linarith)).ge ⟨y, hy, rfl⟩, hom_id _⟩
      ⟨_, (S.N_box l h0 (by linarith)).ge ⟨z, hz, rfl⟩, rfl⟩
  have d := (st _).def_N.dim_mono (((st _).def_N.map _).sup ((st _).def_N.map _)) key
  refine ((((su _).def_N.map _).sup ((su _).def_N.map _)).eq_of_dim_le (su _).def_N (sup_le
    (AddSubgroup.map_le_iff_le_comap.2 (((su _).mor_iff (su _)).1 ((S.mor_β_id φ hε (by linarith) (by linarith)).smul u)))
    (AddSubgroup.map_le_iff_le_comap.2 (((su _).mor_iff (su _)).1 ((S.mor_β φ hc.int_sizeLE h0 le_rfl le).smul u)))) ?_).ge
  rw [(st _).dim_N, (st _).dim_sup_map (st _)] at d
  rw [(su _).dim_N, (su _).dim_sup_map (su _)]
  simp only [← System.dil_oplus]
  rw [(st _).rk_smul hu.le, ((st _).oplus (st _)).rk_smul hu.le]
  gcongr

theorem slide [S.HasAverages] (hu : 0 < u) {e : ℕ} (he : 0 < e) {f}
    (h : φ.Mor (fun i => ((u : ℝ) • S.β (e : ℝ)⁻¹ i)) (S.P 1 1) f) {σ : ℕ} (le : σ + 1 ≤ S.top) :
    φ.Mor (fun i => ((u : ℝ) • S.β σ i)) (S.P 1 (σ + 1)) f := by
  have := S.le_top
  have := S.a.cast_nonneg (α := ℝ)
  have le : (σ : ℝ) + 1 ≤ S.top := by exact_mod_cast le
  have hε : 0 < (e : ℝ)⁻¹ := by positivity
  have ε1 : (e : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  have su (τ) := (S.state_β φ τ).smul hu.le
  have one (i : I) : 0 < (1 : I → ℝ) i := one_pos
  have sp := Digits.state_P S one φ
  have h := ((su _).mor_iff (sp _)).1 h
  suffices ∀ (j : ℕ) (τ : ℝ), τ = j * (e : ℝ)⁻¹ → τ ≤ σ → ∀ y ∈ φ.N fun i => ((u : ℝ) • S.β τ i), φ.hom f y ∈ φ.N (S.P 1 (τ + 1)) from
    ((su _).mor_iff (sp _)).2 (this (σ * e) σ (by push_cast; field_simp) le_rfl)
  intro j
  induction j with
  | zero =>
    rintro τ rfl - y hy
    simp only [Nat.cast_zero, zero_mul, zero_add] at hy ⊢
    exact h y (((su _).N_le_iff (su _)).2 ((S.mor_β_id φ le_rfl hε.le (by linarith)).smul u) hy)
  | succ j ih =>
    rintro τ rfl le' y mem
    simp only [Nat.cast_succ, add_one_mul] at mem le' ⊢
    have h0 : 0 ≤ j * (e : ℝ)⁻¹ := by positivity
    have hc := (S.size_t hε.le (by linarith)).intSize_pow
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := AddSubgroup.mem_sup.1 (S.divide_β hu hε.le h0 (by linarith) hc mem)
    rw [map_add, hom_id]
    refine add_mem (((sp _).N_le_iff (sp _)).2 ?_ (h y hy)) ?_
    · simpa using Digits.mor_P S one φ (c := fun _ => 1) (.const _) le_rfl zero_le_one
        (τ' := j * (e : ℝ)⁻¹ + (e : ℝ)⁻¹ + 1) (by linarith) (by linarith)
    · erw [hom_times]
      exact ((sp _).mor_iff (sp _)).1 (Digits.mor_P S one φ hc.int_sizeLE hε.le (by linarith) (by linarith) (by linarith)) _
        (ih _ rfl (by linarith) z hz)

set_option maxHeartbeats 800000 in
theorem exists_vector [S.HasAverages] (hC : Count.CountTheorem) {δ} (const : S.flags.Constant δ ω) {e : I → m.O}
    {l : I → m.O →ₗ[ℤ_[2]] ℤ_[2]} {q : I → ℤ} (hq : I.IntSize q 0)
    (val : ∀ᶠ i in I.𝒰, l i (e i) - q i ∈ mults ℤ_[2] ℤ_[2] (S.n i)) (fx : ∀ᶠ i in I.𝒰, m.V.conj (W.frob (ω i)) (e i) = e i)
    (vec : (W.fibre I ω 0).Mor (S.β 1) (S.wide 1 1) (Lang.ray ℤ_[2] S.n e))
    (covec : (W.fibre I ω 0).Mor (S.wide 1 1) (S.β 1) fun i => Res.map (S.n i) (l i))
    (free : ∀ c, I.IntSize c 0 → ∀ y ∈ (W.fibre I ω 0).N (S.wide 1 1), times (W.fibre I ω 0) c y = 0 → y = 0) :
    ∃ (u : ℕ) (c : I → ℤ) (w : I → Fin S.k → ℤ), (∀ᶠ i in I.𝒰, c i ≠ 0) ∧ I.SizeLE (fun i => c i) 1 ∧
      (∀ l, I.SizeLE (fun i => w i l) 4) ∧
      ∀ σ : ℕ, σ + 1 ≤ S.top → (W.fibre I ω 0).Mor (fun i => (((u + 1 : ℝ)⁻¹ : ℝ) • S.β σ i)) (S.P 1 (σ + 1))
        fun i => S.dir S.rid i (c i • e i, fun l => (w i l : ℤ_[2])) := by
  have := S.le_top
  have := S.a.cast_nonneg (α := ℝ)
  have top : 1 ≤ S.top := by exact_mod_cast (by linarith : (1 : ℝ) ≤ S.top)
  have gr : S.flags.Graph (W.fibre I ω 0) 1 ((W.fibre I ω 0).N (S.P 1 1)) := by simpa only [Nat.cast_one] using const.graph 1 top
  have cf := const.fixed 1 top
  simp only [Nat.cast_one] at cf
  set φ := W.fibre I ω 0
  have one (i : I) : 0 < (1 : I → ℝ) i := one_pos
  have r := inv_pos.2 (rank_pos m)
  have sb := S.state_β φ
  have sp := Digits.state_P S one φ 1
  have sw := S.state_wide one φ 1
  have sx := S.state_rescaledSpreadFlag one φ 1
  have ad := (sp.mor_iff sx).1 ((W.generic_finer φ).mor (HasAverages.adic 1 one))
  obtain ⟨κ, _, g₂, hg⟩ := Adic.exists_line (e := e) <| by
    filter_upwards [val, hq.int_ne, S.size_n.gt_of_sizeLE hq.int_sizeLE (by linarith)] with i v ne lt z
    exact ne (Int.eq_zero_of_abs_lt_dvd ((ShtukaTheory.Adic.dvd_intCast (R := ℤ_[2]) (n := S.n i)).1
      (by simpa [z] using mem_mults_self.1 v)) (by exact_mod_cast lt))
  let g i : S.A →ₗ[ℤ_[2]] κ → ℤ_[2] := g₂ i ∘ₗ .fst _ _ _
  have big : S.k + (Module.finrank ℤ_[2] m.O : ℝ)⁻¹ ≤ dim (φ.N (S.P 1 1) ⊓ (φ.hom fun i => Res.map (S.n i) (g i)).ker) := by
    have a : dim ((φ.N (S.β 1)).map (φ.hom (Lang.ray ℤ_[2] S.n e))) = 1 := by
      refine (((sb 1).def_N.dim_map_eq_iff _).2 fun y hy z =>
        S.eq_zero_of_times (isLattice_β ℤ_[2]) zero_le_one (by linarith) hq hy ?_).trans (S.dim_β φ zero_le_one (by linarith))
      have := S.map_ray (φ := φ) l e y
      rw [z, map_zero, hom_congr (S.ray_congr val)] at this
      exact .trans (hom_ext (fun i => Res.mk_surjective.forall.2 fun t => congrArg (Res.mk ℤ_[2] (S.n i))
        (show q i • t = t • (q i : ℤ_[2]) by simp [mul_comm])) y) this.symm
    have b := ((sb 1).def_N.map (Lang.ray ℤ_[2] S.n e)).dim_mono (sw.def_N.inf_ker fun i => Res.map (S.n i) (g₂ i)) <| by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨((sb 1).mor_iff sw).1 vec y hy, (S.map_ray g₂ e y).trans (hom_eq_zero ?_ y)⟩
      filter_upwards [hg] with i ⟨_, c, b, _, h, z, _⟩
      simp [Lang.ray, h, z]
    have c := sw.def_N.dim_map fun i => Res.map (S.n i) (g₂ i)
    have d := sp.def_N.dim_map fun i => Res.map (S.n i) (g i)
    have le := ((sp.mor_iff sx).2 ad).rk_le sp sx fun i => Res.map (S.n i) (g₂ i)
    have dx := S.dim_N_rescaledSpreadFlag one φ zero_le_one (by linarith)
    have dp : dim (φ.N (S.P 1 1)) = S.k + 1 := by
      rw [sp.dim_N, (W.generic_finer _).rk_id (Digits.state_P S one _ 1)]
      refine ((HasAverages.averages S.rid (S.state_β _ 1)).rk (Means.compatible_one₂ S one)).trans ?_
      rw [S.rk_β _ zero_le_one (by linarith), mul_one]
    simp only [Flags.y₂, ← Res.map_comp] at le
    have le : φ.rk (S.P 1 1) (fun i => Res.map (S.n i) (g i)) ≤ _ := le.trans_eq (sw.rk_smul r.le _)
    have dx := (sw.rk_smul r.le _).symm.trans (sx.dim_N.symm.trans dx)
    rw [sw.dim_map_N, sw.dim_N] at c
    rw [sp.dim_map_N, dp] at d
    rw [a] at b
    rw [← c] at dx
    linarith [mul_le_mul_of_nonneg_left b r.le]
  obtain ⟨E, hE⟩ := exists_nat_gt ((7 * Module.finrank ℤ_[2] S.A + 6) / (Module.finrank ℤ_[2] m.O : ℝ)⁻¹)
  have E0 : (0 : ℝ) < E := lt_of_le_of_lt (by positivity) hE
  have hε := inv_pos.2 E0
  have ε1 : (E : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  rw [div_lt_comm₀ r E0, div_eq_mul_inv] at hE
  have surj : ∀ᶠ i in I.𝒰, Function.Surjective (g i) := hg.mono fun i h => h.1.comp Prod.fst_surjective
  obtain ⟨J, x, u, ker, fr, pos, mor, sum⟩ := S.count hC ω surj hε ε1
    (A := φ.N (S.P 1 1) ⊓ (φ.hom fun i => Res.map (S.n i) (g i)).ker) fun s hs => AddSubgroup.ext fun y =>
      and_congr_left fun z => cf s hs y <| by
        rw [← sub_eq_zero, hom_hom, ← hom_sub]
        refine hom_eq_zero_of_ker ?_ z
        filter_upwards [hg, surj, fx] with i ⟨_, c, b, c0, he, _, h⟩ surj fx y z'
        obtain ⟨y, z, rfl⟩ := Adic.map_eq_zero surj z'
        obtain ⟨t, ht⟩ := h y.1 z
        rw [he, map_smul] at fx
        exact sub_eq_zero.2 (congrArg (Res.mk ℤ_[2] (S.n i)) (show m.V.conj _ y.1 = y.1 by
          rw [ht, map_smul, smul_right_injective _ c0 fx]))
  have su (j) := (sb (E : ℝ)⁻¹).smul (pos j).le
  have mem (j) := ((su j).mor_iff sp).1 (mor j)
  obtain ⟨D, bw⟩ := S.box_wide one zero_le_one (by linarith)
  have first (j) : φ.Mor (fun i => ((u j : ℝ) • S.β (E : ℝ)⁻¹ i)) (S.RescaledSpreadFlag 1 1) (Lang.ray ℤ_[2] S.n fun i => (x j i).1) :=
    ((su j).mor_iff sx).2 fun y hy => S.map_ray (fun _ => .fst _ _ _) (x j) y ▸ ad _ (mem j y hy)
  have frac (j) := S.fraction_of_mor (φ := φ) (x := fun i => l i (x j i).1) (pos j) r hε (by linarith) zero_le_one (by linarith) <|
    ((su j).mor_iff ((sb 1).smul r.le)).2 fun y hy => S.map_ray l _ y ▸
      (sx.mor_iff ((sb 1).smul r.le)).1 (covec.smul _) _ (((su j).mor_iff sx).1 (first j) y hy)
  choose d c _ hd hc cong using frac
  have line (j) : ∀ᶠ i in I.𝒰, (d j i * q i) • (x j i).1 - c j i • e i ∈ mults ℤ_[2] m.O (S.n i) := by
    filter_upwards [hg, ker j, cong j, val] with i ⟨_, a, b, _, he, _, h⟩ ker cong val
    obtain ⟨t, ht⟩ := h (x j i).1 ker
    convert sub_mem (map_mem_mults (.toSpanSingleton ℤ_[2] m.O (e i)) cong)
      (map_mem_mults (.toSpanSingleton ℤ_[2] m.O ((d j i : ℤ_[2]) • (x j i).1)) val) using 1
    simp only [LinearMap.toSpanSingleton_apply]
    simp only [ht, he, map_smul, smul_eq_mul, ← Int.cast_smul_eq_zsmul ℤ_[2]]
    push_cast
    module
  have hdq (j) : I.IntSize (fun i => d j i * q i) 0 := by simpa using (hd j).int_mul hq
  obtain ⟨j, ne⟩ : ∃ j, ∀ᶠ i in I.𝒰, c j i ≠ 0 := by
    by_contra h
    simp only [not_exists, ← Ultrafilter.eventually_not, not_not] at h
    have := S.count_real ω hε ε1 fr pos fun j y hy => by
      suffices z : φ.hom S.flags.y₂ (φ.hom (Lang.ray ℤ_[2] S.n (x j)) y) = 0 from ⟨gr _ (mem j y hy) z, z⟩
      refine (sx.def_N.dim_map_eq_iff fun i => (d j i * q i) • .id _).1 ?_ _ (ad _ (mem j y hy)) ?_
      · have := (sw.def_N.dim_map_eq_iff _).2 (free _ (hdq j))
        rw [sw.dim_map_N, sw.dim_N] at this
        rw [sx.dim_map_N, sx.dim_N]
        exact (sw.rk_smul r.le _).trans (this ▸ (sw.rk_smul r.le _).symm)
      · erw [S.map_ray (fun _ => .fst _ _ _) (x j) y, ← S.ray_zsmul, hom_congr (S.ray_congr (line j))]
        exact hom_eq_zero ((h j).mono fun i h => by simp [Lang.ray, h]) y
    linarith
  have frac (k : Fin S.k) := S.fraction_of_mor (φ := φ) (x := fun i => (x j i).2 k) (τ := 1 + 3) (pos j) one_pos hε (by linarith)
    (by linarith) (by linarith) <| by
      simp only [GaussianFoundations.Flag.one_smul]
      exact ((su j).mor_iff (sb _)).2 fun y hy =>
        S.map_ray (fun _ => LinearMap.proj k ∘ₗ LinearMap.snd ℤ_[2] m.O (Fin S.k → ℤ_[2])) (x j) y ▸
          (sp.mor_iff (sb _)).1 (Digits.morphism_realCoordinate S one φ zero_le_one (by linarith) k) _ (mem j y hy)
  choose d' w _ hd' hw cong' using frac
  have ng (T : Finset (Fin S.k)) : I.Negligible fun i => ∏ k ∈ T, (d' k i : ℝ) := by
    simpa using Index.SizeLE.prod (s := T) fun k _ => (hd' k).int_sizeLE
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (pos j)
  have n0 : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  refine ⟨n, fun i => (∏ k, d' k i) * c j i, fun i k => (∏ k' ∈ Finset.univ.erase k, d' k' i) * (d j i * q i) * w k i, ?_,
    ((hc j).negligible_mul (ng .univ)).cast (by simp) (by linarith),
    fun k => ((hw k).negligible_mul ((ng (Finset.univ.erase k)).mul (hdq j).int_sizeLE)).cast (by simp) (by linarith),
    fun σ le => S.slide n0 (Nat.cast_pos.1 E0) ((((sb _).smul n0.le).mor_iff sp).2 fun y hy => ?_) le⟩
  · filter_upwards [ne, eventually_all.2 fun k => (hd' k).int_ne] with i a b
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => b k) a
  have hy := (((sb _).smul n0.le).N_le_iff (su j)).2 ((sb _).mor_smul n0.le (by simpa using hn.le)) hy
  have := (sp.mor_iff sp).1 (Digits.mor_P S one φ (c := fun i => (∏ k, d' k i) * (d j i * q i))
    (((ng .univ).mul (hdq j).int_sizeLE).cast (by simp) le_rfl) le_rfl zero_le_one (by simp) (by linarith)) _ (mem j y hy)
  erw [← S.ray_zsmul] at this
  simp only [dir_rid]
  refine Set.mem_of_eq_of_mem (DFunLike.congr_fun (hom_congr (S.ray_congr ?_)) y).symm this
  filter_upwards [line j, eventually_all.2 cong'] with i a b
  refine mem_mults_prod.2 ⟨?_, mem_mults_pi.2 fun k => ?_⟩
  · convert zsmul_mem a (∏ k, d' k i) using 1
    simp only [Prod.fst_sub, Prod.smul_fst, smul_sub, mul_smul]
  · convert zsmul_mem (b k) ((∏ k' ∈ Finset.univ.erase k, d' k' i) * (d j i * q i)) using 1
    simp only [Prod.snd_sub, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, ← Finset.prod_erase_mul _ (d' · i) (Finset.mem_univ k)]
    simp only [zsmul_eq_mul]
    push_cast
    ring

theorem vec_scale {s : I → ℝ} (hs : ∀ i, 0 < s i) (g : Shtuka.GoodPlace W (fun _ => m.V) ω) (hp : ∀ᶠ i in I.𝒰, W.char (ω i) = S.p)
    {x : I → m.O} (c : ∀ᶠ i in I.𝒰, Commute (m.V.ρ (W.frob (ω i))) (x i))
    (h : (W.fibre I ω 0).Vec (Shtuka.Z W (fun _ => m.V) 1) x 0) : (W.fibre I ω 0).Vec (Shtuka.Z W (fun _ => m.V) s) x 0 := by
  have one (i : I) : 0 < (1 : I → ℝ) i := one_pos
  obtain ⟨k, k', sz⟩ := S.exists_shift one hs
  have := S.prime.pos
  have pos {s : I → ℝ} (hs : ∀ i, 0 < s i) (k : I → ℕ) (i) : 0 < (S.p : ℝ) ^ k i * s i := by have := hs i; positivity
  have l {s : I → ℝ} (hs : ∀ i, 0 < s i) := (zFacts W I m).lattice 0 hs g
  have z (s : I → ℝ) : I.Negligible (0 / s) := (Index.SizeLE.zero 0).congr (.of_forall fun _ => by simp)
  have fx (k : I → ℕ) : ∀ᶠ i in I.𝒰, m.V.conj (W.frob (ω i) ^ k i) (x i) = x i := (c.and g.degOne).mono fun i ⟨c, d⟩ => by
    rw [GalRep.conj_apply, m.V.map_pow d, (c.pow_left _).eq, mul_assoc, ← m.V.map_pow d, m.V.mul_inv (pow_mem d _), mul_one]
  have a := (((S.shifts one g hp (z _) k).2.vec h (l one) (l (pos one k))).of_eq (w := x) <|
    ((fx k).and g.degOne).mono fun i ⟨e, d⟩ => by
      conv_lhs => rw [← e]
      exact m.V.conj_inv_conj (pow_mem d _) _).mono (b := 0) (by simp)
  exact (((S.shifts hs g hp (z _) k').1.vec ((Shtuka.Equal.refl _).congr (((zFacts W I m).scale (pos one k) sz).fibre _).symm a)
    (l (pos hs k')) (l hs)).of_eq (fx k')).mono (by simp)

set_option maxHeartbeats 800000 in
theorem hasVector [S.HasAverages] (hC : Count.CountTheorem) : S.HasVector := by
  intro v x q hv fix ne
  have := S.le_top
  have := S.a.cast_nonneg (α := ℝ)
  have hV := m.small I
  have one (i : I) : 0 < (1 : I → ℝ) i := one_pos
  have op : ∀ᶠ _i in (I.𝒰 : Filter I), IsOpen (m.V.G : Set GalQ) := .of_forall fun _ => m.V.isOpen_G
  have an {P} (h : Shtuka.HoldsAtPlacesOverPrimeSequence W (fun _ : I => m.V) (fun _ => S.p) P) : ∀ᶠ ω in I.nearly fun _ => W.anchored m.V.G v, P ω :=
    Shtuka.HoldsAtPlacesOverPrimeSequence.anchored (V := fun _ => m.V) (v := fun _ => v) (by rwa [hv]) op (.of_forall fun _ => le_rfl) hV.degree
      (.of_forall fun _ => fix.degOne)
  filter_upwards [fix.vec, an (S.cross_zero one 1), an (Shtuka.HoldsAtPlacesOverPrimeSequence.goodPlace W S.good),
    an (.of_nearly (Shtuka.Z_tfae (W := W) hV one S.good (Shtuka.standard_self one))),
    Shtuka.nearly_mover W (v := fun _ => v) op] with ω vec cr ⟨g, hp⟩ tfae mv δ const
  let x' i := m.V.conj (W.mover v (ω i)) (x i)
  let A i := m.V.ρ (W.frob (ω i)) ^ S.j₀ i
  let B i := m.V.ρ (W.frob (ω i) ^ S.j₀ i)⁻¹
  have inv : ∀ᶠ i in I.𝒰, m.V.ρ (W.frob (ω i) ^ S.j₀ i) = A i ∧ A i * B i = 1 ∧ B i * A i = 1 := Eventually.mono g.degOne fun i d => by
    simp only [A, B, ← m.V.map_pow d, m.V.mul_inv (pow_mem d _), m.V.inv_mul (pow_mem d _), and_self]
  have comm : ∀ᶠ i in I.𝒰, Commute (m.V.ρ (W.frob (ω i))) (x' i) := by
    filter_upwards [mv, fix.commute] with i ⟨a, b⟩ c
    rw [Preworld.frob_eq_mover a, m.V.map_conj b fix.degOne, commute_iff_eq, ← m.V.conj_map_mul b, ← m.V.conj_map_mul b, c.eq]
  have norm : ∀ᶠ i in I.𝒰, m.tr (m.d (x' i) * x' i) - q i ∈ mults ℤ_[2] ℤ_[2] (S.n i) := by
    filter_upwards [mv, fix.norm _ S.modulus] with i ⟨_, b⟩ h
    obtain ⟨c, hc⟩ := m.scalar _ b
    have hc' : m.d (m.V.ρ (W.mover v (ω i))) = c • m.V.ρ (W.mover v (ω i))⁻¹ := by
      simpa [← mul_assoc, m.V.inv_mul b] using congrArg (m.V.ρ (W.mover v (ω i))⁻¹ * ·) hc
    have k : m.d (m.V.ρ (W.mover v (ω i))⁻¹) * (c • 1) = m.V.ρ (W.mover v (ω i)) := by
      simpa [m.d_d] using (congrArg m.d hc').symm
    have : m.d (x' i) = m.V.conj (W.mover v (ω i)) (m.d (x i)) := by
      simp only [x', GalRep.conj_apply, m.d_mul, hc']
      rw [← k]
      simp [mul_assoc]
    rwa [this, ← m.V.conj_map_mul b, GalRep.conj_apply, hV.comm, ← mul_assoc, m.V.inv_mul b, one_mul]
  have l {s : I → ℝ} (Δ) (hs : ∀ i, 0 < s i) := (zFacts W I m).lattice Δ hs g
  have pl : ∀ᶠ i in I.𝒰, (W.pri (ω i)).frob ∈ m.V.G ∧ m.V.ρ (W.pri (ω i)).frob = m.V.ρ (W.frob (ω i)) := by
    filter_upwards [g.prime, g.notMem, g.degOne] with i a b c using ⟨(m.V.place_mem a b).2 c, m.V.place_eq a b c⟩
  have self : Shtuka.Anchored W (fun _ => m.V) (fun i => W.pri (ω i)) (fun _ => 1) ω :=
    ⟨by simpa only [W.underlyingPrime_p_eq_char] using g.toGood, pl.mono fun _ h => h.1, .of_forall fun _ => one_mem _, .of_forall fun _ => rfl⟩
  have deep : (W.fibre I ω 1).Vec (Shtuka.Z W (fun _ => m.V) 1) x' 0 := fun n t t' hn ht ht' le => by
    have := (zFacts W I m).vector (z := x') self self ((pl.and comm).mono fun i ⟨a, b⟩ => by rwa [a.2]) hn ht ht'
    simp only [GalRep.conj_one, LinearMap.id_apply] at this
    exact this (fun s hs => S.vec_scale hs g hp comm vec n t t' hn ht ht' le) 1 1 one (Shtuka.standard_self one).sizeLE
  have co := S.mor_of_bdd ((Adic.finer_zero ω 1).bdd (((tfae (fun i => m.d (x' i)) 0).out 1 4).1
    ((((W.generic_finer _).bdd (Adic.dagger W m one)).vec deep (l 1 one) (l 1 one)).mono (by simp))))
    (τ' := 1) zero_le_one (by simp) (by linarith)
  have pos₀ := S.scale_pos one S.j₀
  have sh := S.shifts (Δ := 0) pos₀ g hp ((Index.SizeLE.zero 0).congr (.of_forall fun _ => by simp)) S.j₀
  rw [show (fun i => (S.p : ℝ) ^ S.j₀ i * ((1 : I → ℝ) i / S.p ^ S.j₀ i)) = 1 from
    funext fun i => mul_div_cancel₀ _ (pow_pos (Nat.cast_pos.2 S.prime.pos) _).ne'] at sh
  have sw := S.state_wide one (W.fibre I ω 0) 1
  have s1 := S.state_box (l 0 one) 1
  have s0 := S.state_box (l 0 pos₀) 1
  have sb := S.state_β (W.fibre I ω 0) 1
  have back : (W.fibre I ω 0).Mor (S.wide 1 1) (S.box (Shtuka.Z W (fun _ => m.V) fun i => (1 : I → ℝ) i / S.p ^ S.j₀ i) 1)
      fun i => Res.map (S.n i) (.mulRight ℤ_[2] (B i)) := by
    refine (mor_smul_iff (inv_pos.2 (rank_pos m))).1 (((S.state_rescaledSpreadFlag one _ 1).mor_iff (S.state_Z pos₀ _ 1)).2 fun x hx => ?_)
    obtain ⟨z, hz, rfl⟩ := (S.N_rescaledSpreadFlag_eq_map one pos₀ g.degOne zero_le_one (by linarith) cr).le hx
    rwa [hom_hom, hom_congr (f' := fun _ => .id _), hom_id]
    exact inv.mono fun i h => Res.hom_ext fun y => congrArg (Res.mk _ _) (show y * A i * B i = y by rw [mul_assoc, h.2.1, mul_one])
  have fx : ∀ᶠ i in I.𝒰, m.V.conj (W.frob (ω i)) (A i * x' i) = A i * x' i := (comm.and g.degOne).mono fun i ⟨c, d⟩ => by
    rw [GalRep.conj_apply, (((Commute.refl _).pow_right _).mul_right c).eq, mul_assoc, m.V.mul_inv d, mul_one]
  have cA : ∀ᶠ i in I.𝒰, A i * x' i = x' i * A i := comm.mono fun i c => (c.pow_left _).eq
  let L i : m.O →ₗ[ℤ_[2]] ℤ_[2] :=
    formAt m.tr (m.d (x' i)) ∘ₗ m.V.conj (W.frob (ω i) ^ S.j₀ i)⁻¹ ∘ₗ LinearMap.mulRight ℤ_[2] (B i)
  have val : ∀ᶠ i in I.𝒰, L i (A i * x' i) - q i ∈ mults ℤ_[2] ℤ_[2] (S.n i) := by
    filter_upwards [norm, inv, cA] with i h ⟨a, b, b'⟩ c
    have e : A i * x' i * m.V.ρ (W.frob (ω i) ^ S.j₀ i)⁻¹ = x' i := by rw [c, mul_assoc, b, mul_one]
    simp only [L, B, LinearMap.comp_apply, LinearMap.mulRight_apply, GalRep.conj_apply, formAt_apply, e, inv_inv, a]
    rwa [mul_assoc (B i), ← c, ← mul_assoc, b', one_mul, hV.comm]
  have m0 := (sb.mor_iff s1).1 (S.mor_of_bdd vec zero_le_one (τ' := 1) (by simp) (by linarith))
  have m1 := (s1.mor_iff s0).1 (S.mor_of_bdd sh.1 zero_le_one (τ' := 1) (by simp) (by linarith))
  have m2 := (s0.mor_iff s1).1 (S.mor_of_bdd sh.2 zero_le_one (τ' := 1) (by simp) (by linarith))
  have into : (W.fibre I ω 0).Mor (S.β 1) (S.wide 1 1) (Lang.ray ℤ_[2] S.n fun i => A i * x' i) := by
    refine (sb.mor_iff sw).2 fun y hy => ?_
    have k := (s0.mor_iff sw).1 cr _ (m1 _ (m0 y hy))
    rw [S.map_ray, S.map_ray] at k
    refine Set.mem_of_eq_of_mem (DFunLike.congr_fun (hom_congr ?_) y) k
    filter_upwards [inv] with i ⟨a, _, b⟩
    simp only [Lang.ray]
    rw [LinearMap.mulRight_apply, GalRep.conj_apply, a, mul_assoc _ (B i), b, mul_one]
  have out : (W.fibre I ω 0).Mor (S.wide 1 1) (S.β 1) fun i => Res.map (S.n i) (L i) := by
    refine (sw.mor_iff sb).2 fun y hy => ?_
    have k := (s1.mor_iff sb).1 co _ (m2 _ ((sw.mor_iff s0).1 back y hy))
    simpa only [L, hom_hom, Res.map_comp] using k
  have free (c) (hc : I.IntSize c 0) (y) (hy : y ∈ (W.fibre I ω 0).N (S.wide 1 1)) (z : times (W.fibre I ω 0) c y = 0) : y = 0 := by
    have := S.eq_zero_of_times (l 0 pos₀) zero_le_one (by linarith) hc ((sw.mor_iff s0).1 back y hy)
      (by rw [← hom_times, z, map_zero])
    refine hom_injective (inv.mono fun i h => ?_) (this.trans (map_zero _).symm)
    exact Adic.map_injective (.mulRight ℤ_[2] (A i)) (fun y => by simp only [LinearMap.mulRight_apply, mul_assoc, h.2.2, mul_one]) _
  obtain ⟨u, c, w, c0, hc, hw, mor⟩ := S.exists_vector hC const (e := fun i => A i * x' i) (l := L)
    (Index.Negligible.intSize fix.negligible ne) val fx into out free
  refine ⟨u, fun i => c i • (A i * x' i), c, w, c0, hc, hw, fx.mono fun i h => by rw [map_zsmul, h], ?_, mor⟩
  filter_upwards [norm, hp, g.degOne] with i h hp d
  convert zsmul_mem h ((c i * (S.p : ℤ) ^ S.j₀ i) ^ 2) using 1
  rw [map_zsmul, smul_mul_smul_comm, m.d_mul, mul_assoc, ← mul_assoc (m.d (A i)), (S.frob_mul hp d _).2, ← zsmul_eq_mul,
    mul_smul_comm, map_zsmul, map_zsmul]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end ShtukaTheory.Positive.Setting
