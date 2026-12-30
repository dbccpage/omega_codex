import Gln.GaussianModel.RankTwo.BaseField.Existence.NumberFieldCodesDefs
import Gln.GaussianModel.Foundations.Theta.Main
import Gln.GaussianModel.Foundations.CodesAndCurves.Translation

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Theta GaussianFoundations.Motives Maass Filter Topology Finset Module
open GaussianFoundations.Ideles hiding Class
variable {K : Type} [Field K] [NumberField K] {L L' : Lin} [World L] [World L'] {N : ℕ} {C : ℝ}

theorem eventually_isTheta (𝓜 : LargeMatrices K L) (H : Marks.HasCharges L C) (n : N ≠ 0) : ∀ᶠ c in atTop,
    ∀ {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) c L') (D : PrimeDivisors L' (Spot K)), (∀ n p, Λ.term n (D.div p) = c n • 𝓜.div p) →
      ∃ M A, IsTheta D M A ∧ ∀ u, A u = A 1 → u ∈ U K N := by
  obtain ⟨_, B⟩ := exists_bubbles 𝓜
  have := Marks.marksSeparate 𝓜 B H
  let q := toQuotient (U K N) isCompact_U.isClosed fun _ => pos_of_U
  obtain ⟨V, v, lie⟩ := q.lie n (by simp [q])
  obtain ⟨u₀, zero⟩ := Theta.exists_class K
  have v := mem_interior_iff_mem_nhds.2 ((map_continuous q.map).tendsto' 1 1 (map_one _) v)
  choose O o H using fun u (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) =>
    Theta.exists_theta B (u := u) (m.elim (· ▸ zero.1) And.left) (m.elim (· ▸ zero.2) fun h e => h.2 (e ▸ v))
  obtain ⟨T, cover⟩ := ((Ideles.isCompact_ker.diff isOpen_interior).insert u₀).elim_nhds_subcover' O o
  filter_upwards [eventually_all.2 fun u : T => H _ u.1.2] with c H 𝒰 L' _ Λ D term
  choose M A h ne using fun u => H u Λ D term
  have apart {u} (m : u ∈ insert u₀ ({u | pos u = 0} \ interior (q.map ⁻¹' V))) : Nonempty T ∧ Theta.avg (A · u) ≠ Theta.avg (A · 1) := by
    obtain ⟨i, t, m⟩ := Set.mem_iUnion₂.1 (cover m)
    refine ⟨⟨i, t⟩, fun e => ne ⟨i, t⟩ u m ?_⟩
    rw [← dist_eq_zero, dist_avg, expect_eq_zero_iff_of_nonneg fun _ _ => dist_nonneg] at e
    exact dist_eq_zero.1 (e _ (mem_univ _))
  obtain ⟨_, ne⟩ := apart (.inl rfl)
  obtain ⟨Z, q', A, -, -, faith, -, eq⟩ := (IsTheta.avg h).exists_code (.refl _) ⟨_, _, ne⟩
  have := q'.isMulCommutative
  refine ⟨_, _, IsTheta.avg h, fun u k => toQuotient_eq_one.1 <|
    (lie (q'.map.toMonoidHom.ker.map q.map.toMonoidHom) ?_).le ⟨u, (faith.injective (by rwa [← eq, ← eq] at k)).trans (map_one q'.map), rfl⟩⟩
  rintro _ ⟨u, (k : q'.map u = 1), rfl⟩
  by_contra n
  exact (apart (u := u) (.inr ⟨(q'.pos_map u).symm.trans (k ▸ Z.pos_one), fun m => n (interior_subset m :)⟩)).2 (by rw [← eq, ← eq, k, map_one])

theorem exists_adjusted {𝒰 c} (Λ : ModelUltralimit 𝒰 (fun _ => L) c L') (d : ℕ+) {c' : ℕ → ℝ} (p : ∀ n, 0 < c' n) (e : ∀ᶠ n in 𝒰, c' n = d * c n) :
    ∃ Λ' : ModelUltralimit 𝒰 (fun _ => DegreeRescaled L d) c' L', ∀ n V, DegreeRescaled.div (Λ'.term n V) = (c' n / (d * c n)) • Λ.term n V := by
  have d0 : (0 : ℝ) < d := mod_cast d.2
  have r n : 0 < c' n / (d * c n) := div_pos (p n) (mul_pos d0 (Λ.pos n))
  replace e : ∀ᶠ n in 𝒰, c' n / (d * c n) = 1 ∧ ∀ x, d * x / c' n = x / c n := e.mono fun n e =>
    ⟨by rw [← e, div_self (p n).ne'], fun x => by rw [e, mul_div_mul_left _ _ d0.ne']⟩
  refine ⟨{
    pos := p, To := Λ.To, to_top := Λ.to_top, to_inf := Λ.to_inf, to_map := Λ.to_map, to_comap := Λ.to_comap, to_congr := Λ.to_congr, exists_to := Λ.exists_to
    tendsto_rk := Λ.tendsto_rk, to_perm := Λ.to_perm, exists_to_on := Λ.exists_to_on, le_atTop := Λ.le_atTop
    term n := show L'.Div →ₗ[ℝ] L.Div from (c' n / (d * c n)) • Λ.term n
    ht_le_iff h := (Λ.ht_le_iff h).trans (forall₂_congr fun _ _ => eventually_congr (e.mono fun n e => by simp only [← e.2]; rfl))
    term_sup n D E := (congrArg _ (Λ.term_sup n D E)).trans ((OrderIso.smulRight (β := L.Div) (r n)).map_sup ..)
    div_ext h := Λ.div_ext fun n => smul_right_injective L.Div (r n).ne' (h n)
    exists_div D C h := (Λ.exists_div (C := C) (fun n => (c' n / (d * c n))⁻¹ • DegreeRescaled.div (D n)) ((h.and e).mono fun n ⟨h, e⟩ => by
      rw [e.1, inv_one, one_smul, ← e.2]; exact h)).imp fun _ k n => (eq_inv_smul_iff₀ (r n).ne').1 (k n)
    tendsto_divisorDegree D := (Λ.tendsto_divisorDegree D).congr' (e.mono fun n e => by simp only [e.1, one_smul, ← e.2]; rfl)
    tendsto_vol D _ _ h := (Λ.tendsto_vol D h).congr' (e.mono fun n e => by simp only [e.1, one_smul, ← e.2]; rfl)
    exists_lim_of_on s o t := Λ.exists_lim_of_on s o fun ε q => (t ε q).imp fun _ h => (h.and e).mono fun n ⟨h, e⟩ => by simp only [← e.2]; exact h },
    fun _ _ => rfl⟩

variable {τ : Scale} in
@[simps] def spotDiv (W : AllFields τ L) (i : K →+* Qbar) : PrimeDivisors L (Spot K) where
  div v := (finrank ℚ K : ℝ) • (W.wide i).div v
  div_nonneg _ := smul_nonneg (Nat.cast_nonneg _) ((W.wide _).div_nonneg _)
  divisorDegree_div _ := by simp [Wide.divisorDegree_div, W.unit_wide, finrank_pos.ne']
  div_inf h := ((OrderIso.smulRight (β := L.Div) (Nat.cast_pos (α := ℝ).2 (finrank_pos (R := ℚ) (M := K)))).map_inf ..).symm.trans
    (by rw [(W.wide _).div_inf h]; exact smul_zero (finrank ℚ K : ℝ))

theorem exists_rate (W : AllFields .factorial L) (H : Marks.HasCharges L C) (i : K →+* Qbar) (n : N ≠ 0) : ∃ b : ℕ → ℝ,
    ∀ {e : ℕ → ℕ+} {𝒰} {L' : Lin} [World L'] (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun n => e n) L'), (∀ᶠ n in atTop, b n ≤ e n) →
      ∃ M A, IsTheta (spotDiv (.stretch Λ fun _ => W) i) M A ∧ ∀ u, A u = A 1 → u ∈ U K N := by
  refine (eventually_atTop.1 (eventually_isTheta (W.large i (Classical.arbitrary _)) (DegreeRescaled.hasCharges H) n)).imp fun b h e 𝒰 L' _ Λ l => ?_
  have d := finrank_pos (R := ℚ) (M := K)
  obtain ⟨Λ', t⟩ := exists_adjusted Λ (AllFields.degree K) (c' := fun n => max (b n) (finrank ℚ K * e n)) (fun n => by positivity)
    (Λ.le_atTop (l.mono fun n l => max_eq_right (l.trans (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 d)))))
  refine h _ (fun _ => le_max_left ..) Λ' _ fun n p => DegreeRescaled.div.injective ?_
  rw [t, map_smul, AllFields.large, Wide.large_div, Wide.div_rescaleDegree]
  simp [smul_smul, d.ne']

end RayClassTheory
