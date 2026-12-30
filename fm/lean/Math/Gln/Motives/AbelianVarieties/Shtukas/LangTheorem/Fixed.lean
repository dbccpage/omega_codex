import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Subgroup
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Layer
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Means
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Lang
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Function Fibre Finset Module _root_.ShtukaTheory.Count Topology

theorem fixed_vectors [StateTheory] [NoisesExist] [TameFlagLaws] (hC : CountTheorem) {I : Index} (R M Q : Type) [CommRing R] [Adic R]
    [AddCommGroup Q] [Module R Q] [Module.Free R Q] [Module.Finite R Q] (D : ℝ)
    [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {n b : I → ℕ} {ν ε : ℝ}
    (hn : I.PowSize R n ν) (le : b ≤ n) (hb : I.PowSize R b ε) (hε : 0 < ε) :
    ∃ u₀ > 0, ∃ (m : I → ℕ) (s : ∀ i, Fin (m i + 1) → ℝ), (∀ i j, 1 ≤ s i j) ∧
      ∀ {N S : I → System} (_ : ∀ i, (N i).Exact) (eS : ∀ i, (S i).Exact) {α : I → Type} [∀ i, Fintype (α i)]
        {μ : ∀ i, α i → ℝ} {Λ : ∀ i, ℝ → Rule (N i) (S i) (α i)} {C : ∀ i, α i → (N i).Flag (Res R M (n i))}
        {g : I → M →ₗ[R] Q}
        (B : ∀ i, Finset (Fin (m i + 1))) {Y : ∀ i, (S i).Flag (Res R M (n i))} {ρ : ℝ},
      (∀ i, IsFlow (μ i) (Λ i)) → (∀ i a, IsMark R (N i) (n i) (finrank R M) (C i a)) → (∀ᶠ i in I.𝒰, Surjective (g i)) →
      Tendsto (fun i => (#(B i) / (m i + 1) : ℝ)) I.𝒰 (𝓝 0) → (Fibre.self I S eS).State Y →
      (∀ j : ∀ i, Fin (m i + 1), (∀ᶠ i in I.𝒰, j i ∉ B i) →
        Under (.self I S eS) (fun i => Λ i (s i (j i)) _ (C i)) Y (fun i => Res.map (n i) (g i)) ∧
        D ≤ (Fibre.self I S eS).rk (fun i => Λ i (s i (j i)) _ (C i)) (fun _ => .id _) ∧
        (Fibre.self I S eS).rk (fun i => Λ i (s i (j i)) _ (C i)) (fun i => Res.map (n i) (g i)) ≤ ρ) →
      ∃ (J : ℕ) (x : Fin J → I → M) (u : Fin J → ℝ), (∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) ∧
        (∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i) ∧ (∀ j, u₀ ≤ u j) ∧
        (∀ j, (Fibre.self I S eS).Mor (fun i => ((u j : ℝ) • ((S i).β R (n i) (b i)))) Y (ray R n (x j))) ∧
        D - ρ - (7 * finrank R M + 6) * ε ≤ (∑ j, u j) * ε := by
  obtain ⟨w, hw⟩ := exists_nat_ge (2 * finrank R M * ν / ε)
  obtain ⟨m, s, one, H⟩ := hC I R (Fin (finrank R M)) n b ε ((D + (finrank R M - finrank R Q) * ν) / 2)
    (w + 2 + w) hn.modulus le hε hb
  refine ⟨1 / (w + 2), by positivity, m, s, one, ?_⟩
  intro N S eN eS α _ μ Λ C g₀ B Y ρ flow mk onto hB hY hyp
  set φ := Fibre.self I S eS
  have pos (i) (j) : 0 < s i j := one_pos.trans_le (one i j)
  obtain ⟨k, hk, e, he⟩ := exists_splits onto
  rw [show (finrank R M - finrank R Q : ℝ) = k by simp [← hk]] at H
  let g i : M →ₗ[R] Q := .snd R _ Q ∘ₗ (e i).symm.toLinearMap
  have hg (i) (z) : g i (e i z) = z.2 := by simp [g]
  have gg : ∀ᶠ i in I.𝒰, g₀ i = g i := he.mono fun i h => LinearMap.ext ((e i).surjective.forall.2 fun z => by rw [h, hg])
  have hh : φ.hom (fun i => Res.map (n i) (g₀ i)) = φ.hom fun i => Res.map (n i) (g i) := hom_congr (gg.mono fun i h => by rw [h])
  let E i := (Res.prod R (Fin k → R) Q (n i)).symm.trans (Res.congr (n i) (e i))
  have gE (i) (z) : Res.map (n i) (g i) (E i z) = z.2 := by
    obtain ⟨z, rfl⟩ := (Res.mk_surjective.prodMap Res.mk_surjective) z
    simp [E, Prod.map, hg]
  let κ (T : System) i := T.move (E i).toEquiv (T.oplus (T.whole _ (-1)) 0)
  have : ∀ i, ∃ (e : _ ≃+ (Fin (finrank R M) → Res R R (n i))) (t : _ → ℕ), (∀ j, t j ≤ n i) ∧
      ∑ j, (t j : ℝ) = k * n i ∧ ∀ T : System, T.Exact → κ T i = mark T e t := fun i => by
    rw [← hk]
    have lt : ∀ j, Fin.append (fun _ : Fin k => n i) (0 : Fin (finrank R Q) → ℕ) j ≤ n i := Fin.addCases (by simp) (by simp)
    refine ⟨(E i).symm.trans (append (Res.basis (Pi.basisFun R _) _) (Res.basis (finBasis R Q) _)), _, lt,
      by simp [Fin.sum_univ_add], fun T ex => ?_⟩
    rw [← move_mark _ _ lt, ← oplus_mark ex _ _ (by simp) (by simp), mark_full, mark_zero]
  choose eκ tκ lκ sκ κe using this
  have w1 : φ.State _ := state_whole (hn.modulus.sample_res R (Fin k → R)) zero_le_one
  have z1 : φ.State _ := state_zero (hn.modulus.sample_res R Q)
  have sk : φ.State fun i => κ (S i) i := (w1.oplus z1).move E
  have kill : φ.Mor (fun i => κ (S i) i) (fun _ => 0) fun i => Res.map (n i) (g i) :=
    ((w1.mor_snd z1).comp ((w1.oplus z1).move_mor E) sk (w1.oplus z1) z1).ext fun i x => by
      simpa using (gE i ((E i).symm x)).symm
  obtain ⟨_, bk⟩ := state_mark φ eS hn.modulus (y := fun i => κ (S i) i) fun i => ⟨eκ i, _, lκ i, κe i _ (eS i)⟩
  have sY (j : ∀ i, Fin (m i + 1)) := state_mean (eS := eS) (fun i => (flow i).mean (pos i (j i))) eN hn.modulus mk
  choose eC tC lC Ce using mk
  let Ψ i j := ((2⁻¹ : ℝ) • (Λ i (s i j) _ (C i) + κ (S i) i))
  let e' i (a : Option (α i)) := a.elim (eκ i) (eC i)
  let t' i (a : Option (α i)) := a.elim (tκ i) (tC i)
  have lt' (i) (a) : ∀ j, t' i a j ≤ n i := a.rec (lκ i) (lC i)
  have eΨ (i) (j) : ((2⁻¹ : ℝ) • ((Λ i (s i j) _ fun a => mark (N i) (e' i (some a)) (t' i (some a))) + (Λ i (s i j) _ fun _ => mark (N i) (e' i none) (t' i none)))) = Ψ i j := by
    obtain ⟨q, c, hq, mc⟩ := mark_eq_chart (eκ i) (lκ i)
    simp only [Ψ, e', t', Option.elim, ← Ce, κe i _ (eS i), mc, ((flow i).mean (pos i j)).const_chart hq]
  obtain ⟨j₀, hj₀⟩ := I.skolem (P := fun i j => j ∉ B i) <| (hB.eventually_lt_const one_pos).mono fun i lt => by
    by_contra! h
    simp [eq_univ_of_forall h, div_self (Nat.cast_add_one_ne_zero (R := ℝ) (m i))] at lt
  obtain ⟨Ξ, ne, lev, cnt⟩ := H N S eN eS (fun i => Option (α i)) _ _ _ e' t'
    (fun i => flow_option (eS i) (flow i)) lt' fun d' lt => by
      have hD := (hyp j₀ hj₀).2.1
      rw [(sY j₀).1.rk_id, pairing_of_self] at hD
      filter_upwards [(((sY j₀).1.normed.bounded_pair (state_whole (φ := φ) hY.sample zero_le_one).normed).tendsto.add
        (hn.tendsto.const_mul (k : ℝ))).eventually_const_le (u := 2 * d') (by linarith)] with i h
      rw [hasDepth_mean ((flow i).mean (pos i _)) (C := C i) fun a => Ce i a ▸ hasDepth_mark (eN i) _ (lC i a),
        mul_div_assoc', ← add_div, le_div_iff₀ (I.U_pos i), Real.log_pow] at h
      simp only [← mul_assoc, ← sum_mul] at h
      simp only [Fintype.sum_option, t', Option.elim, sκ, mul_assoc (2⁻¹ : ℝ), ← mul_sum _ _ (2⁻¹ : ℝ)]
      linarith
  let π i j := if j ∈ B i then j₀ i else j
  have good (j : ∀ i, Fin (m i + 1)) := hyp (fun i => π i (j i)) (hj₀.mono fun i h => by simp only [π]; split_ifs <;> assumption)
  have sΦ := (state_mean (eS := eS) (C := fun i a => mark (N i) (e' i a) (t' i a))
    (fun i => IsMean.bar (eS i) fun j => (flow_option (eS i) (flow i)).mean (pos i (π i j))) eN hn.modulus
    fun i a => ⟨_, _, lt' i a, rfl⟩).1
  simp only [eΨ] at sΦ lev
  have sΨ (j : ∀ i, Fin (m i + 1)) : φ.State fun i => Ψ i (j i) := (state_add (sY j).1 sk).smul (by norm_num)
  have same := same_bar (eS := eS) (C := Ψ) (fun j => (sΨ j).normed) B (by simpa using hB) j₀
  have rk : φ.rk (fun i => bar fun j => Ψ i (π i j)) (fun i => Res.map (n i) (g i)) ≤ ρ / 2 :=
    rk_bar_le (fun j => (sΨ _).normed) sΦ fun j => by
      have a := (good j).2.2
      rw [← (sY _).1.dim_map_N, hh, (sY _).1.dim_map_N] at a
      have b := kill.rk_le sk z1 fun _ => .id _
      have c := (sY fun i => π i (j i)).1.rk_sum_le sk (isSum_self eS _ _) fun i => Res.map (n i) (g i)
      rw [(state_add (sY _).1 sk).rk_smul (by norm_num)]
      rw [z1.rk_id, pairing_zero_left] at b
      simp only [AddMonoidHom.id_comp] at b
      linarith
  have up : φ.Mor (fun i => bar fun j => Ψ i (π i j)) (fun i => ((2⁻¹ : ℝ) • raise Y i)) fun _ => .id _ := mor_bar fun j =>
    (((under_iff (sY _).1 hY).2 (hh ▸ (under_iff (sY _).1 hY).1 (good j).1)).mor (sY _).1 hY sk (sY _).2 bk.mor_whole kill
      (fun i => (E i).toAddMonoidHom.comp (.inr _ _)) fun i y => gE i _).smul _
  obtain ⟨J, x, l, zero, fr, mor, big⟩ := subgroup_list sΦ hn le hb hε e hg ne
    (fun k lt x h => (lev k lt (ray R n x) (by simpa only [ray_one] using h)).congr (.refl _) same) (cnt ε hε)
  have bβ := box_β (φ := φ) (R := R) hn.modulus le
  refine ⟨J, x, fun j => (l j + 1) / (w + 2), fun j => ((zero j).and gg).mono fun i h => h.2 ▸ h.1, fr,
    fun j => by dsimp only; gcongr; simp, fun j => mor_of_raise bβ hY (by positivity) ?_, ?_⟩
  · refine (mor_smul_iff (t := 2⁻¹) (by norm_num)).1 ?_
    convert up.comp (mor j) (bβ.smul (by positivity)) sΦ ((state_raise hY).smul (by norm_num)) using 2 with i
    rw [GaussianFoundations.Flag.smul_smul _ (by norm_num) (by positivity)]
    congr 1; push_cast; field_simp; ring
  · rw [← sum_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at hw
    have := mul_le_mul_of_nonneg_left rk (by positivity : (0 : ℝ) ≤ 2 * (w + 2))
    simp only [finrank_fin_fun, Fintype.card_fin, Nat.cast_add, Nat.cast_ofNat, ← hk] at big hw ⊢
    linarith [(by positivity : (0 : ℝ) ≤ ε * (2 * w * k + 6 * k + 4 * finrank R Q + 6))]

end ShtukaTheory.Lang
