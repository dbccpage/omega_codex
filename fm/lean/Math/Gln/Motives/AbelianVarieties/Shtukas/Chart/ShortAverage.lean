import Gln.Motives.AbelianVarieties.Shtukas.Chart.ShortDefs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ShortAlgebra
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ShortMean
import Gln.Motives.AbelianVarieties.Shtukas.State.Basic
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Short
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology TensorProduct Adic

theorem eventually_dist_clip_le {I : Index} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y : ∀ i, GaussianFoundations.Flag (L i)} (h : I.Tame y) {η : ℝ}
    (pos : 0 < η) : ∀ᶠ B in atTop, ∀ᶠ i in I.𝒰, dist (y i) (clip (y i) (-(B * √(I.U i))) (B * √(I.U i))) ≤ η * √(I.U i) := by
  obtain ⟨b, hb, h⟩ := h _ (half_pos pos)
  filter_upwards [eventually_ge_atTop b] with B le
  filter_upwards [h] with i h
  have le' := mul_le_mul_of_nonneg_right le (I.U i).sqrt_nonneg
  have cap := clip_mem_Icc_const (y i) (neg_le_self (mul_nonneg hb.le (I.U i).sqrt_nonneg))
  generalize clip (y i) (-(b * √(I.U i))) (b * √(I.U i)) = z at h cap
  have e : clip z (-(B * √(I.U i))) (B * √(I.U i)) = z := by
    have hi : z ≤ GaussianFoundations.Flag.const (B * √(I.U i)) := cap.2.trans (FiniteCoverTheory.Flags.anchor_mono le')
    have lo : GaussianFoundations.Flag.const (-(B * √(I.U i))) ≤ z := le_trans (FiniteCoverTheory.Flags.anchor_mono (neg_le_neg le')) cap.1
    rw [clip, inf_of_le_left hi, sup_of_le_left lo]
  have := dist_truncation_le (y i) z (-(B * √(I.U i))) (B * √(I.U i))
  rw [e] at this
  linarith [dist_triangle_right (y i) (clip (y i) (-(B * √(I.U i))) (B * √(I.U i))) z]

theorem dist_clip_along_le (S : System) {X X' : Type} [AddCommGroup X] [AddCommGroup X'] [Finite X] [Finite X'] {j : X →+ X'}
    (h : ∃ r : X' →+ X, ∀ x, r (j x) = x) (y : S.Flag X) (c a b : ℝ) :
    dist ((c : ℝ) • S.along j y) (clip ((c : ℝ) • S.along j y) a b) ≤ dist ((c : ℝ) • y) (clip ((c : ℝ) • y) a b) := by
  obtain ⟨r, h⟩ := h
  obtain ⟨e, -, al⟩ := exists_along j r h
  have : clip (S.oplus ((c : ℝ) • y) (0 : S.Flag (X' ⧸ j.range))) a b = S.oplus (clip ((c : ℝ) • y) a b) 0 := by
    simp only [S.oplus_zero]
    exact (FiniteCoverTheory.Flags.map_clip _ _ _ _).symm
  rw [al, ← S.move_dil, ← S.move_truncate, S.dist_move, S.dil_oplus, GaussianFoundations.Flag.smul_zero, this]
  exact (S.dist_oplus_le _ _ _ _).trans (by rw [dist_self, add_zero])

variable (W : HeightedPlaceSystem) {I : Index} {R O M : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O] [Module.Free R O]
  [Module.Finite R O] [Nontrivial O] [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M] {n t : I → ℕ}

variable (R M) in
theorem normed_quot (hn : I.Modulus n) (le : t ≤ n) :
    ∃ C ≥ 0, ∀ᶠ i in I.𝒰, ‖W.quot (Res.down R M (n i) (t i)).ker‖ ≤ C * √(I.U i) := by
  obtain ⟨C, h⟩ := hn
  refine ⟨√(C * Module.finrank R M * Real.log (L R)), Real.sqrt_nonneg _, h.mono fun i h => ?_⟩
  rw [← Real.sqrt_mul' _ (zero_le_one.trans (I.one_le i))]
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.size_quot_sq, Res.index_ker_down (R := R) (M := M) (le i), Nat.cast_pow, Real.log_pow, Nat.cast_mul]
  have := mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (le i)).trans h)
    (mul_nonneg (Module.finrank R M).cast_nonneg (Real.log_natCast_nonneg (L R)))
  linarith

theorem eventually_norm_add_quot_le {y : ∀ i, W.Flag (Res R M (n i))} (hn : I.Modulus n) (le : t ≤ n)
    (box : (W.generic I).Box y fun i => (Res.down R M (n i) (t i)).ker) {γ : ℝ} (pos : 0 < γ) :
    ∀ᶠ i in I.𝒰, ‖y i + W.quot (Res.down R M (n i) (t i)).ker‖ ≤ γ * √(I.U i) := by
  have lim {y z : ∀ i, W.Flag (Res R M (n i))} (a : I.Normed y) (b : I.Normed z) :
      Tendsto (fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i) I.𝒰 (𝓝 ((W.generic I).pairing y z)) := by
    have e (c i) (x : W.Flag (Res R M (n i))) : ((W.generic I).red c i).flag x = x := FiniteCoverTheory.Flags.push_id x
    have := (W.generic I).tendsto_pair a b 1
    simp only [e] at this
    rwa [Fibre.pairing_eq_lim (φ := W.generic I) (y := y) (z := z) (a := fun i => GaussianFoundations.Flag.pair (y i) (z i)) fun c i => by
      rw [e, e]]
  have a := box.tame.normed
  have b : I.Normed fun i => W.quot (Res.down R M (n i) (t i)).ker := (normed_quot W R M hn le).imp fun _ h => h.2
  filter_upwards [(((lim a a).add ((lim a b).const_mul 2)).add (lim b b)).eventually_le_const
    (box.opp.trans_lt (pow_pos pos 2))] with i h
  have U := one_pos.trans_le (I.one_le i)
  rw [← mul_div_assoc, ← add_div, ← add_div, div_le_iff₀ U, GaussianFoundations.Flag.pair_self, GaussianFoundations.Flag.pair_self] at h
  rw [← sq_le_sq₀ (GaussianFoundations.Flag.norm_nonneg _) (by positivity), size_sq_coneAdd, mul_pow, Real.sq_sqrt U.le]
  linarith

variable [HeightAverageLaws]

theorem at_index {n t e : ℕ} (le : t ≤ n) (g : Fin (Module.finrank R O) → O) :
    let r : ℝ := Module.finrank R O
    let K := √(Real.log (Nat.card (Res R (O ⊗[R] M) e)))
    let Λ := ‖W.quot (Res.down R (O ⊗[R] M) n t).ker‖ + 2 * K
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid (Res R (O ⊗[R] M) n)) (c : Fin (Module.finrank R O) → ι → ℝ),
      IsChart q ∧ (mults R O e ≤ .span R (.range g) → (∀ j, ‖W.chart q (c j)‖ ≤ r * Λ) ∧
      ∀ (w : Weight) (z : AlgebraicPrime → O) (y : W.Flag (Res R M n)) (s b δ a : ℝ) (f : W.Place → ℝ), 0 < s → 0 < b → 0 ≤ a →
        (∀ k, w.Marks fun v => (Submodule.Quotient.mk (z v) : Res R O k)) →
        (∀ v, w.d v ≠ 0 → IsUnit (z v) ∧ ∃ j, z v - g j ∈ mults R O (e + 1)) →
        (∀ j, r * w.law.real {v | z v - g j ∈ mults R O (e + 1)} ≤ a) →
        dist ((r : ℝ) • y) (clip ((r : ℝ) • y) (-b) b) ≤ δ → (∀ j, dist (W.chart q (c j)) (clip (W.chart q (c j)) (-b) b) ≤ δ) →
        Integrable f (W.weighted w) →
        (∀ ω, ‖((at' W w s b ω).flag y) + ((at' W w s b ω).flag (W.quot (Res.down R M n t).ker))‖ ≤ f ω) →
        ‖W.avg w s fun v => ((r : ℝ) • W.along (times R M n (z v)) y)‖ ≤
          a * Λ + 2 * δ + √(1000 * b * √(b * (r * ((∫ ω, f ω ∂W.weighted w) + (4 * K + 2)) + 1)))) := by
  classical
  intro r K Λ
  by_cases span : mults R O e ≤ .span R (.range g)
  swap
  · exact ⟨Unit, inferInstance, _, 0, isChart_bot, fun h => (span h).elim⟩
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hK : √(Real.log (mul (Res R (O ⊗[R] M) n) (L R ^ e)).index) ≤ K := by
    refine Real.sqrt_le_sqrt (Real.log_le_log (Nat.cast_pos.2 (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite))
      (Nat.cast_le.2 (Nat.le_of_dvd Nat.card_pos ?_)))
    rw [← AddSubgroup.index_comap_of_surjective _ (f := (mults R (O ⊗[R] M) n).mkQ.toAddMonoidHom) (Submodule.mkQ_surjective _)]
    refine AddSubgroup.index_dvd_of_le (H := (mults R (O ⊗[R] M) e).toAddSubgroup) ?_
    rintro _ ⟨x, rfl⟩
    exact mem_mul.2 ⟨Submodule.Quotient.mk x, by rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]; rfl⟩
  obtain ⟨ι, _, q, ρ, c, hq, short, ramp⟩ := exists_short_rampFunction W.toSystem (free (M := M) span le) (cover span) hK
  simp only [mul, ← Res.ker_down (R := R) le] at short
  refine ⟨ι, inferInstance, q, fun j => r • c j, hq, fun _ => ⟨fun j => ?_, ?_⟩⟩
  · have := short (Pi.single j r) r hr fun k => by by_cases h : k = j <;> simp [h, hr, abs_of_nonneg hr]
    rwa [Fintype.sum_eq_single j (by simp +contextual), Pi.single_eq_same] at this
  intro w z y s b δ a f hs hb ha marks cls prob clipY clipC int hf
  let A j := {v | z v - g j ∈ mults R O (e + 1)}
  have mA : w.Marks fun v j => v ∈ A j := by
    simpa only [A, Submodule.Quotient.eq, Set.mem_ofPred_eq] using (marks (e + 1)).comp fun x j => x = Submodule.Quotient.mk (g j)
  let c' v := ∑ j, (if v ∈ A j then r else 0) • c j
  have mc : w.Marks c' := by convert mA.comp fun P => ∑ j, (if P j then r else 0) • c j
  have hc {v j} (h : v ∈ A j) : c' v = r • c j :=
    (Fintype.sum_eq_single j fun k ne => by
      rw [ite_eq_right (show v ∉ A k from fun h' => ne (class_unique span h' h)), zero_smul]).trans (by rw [ite_eq_left h])
  have mC : w.Marks fun v => times R M n (z v) := (marks n).imp fun H h σ m v d => Res.map_eq_map.2 fun x => by
    simpa [sub_tmul] using map_mem_mults ((TensorProduct.mk R O M).flip x) ((Submodule.Quotient.eq _).1 (h σ m v d))
  have main := size_avg_le W hq (r • ρ) hs hb (mC.comp fun φ => ((r : ℝ) • W.along φ y)) mc (δ := δ)
    (fun v d => (dist_clip_along_le _ (exists_retraction (cls v d).1) _ _ _ _).trans clipY)
    (fun v d => let ⟨j, h⟩ := (cls v d).2; hc h ▸ clipC j)
    (f := fun ω => r * (f ω + (4 * K + 2))) ((int.add (integrable_const _)).const_mul r) fun ω d => by
      obtain ⟨unit, j, h⟩ := cls _ d
      obtain ⟨ret, retr⟩ := exists_retraction (R := R) (M := M) (n := n) unit
      rw [hc h, System.Hom.flag_dil, ← System.dil_chart _ hq _ hr, ← System.dil_chart _ hq _ hr, ← flag_smul_add, ← flag_smul_add, dist_dil hr]
      refine mul_le_mul_of_nonneg_left ((ramp _ _ j _ ret y retr (near span h)).trans (add_le_add ?_ le_rfl)) hr
      simpa only [System.Hom.flag_quot, Res.ker_down le, mul] using hf ω
  rw [integral_const_mul, integral_add int (integrable_const _), integral_const, probReal_univ, one_smul] at main
  refine main.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  have iA (j) : Integrable (fun v => if v ∈ A j then r else 0) w.law :=
    integrable_marks (by convert mA.comp fun P => if P j then r else 0)
  rw [W.avg_chart hs hq mc]
  convert short (fun j => ∫ v, if v ∈ A j then r else 0 ∂w.law) a ha fun j => ?_
  · simp only [c', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_finsetSum _ fun j _ => (iA j).mul_const _]
    simp only [integral_mul_const]
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A j) fun v h => ite_eq_right h]
    rw [← Real.norm_eq_abs]
    exact (norm_setIntegral_le_of_norm_le_const (f := fun v => if v ∈ A j then r else 0) (s := A j) (measure_lt_top w.law _) fun v h => by
      rw [ite_eq_left h, Real.norm_of_nonneg hr]).trans (prob j)

instance shortTheorem : ShortTheorem where
  short W I R O M _ _ _ _ _ _ _ _ _ _ _ n t y w s e g z hn le box light hs span marks cls prob ε hε := by
    choose ι fin q c hq main using fun i => at_index W (M := M) (e := e) (le i) (g i)
    have hr : (0 : ℝ) < Module.finrank R O := Nat.cast_pos.2 ((Module.finrank_pos_iff_of_free R O).2 inferInstance)
    generalize (Module.finrank R O : ℝ) = r at *
    have hK := Real.sqrt_nonneg (Real.log (Nat.card (Res R (O ⊗[R] M) e)))
    generalize √(Real.log (Nat.card (Res R (O ⊗[R] M) e))) = K at main hK
    have big (a : ℝ) {γ : ℝ} (h : 0 < γ) : ∀ᶠ i in I.𝒰, a ≤ γ * √(I.U i) :=
      ((Real.tendsto_sqrt_atTop.comp I.tendsto).const_mul_atTop h).eventually_ge_atTop a
    obtain ⟨C, hC, hΛ⟩ := normed_quot W R (O ⊗[R] M) hn le
    obtain ⟨η, ⟨small, η1⟩, (hη : 0 < η)⟩ := ((((Continuous.tendsto (f := fun η : ℝ => η * (C + 4) * (2 * C + η * (C + 4)))
      (by fun_prop) 0).eventually_le_const (u := ε) (by simpa)).and (eventually_le_nhds one_pos)).filter_mono
      (nhdsWithin_le_nhds (s := .Ioi 0)) |>.and self_mem_nhdsWithin).exists
    have tameC (j) : I.Tame fun i => W.chart (q i) (c i j) :=
      Index.tame_chart (S := fun _ => W.toSystem) (B := (r * (C + 1)) ^ 2) (.of_forall hq) <| by
        filter_upwards [span, hΛ, big (2 * K) one_pos] with i a b k
        rw [← Real.sq_sqrt (zero_le_one.trans (I.one_le i)), ← mul_pow, mul_assoc]
        exact pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) (((main i a).1 j).trans (by gcongr; linarith)) 2
    have tameΛ : I.Tame fun i => W.quot (Res.down R M (n i) (t i)).ker := by
      obtain ⟨C, -, h⟩ := normed_quot W R M hn le
      refine Index.tame_chart (S := fun _ => W.toSystem) (B := C ^ 2) (.of_forall fun _ => (isReading_leftRel _).isChart)
        (h.mono fun i h => ?_)
      rw [← Real.sq_sqrt (zero_le_one.trans (I.one_le i)), ← mul_pow]
      exact pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) h 2
    obtain ⟨B, hB, clipY, clipC⟩ := ((eventually_gt_atTop 0).and ((eventually_dist_clip_le
      (box.tame.dil (t := fun _ => r) (.of_forall fun _ => le_rfl)) hη).and
      (eventually_all.2 fun j => eventually_dist_clip_le (tameC j) hη))).exists
    obtain ⟨γ, hγ, eγ⟩ : ∃ γ > 0, B * (r * (9 * γ)) = (η ^ 2 / (1000 * B)) ^ 2 :=
      ⟨(η ^ 2 / (1000 * B)) ^ 2 / (B * r * 9), by positivity, by field_simp⟩
    obtain ⟨B', hB', clipY', clipΛ⟩ :=
      ((eventually_gt_atTop 0).and ((eventually_dist_clip_le box.tame hγ).and (eventually_dist_clip_le tameΛ hγ))).exists
    have prob' (j) := ((prob j).const_mul r).eventually_le_const (u := 1 + η) (by rw [mul_inv_cancel₀ hr.ne']; linarith)
    filter_upwards [hs, span, marks, cls, eventually_all.2 prob', hΛ, clipY, eventually_all.2 clipC, clipY', clipΛ,
      light γ hγ, eventually_norm_add_quot_le W hn le box hγ, big (4 * K) hη, big (B' / B + (4 * K + 2) + r⁻¹) hγ]
      with i hs span marks cls prob hΛ clipY clipC clipY' clipΛ ⟨x, close, height⟩ opp big₁ big₂
    have hu : 0 < √(I.U i) := Real.sqrt_pos.2 (one_pos.trans_le (I.one_le i))
    rw [← Real.sq_sqrt (zero_le_one.trans (I.one_le i))]
    generalize √(I.U i) = u at hu hΛ clipY clipC clipY' clipΛ close height opp big₁ big₂ ⊢
    obtain ⟨f, int, hf, mean⟩ := exists_bound W (w i) hs (mul_pos hB hu) (mul_pos hB' hu) (mul_pos hγ hu)
      (by positivity) close height (W.height_quot _) clipY' clipΛ
    have h := (main i span).2 (w i) (z i) (y i) (s i) (B * u) (η * u) (1 + η) f hs (mul_pos hB hu) (by positivity)
      marks cls prob clipY clipC int hf
    rw [show B' * u * (γ * s i * u) / (s i * (B * u)) / (γ * u) = B' / B by field_simp] at mean
    have root : √(1000 * (B * u) * √(B * u * (r * ((∫ ω, f ω ∂W.weighted (w i)) + (4 * K + 2)) + 1))) ≤ η * u := by
      have a : r * ((∫ ω, f ω ∂W.weighted (w i)) + (4 * K + 2)) + 1 ≤ r * (9 * γ * u) := by
        rw [← mul_inv_cancel₀ hr.ne', ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hr.le
      have b : B * u * (r * (9 * γ * u)) = (η ^ 2 / (1000 * B) * u) ^ 2 := by rw [mul_pow, ← eγ]; ring
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc _ ≤ 1000 * (B * u) * √(B * u * (r * (9 * γ * u))) := by gcongr
        _ = _ := by rw [b, Real.sqrt_sq (by positivity)]; field_simp
    have a := mul_le_mul_of_nonneg_left hΛ hη.le
    have b := mul_le_mul_of_nonneg_right η1 hK
    refine (pow_le_pow_left₀ (GaussianFoundations.Flag.norm_nonneg _) (h.trans (c := ‖W.quot (Res.down R (O ⊗[R] M) (n i) (t i)).ker‖ +
      η * (C + 4) * u) (by linarith)) 2).trans ?_
    have a := mul_le_mul_of_nonneg_left hΛ (show 0 ≤ η * (C + 4) * u by positivity)
    have b := mul_le_mul_of_nonneg_right small (sq_nonneg u)
    linarith

end ShtukaTheory.Short
