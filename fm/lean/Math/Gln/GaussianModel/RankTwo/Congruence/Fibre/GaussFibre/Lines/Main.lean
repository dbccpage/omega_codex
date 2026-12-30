import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.ChainOfCuts
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.Proportions.Main
import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Lines.WindowFilling.Main
import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Main
import Gln.GaussianModel.RankTwo.Points.Grid.RowRuleTransfer

namespace RankTwoForms.Congruence.Fibre.Lines
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Points Points.Grid Component.JetRanks
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W}

structure HasDegrees (A : F.Pt → F.K.Sub Unit) [HasLim A] (φ : F.K.Map Unit Unit) (σ a b : ℝ) : Prop where
  basis : Function.Bijective φ
  up : φ.act (ball 0) ≤ ball 0
  down : ball 0 ≲ φ.act (ball 0)
  pos : 0 < σ
  rank : ∀ᶠ z in F.typicalPt, rk (A z) = 1 - σ
  column : ColumnRule F (Grid.levels W) (sampledSystem₂ ⊤ A) a
  row : F.Algebraic F.typicalPt A (σ * b)

variable {A : F.Pt → F.K.Sub Unit} [HasLim A] {φ : F.K.Map Unit Unit} {σ a b : ℝ}

theorem HasDegrees.preimage [IsRich L] (h : HasDegrees A φ σ a b) :
    F.Algebraic F.typicalPt (φ.preimage <| A ·) (σ * b) ∧ ∀ᶠ z in F.typicalPt, rk (φ.preimage (A z)) = 1 - σ := by
  let e := AddEquiv.ofBijective φ h.basis
  let ψ : F.K.Map Unit Unit := ⟨e.symm, φ.graph.comap (.pull Sum.swap), fun x y => by
    rw [e.symm_apply_eq, eq_comm]; refine .trans ?_ (Lin.Map.rel_graph (f := φ)); simp [Lin.Sub.Rel, ← Function.comp_def]⟩
  have k : ψ.ker = ⊥ := SetLike.ext fun x => by simpa using show ψ x = 0 ↔ x = 0 from e.symm.map_eq_zero_iff
  have eq (X) : φ.preimage X = ψ.image X := SetLike.ext fun x => by
    rw [Lin.Map.mem_preimage, Lin.Map.mem_image]; exact Set.ext_iff.1 (e.toEquiv.image_symm_eq_preimage X).symm x
  simp only [eq]; exact ⟨h.row.image k, h.rank.mono fun z r => by simpa [excess_eq_rank_sub_rank_inf₂, k, r] using excess_image₂ ψ (A z) ⊥⟩

theorem HasDegrees.bezout [IsRich L] [F.Principal] [Countable F.I] (h : HasDegrees A φ σ a b) (p : 0 ≤ a) (r m : ℕ) [NeZero m] : ∀ᶠ x in axes F, ∃ i : ℕ, ∀ᶠ D in atTop,
    ∀ᶠ q in atTop, ∀ᶠ M in atTop, ∀ [NeZero M], ∀ᶠ u in atTop, x.rank m r D q M u (φ.preimage <| A ·) i ⊤ ≤ σ * m * (1 + a + 2 * b + 17 * m) := by
  obtain ⟨U, u, o⟩ := exists_on φ.graph
  filter_upwards [eventually_off A, eventually_avoids u] with x off d
  obtain ⟨g, e⟩ := x.copy
  obtain ⟨i, k⟩ := conservation_posPart x.P x.disjoint (.of_forall fun _ => .neg_left (LocalRingAtPrime.associated_dir _)) off h.basis (On.compl o d) h.up h.down h.pos p h.rank
    (e ▸ h.column.move g) h.row h.preimage.1 (Fin m) zero_le_one r
  refine ⟨i, (eventually_ge_atTop i).mono fun D l => (k D l).mono fun q k => (eventually_ge_atTop i).mono fun M n _ => (k M n).mono fun u k => ?_⟩
  replace k := k (Fin (2 * D)) i _ le_rfl (by simp) le_rfl (by rw [Nat.cast_le, Nat.card_fin]; omega)
  rw [← draw_apply] at k; replace k := ((drawMean F).mono fun _ => le_posPart _).trans k
  simp only [Weight.map_sub, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq, Nat.card_fin] at k
  rw [x.rank_top]; linarith only [k]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}

theorem typical_wears [IsRich L] (R : S.Realises Y) : ∀ᶠ F : Far W in typicalFar W, ∀ [F.Principal] [Countable F.I] f, ∀ γ > 0, ∃ C, ∀ a b D : ℝ, 1 ≤ b → C * b ≤ a → a ≤ D →
    ∀ᶠ s in smallSkew, ∀ (A : F.Pt → F.K.Sub Unit) [HasLim A] [F.gauss.IsMeanExchangeable A] φ σ, HasDegrees A φ σ a b →
      ((sampledSystem₂ ⊤ fun z => φ.preimage (A z)).map red).SampledCutSharesBounded F.gauss (((F.sample R f).plain (.replicate ⌊D / s.1⌋₊ (skew s.1 s.2).mirror)).map red)
        ((1 + γ) * a / D) γ := by
  filter_upwards [typical_fills R] with F fills _ _ f γ hγ
  obtain ⟨k, hk, e⟩ : ∃ k > 0, γ * k = 1204 := ⟨1204 / γ, by positivity, by field_simp⟩
  refine ⟨max 3 ((22 + 17 * k + 2 * γ) / γ), fun a b D hb l hD => ?_⟩
  rw [max_mul_of_nonneg _ _ (by positivity), max_le_iff, div_mul_eq_mul_div, div_le_iff₀ hγ] at l
  obtain ⟨r, r1, r2⟩ : ∃ r : ℕ, r ≤ D - 1 ∧ D - 1 < r + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, k * b ≤ m ∧ m < k * b + 1 := ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hr : 0 < r := Nat.cast_pos.1 (by linarith : (0 : ℝ) < r)
  have hm : 0 < m := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) m1)
  have := NeZero.of_pos hm
  have D0 : 0 < D := by linarith
  filter_upwards [fills f r m _ D hr hm (half_pos hγ), smallSkew_mem one_pos,
    eventually_smallSkew (p := fun _ _ ρ => D ≤ ρ) (fun _ => (eventually_ge_atTop D).mono fun _ h _ _ _ => h) 0] with s fills δ ρ A _ _ φ σ h
  replace ρ := ρ 0 (by simp)
  have hi := (le_div_iff₀ δ.1).1 (Nat.floor_le (div_pos D0 δ.1).le)
  replace fills := fills _ (by linarith [(div_lt_iff₀ δ.1).1 (Nat.lt_floor_add_one (D / s.1)), δ.2]) hi
  generalize ⌊D / s.1⌋₊ = j at *
  have block := (F.algebraic_plain F.typicalPt R f (.replicate j (skew s.1 s.2).mirror)).mono le_rfl (d' := 1 / 2 ^ j * b) (by
    have := (div_le_one_of_le₀ (hi.trans ρ) (D0.le.trans ρ)).trans hb
    simpa [δ.1, D0.trans_le ρ, mul_div_assoc] using this)
  set V : Samp F.K F.Pt := (F.sample R f).plain (.replicate j (skew s.1 s.2).mirror)
  have size : V.size = 1 := Sample.size_plain ..
  have rank (z) : V.rank z = 1 / 2 ^ j := (Sample.rank_plain (F.sample R f) ..).trans (by simp)
  have rb (z) : rk (V.kernel z) = 1 - 1 / 2 ^ j := by simp [← rank z, Samp.rank, Samp.source_eq_top size, excess_eq_rank_sub_rank_inf₂]
  have old : F.gauss.IsMeanExchangeable (φ.preimage <| A ·) := by unfold Lin.Map.preimage relPreimage; infer_instance
  have w := wears_of_bezout (b := 2 * b) (shares F) ((Samp.samp_top_kernel size).symm ▸ fills) le_sup_right h.preimage.2 rb (block.mono le_rfl (by gcongr; linarith))
    (fun g _ o o' => (algebraic_sup h.preimage.1 (block.perm g) o o' h.preimage.2 (.of_forall fun z => by simpa using rb z)).mono le_rfl (le_of_eq (by ring)))
    (h.bezout (by linarith) r m) h.pos (by positivity) (by linarith) (by positivity) hr hm
  have mean : (F.gauss fun z => exc ⊤ (red (φ.preimage (A z)))) = σ := by
    rw [F.gauss.congr_ae (g := fun _ => σ) ((h.preimage.2.filter_mono le_sup_right).mono fun z r => by simp [excess_eq_rank_sub_rank_inf₂, r])]; simp
  rw [← Samp.samp_top_kernel size]; simp only [Samp.map_sampled, red.map_top]
  refine Samp.SampledCutSharesBounded.mono (d := (1 + a + 2 * b + 17 * m) / r) (η := 301 * (2 * b) / m + γ / 2) ((Samp.cutBound_samp_iff fun _ => le_top).2 ?_) ?_ ?_
  · simpa [Samp.rank_mul', Weight.share, mean, excess_eq_rank_sub_rank_inf₂ ⊤ (red (V.kernel _)), rb] using w
  · rw [div_le_div_iff₀ (by positivity) D0]
    nlinarith [mul_le_mul_of_nonneg_left r2.le (mul_nonneg (by positivity : 0 ≤ 1 + γ) (by linarith : 0 ≤ a)), mul_le_mul_of_nonneg_left hD hγ.le,
      mul_le_mul_of_nonneg_right (by nlinarith : 3 + 2 * b + 17 * m + 2 * γ ≤ a * γ) D0.le]
  · rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left m1 hγ.le]

end RankTwoForms.Congruence.Fibre.Lines
