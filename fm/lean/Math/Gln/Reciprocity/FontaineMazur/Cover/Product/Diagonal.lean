import Gln.Reciprocity.FontaineMazur.Cover.Product.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Product.Lattice
import Gln.Reciprocity.FontaineMazur.Cover.Defect.Basic
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Rank
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E E' T : Bundle Λ} {d d' ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}
  {a c : ℝ → ℝ} {L D : Pt K → ℝ}

open Product

theorem Product.eventually_small (pos : 0 < ε) : ∀ᶠ Δ in thin K, IsDivisor Δ ∧ 0 < deg Δ ∧ deg Δ ≤ ε := by
  refine eventually_thin.2 ⟨1, one_pos, fun χ hχ h0 _ => ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (div_pos pos h0)] with t ht
  rw [deg_smul]
  exact ⟨hχ.isDivisor.smul ht.1.le, mul_pos ht.1 h0, (le_div_iff₀ h0).1 ht.2⟩

theorem Product.eventually_isDiagonal {X : Scales ℕ} [X.IsFar] {t : Tensor E E' T} (hd : 0 < d') (pos : 0 < ε) :
    ∀ᶠ m in X.diagonals d S d' S' t, 0 < deg m.1 / d' ∧ X.IsDiagonal d S d' S' t ε m.1 m.2 := by
  rw [Scales.eventually_diagonals]
  filter_upwards [Ioc_mem_nhdsGT pos] with η ⟨_, hη⟩
  filter_upwards [Product.eventually_small one_pos] with Δ ⟨_, h0, _⟩ U ⟨codim, ⟨U₀, near, rank⟩, height⟩
  exact ⟨by positivity, codim.trans (by gcongr), ⟨U₀, near.trans (by gcongr), rank.trans (by gcongr)⟩,
    height.mono (by gcongr)⟩

namespace IsWeakCurve

variable (hS : IsWeakCurve V d S) (hS' : IsWeakCurve V d' S') (X : Scales ℕ) [X.IsFar] [law.Along X]
  (t : Tensor E E' T)
include hS hS'

theorem diagonal_hasLattice (hc : BaseCurve.IsDivisor c) (lt : Weil.deg c < d) (pos : 0 < ε) :
    ∀ᶠ m in X.diagonals d S d' S' t, X.HasLattice V d S t c (t.left (S (base c)) ⊔ m.2)
      ((X.farSections S' m.1).red (X.farDepth V (base c))) (ε * (deg m.1 / d')) := by
  have := hS'.isSpace
  have d0 := hS.pos
  have d0' := hS'.pos
  have c0 : 0 ≤ Weil.deg c := integral_nonneg hc.nonneg
  obtain ⟨η, η0, hη, small⟩ := exists_mul_le (2 + 5 * d + 5 * d' + Weil.deg c) pos (lt_min d0' (sub_pos.2 lt))
  rw [le_min_iff] at hη
  filter_upwards [eventually_isDiagonal d0' η0, (hS'.eventually_exists_isFibre X η0).diagonals,
    (hS'.eventually_val_farSections X).diagonals]
    with ⟨Δ, U⟩ ⟨ζ0, codim, ⟨U₀, near, rank⟩, _⟩ ⟨Y, nearY, valY, top, ge, bot⟩ hval
  dsimp only at *
  generalize deg Δ / d' = ζ at *
  refine (((HasJets.mk hS hc.nonneg hc.integrable lt).hasDefect_of_farRank X t U₀ _).hasLattice.of_dist _).mono ?_
  have rank' : X.farRank d S t (U₀ ⊓ t.left (S (base c))) Y ≤ 2 * η * ζ := by
    linarith [hS.farRank_mono t (inf_le_left : U₀ ⊓ t.left (S (base c)) ≤ U₀) (le_refl Y),
      hS.farRank_le_add t U₀ Y (X.farSections S' Δ), (relVal_le_of_dist nearY).2]
  have roch := hS.val_le_of_slopes t (U := U₀ ⊓ _) (m := 2 * d') hc.base inf_le_right
    (bot.mono (by rw [deg_base]; linarith)) (top.mono (by linarith)) (by positivity)
  have degY := ge.le_deg
  rw [IsNeutral.deg_top, Bundle.val_top, IsSpace.dim_eq] at degY
  have near' : dist (U₀ ⊔ t.left (S (base c))) (t.left (S (base c)) ⊔ U) ≤ η * ζ := by
    rw [sup_comm _ U, dist_comm]
    exact (dist_sup_sup_le_add ..).trans (by simpa using near)
  rw [deg_base] at roch
  rw [hval, relVal]
  linarith [mul_le_mul_of_nonneg_left rank c0, mul_le_mul_of_nonneg_left rank' (by positivity : 0 ≤ d + 2 * d'),
    mul_le_mul_of_nonneg_left near' d0.le, mul_le_mul_of_nonneg_right small ζ0.le,
    mul_le_mul_of_nonneg_left (le_of_abs_le ((abs_val_sub_val_le U U₀).trans near)) d0.le,
    mul_le_mul_of_nonneg_left (neg_le_of_abs_le valY) (by linarith : 0 ≤ d - Weil.deg c + d' - η),
    (by positivity : 0 ≤ η * η * ζ)]

theorem diagonal_hasLattice_sup (hc : BaseCurve.IsDivisor c) (lt : Weil.deg c < d) (pos : 0 < ε) :
    ∀ᶠ m in X.diagonals d S d' S' t, ∀ D, IsDivisor D → D ≤ base c → X.HasLattice V d S t c (t.left (S D) ⊔ m.2)
      ((X.farSections S' m.1).red (X.farDepth V D)) (ε * (deg m.1 / d')) := by
  have := hS'.isSpace
  filter_upwards [hS.diagonal_hasLattice hS' X t hc lt pos] with m h D hD le
  have := h.sup ((HasJets.mk hS hc.nonneg hc.integrable lt).hasDefect_sections X t hD le).hasLattice
  rwa [Sub.red_sup_vadd (X.farDepth_mono V hD.integrable hc.base.integrable le), add_zero, sup_right_comm,
    sup_of_le_right (t.left_mono (hS.anti hD hc.base le))] at this

theorem diagonal_relVal (hc : BaseCurve.IsDivisor c) (lt : Weil.deg c < d) (pos : 0 < ε) :
    ∀ᶠ m in X.diagonals d S d' S' t, ∀ R L D, IsDivisor L → IsDivisor D → L + D ≤ base c →
      |relVal (t.left (S L) ⊓ t.right R) (t.left (S (L + D)) ⊔ m.2) -
        lengthMod (X.farDepth V D) (X.old R) (X.farSections S' m.1) / d| ≤ ε * (deg m.1 / d') := by
  have := hS'.isSpace
  filter_upwards [hS.diagonal_hasLattice_sup hS' X t hc lt (mul_pos hS.pos pos)] with m h R L D hL hD le
  have key := ((HasJets.mk hS hc.nonneg hc.integrable lt).hasDefect_product X t hL
    ((le_add_of_nonneg_right hD.nonneg).trans le) R).hasLattice.abs_relVal_le (h _ (hL.add hD) le)
  have mono := X.farDepth_mono V (hL.add hD).integrable hc.base.integrable le
  rw [X.farDepth_add V hL.integrable hD.integrable] at key mono
  rw [relVal_cut_red (X.farDepth_nonneg V hL) (X.farDepth_nonneg V hD) mono,
    relVal_sup_eq_of_le (le_sup_of_le_left (t.left_mono (hS.anti (hL.add hD) hc.base le)))] at key
  rw [sub_div' hS.pos.ne', abs_div, abs_of_pos hS.pos, div_le_iff₀ hS.pos, mul_comm _ d]
  linarith

theorem diagonal_mul_le (hc : BaseCurve.IsDivisor c) (lt : Weil.deg c < d) (hD : IsDivisor D) (pos : 0 < ε) :
    ∀ᶠ m in X.diagonals d S d' S' t, ∀ L, IsDivisor L → L + D ≤ base c →
      relVal (t.left (S L) ⊓ t.right (S' D)) (t.left (S (L + D)) ⊔ m.2) ≤ ε * (deg m.1 / d') := by
  filter_upwards [hS.diagonal_relVal hS' X t hc lt (half_pos pos),
    (hS'.eventually_lengthMod_le X hD (mul_pos hS.pos (half_pos pos))).diagonals] with m h len L hL le
  rw [mul_assoc, ← div_le_iff₀' hS.pos] at len
  linarith [le_of_abs_le (h (S' D) L D hL hD le)]

theorem diagonal_codim (hc : BaseCurve.IsDivisor c) (lt : Weil.deg c < d) (pos : 0 < ε) :
    ∀ᶠ m in X.diagonals d S d' S' t, ∀ D, IsDivisor D → D ≤ base c →
      |d * (1 - val (t.left (S D) ⊔ m.2)) - deg D * (deg m.1 / d')| ≤ ε * (deg m.1 / d') := by
  have := hS'.isSpace
  filter_upwards [hS.diagonal_hasLattice_sup hS' X t hc lt pos, (hS'.eventually_val_farSections X).diagonals]
    with m h hval D hD le
  convert (h D hD le).abs_val_le using 2
  rw [Sub.val_red (X.farDepth_nonneg V hD), X.size_farDepth V hD.integrable, hval, IsSpace.dim_eq]
  ring

end IsWeakCurve

end FontaineMazurTheory.Cover
