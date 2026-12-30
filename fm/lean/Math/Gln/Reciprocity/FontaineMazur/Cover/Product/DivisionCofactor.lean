import Gln.Reciprocity.FontaineMazur.Cover.Product.Diagonal
import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.PositiveNullDivisor

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E E' T : Bundle Λ} {d d' ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}
  {a c : ℝ → ℝ} {L D : Pt K → ℝ}

variable {b : ℝ → ℝ}

namespace Product

abbrev cofactor (d' : ℝ) (S' : (Pt K → ℝ) → E'.Sub) (b : ℝ → ℝ) (Δ : Pt K → ℝ) : E'.Sub := S' (base ((d' - deg Δ) • b))

theorem isDivisor_of_null (h : Weil.IsNullDivisor c) : BaseCurve.IsDivisor c := ⟨h.nonneg, h.integrable⟩

theorem exists_low (hd : 0 < d') (pos : 0 < ε) : ∃ b, Weil.IsNullDivisor b ∧ Weil.deg b = 1 ∧ d' * Weil.wt b = ε :=
  ⟨_, Weil.isNullDivisor_bell.translate (log (ε / d')), by simp, by simp [exp_log (div_pos pos hd)]; field_simp⟩

theorem room (hb : BaseCurve.IsDivisor b) (one : Weil.deg b = 1) (hd : 0 < d') (hc : BaseCurve.IsDivisor c)
    (lt : d' + Weil.deg c < d) : BaseCurve.IsDivisor (d' • b + c) ∧ Weil.deg (d' • b + c) < d :=
  ⟨⟨add_nonneg (smul_nonneg hd.le hb.nonneg) hc.nonneg, (hb.integrable.smul d').add hc.integrable⟩, by
    rwa [show Weil.deg (d' • b + c) = Weil.deg (d' • b) + Weil.deg c from
      integral_add (hb.integrable.smul d') hc.integrable, Weil.deg_smul, one, mul_one]⟩

theorem isDivisor_smul (hb : BaseCurve.IsDivisor b) (h : 0 ≤ d) : IsDivisor (base (d • b) : Pt K → ℝ) := hb.base.smul h

theorem base_smul_le (hb : BaseCurve.IsDivisor b) (h : d ≤ d') : (base (d • b) : Pt K → ℝ) ≤ base (d' • b) :=
  fun _ => mul_le_mul_of_nonneg_right h (hb.nonneg _)

theorem eventually_val_cofactor (hS' : IsWeakCurve V d' S') (hb : BaseCurve.IsDivisor b) (one : Weil.deg b = 1) :
    ∀ᶠ Δ in thin K, val (cofactor d' S' b Δ) = deg Δ / d' := by
  filter_upwards [Product.eventually_small hS'.pos] with Δ ⟨_, h0, le⟩
  rw [eq_div_iff hS'.pos.ne', mul_comm, hS'.val_base (hb.integrable.smul _) (smul_nonneg (sub_nonneg.2 le) hb.nonneg)]
  simp [one, h0.le]

theorem eventually_degGE_cofactor (hS' : IsWeakCurve V d' S') (hb : Weil.IsNullDivisor b) (one : Weil.deg b = 1) :
    ∀ᶠ Δ in thin K, (cofactor d' S' b Δ).DegGE (-(d' * Weil.wt b * (deg Δ / d'))) := by
  filter_upwards [Product.eventually_small hS'.pos, eventually_val_cofactor hS' (isDivisor_of_null hb) one]
    with Δ ⟨_, h0, le⟩ hval
  rw [← hval, ← neg_mul]
  refine ((hS'.slopesGE_null (hb.smul (sub_nonneg.2 le))).mono ?_).degGE
  rw [Weil.wt_smul]
  linarith [mul_nonneg h0.le (Weil.wt_nonneg hb.nonneg)]

theorem eventually_lengthMod_cofactor (hS' : IsWeakCurve V d' S') (X : Scales ℕ) [X.IsFar] [law.Along X]
    (hb : BaseCurve.IsDivisor b) (one : Weil.deg b = 1) (pos : 0 < ε) : ∀ᶠ Δ in thin K,
      lengthMod (X.farDepth V (base (d' • b))) (X.old (cofactor d' S' b Δ)) (X.farSections S' Δ) ≤ ε * (deg Δ / d') := by
  obtain ⟨η, η0, hη, small⟩ := exists_mul_le 2 pos hS'.pos
  have h₁ := isDivisor_smul (K := K) hb (sub_nonneg.2 hη)
  have h₂ := isDivisor_smul (K := K) hb hS'.pos.le
  filter_upwards [Product.eventually_small η0, hS'.eventually_lengthMod_le X h₁ η0] with Δ ⟨hΔ, h0, le⟩ len
  refine (lengthMod_mono le_rfl (OrderHomClass.mono X.old
    (hS'.anti h₁ (isDivisor_smul hb (by linarith)) (base_smul_le hb (by linarith)))) le_rfl).trans ?_
  refine (lengthMod_le_of_depth_le (X.farDepth_nonneg V h₁)
    (X.farDepth_mono V h₁.integrable h₂.integrable (base_smul_le hb (by linarith))) _ _).trans ?_
  simp only [X.size_farDepth V h₁.integrable, X.size_farDepth V h₂.integrable, deg_base, Weil.deg_smul, one]
  linarith [mul_le_mul_of_nonneg_left (hS'.relVal_farSections_le X hΔ (X.old (S' (base ((d' - η) • b))))) η0.le,
    mul_le_mul_of_nonneg_right small (div_pos h0 hS'.pos).le]

end Product

open Product

namespace IsWeakCurve

variable (hS : IsWeakCurve V d S) (hS' : IsWeakCurve V d' S') (X : Scales ℕ) [X.IsFar] [law.Along X]
  (t : Tensor E E' T)
include hS hS'

theorem diagonal_inf_cofactor (hb : BaseCurve.IsDivisor b) (one : Weil.deg b = 1) (pos : 0 < ε) :
    ∀ᶠ m in X.diagonals d S d' S' t, val (t.right (cofactor d' S' b m.1) ⊓ m.2) ≤ ε * (deg m.1 / d') := by
  have := hS'.isSpace
  filter_upwards [eventually_isDiagonal hS'.pos (half_pos pos), (Product.eventually_small hS'.pos).diagonals]
    with m ⟨_, _, ⟨U₀, near, rank⟩, _⟩ ⟨hΔ, _, le⟩
  have bot : X.old (cofactor d' S' b m.1) ⊓ X.farSections S' m.1 = ⊥ := by
    refine CompleteMetricLattice.eq_bot_of_val_nonpos (le_of_eq ?_)
    simpa [one, hS'.pos.ne'] using hS'.val_inf_farSections_eq_max X (isDivisor_smul hb (sub_nonneg.2 le)) hΔ
  generalize cofactor d' S' b m.1 = Z at bot
  have h₁ := hS.relVal_right_le_farRank (X := X) t (t.right Z ⊓ U₀) ⊥
  rw [BotHomClass.map_bot, BotHomClass.map_bot, relVal_of_ge bot_le, Bundle.val_bot, ← bot] at h₁
  have h₂ := (hS.farRank_mono t (inf_le_left : t.right Z ⊓ U₀ ≤ _) le_rfl).trans (hS.farRank_right_le t Z (X.old Z))
  rw [relVal_eq_zero_iff.2 le_rfl] at h₂
  have h₃ := (abs_val_sub_val_le _ _).trans (dist_inf_inf_le_add (t.right Z) (t.right Z) m.2 U₀)
  rw [dist_self] at h₃
  linarith [hS.farRank_inf_le t (t.right Z ⊓ U₀) (X.old Z) (X.farSections S' m.1), le_of_abs_le h₃,
    hS.farRank_mono t (inf_le_right : t.right Z ⊓ U₀ ≤ _) (le_refl (X.farSections S' m.1))]

theorem diagonal_dist_cofactor (hb : BaseCurve.IsDivisor b) (one : Weil.deg b = 1) (hc : BaseCurve.IsDivisor c)
    (lt : d' + Weil.deg c < d) (pos : 0 < ε) : ∀ᶠ m in X.diagonals d S d' S' t, ∀ D, IsDivisor D → D ≤ base c →
      dist (t.left (S D) ⊓ t.right (cofactor d' S' b m.1) ⊔ m.2) (t.left (S (base (d' • b) + D)) ⊔ m.2) ≤
        ε * (deg m.1 / d') := by
  obtain ⟨hc', lt'⟩ := room hb one hS'.pos hc lt
  have ha := isDivisor_smul (K := K) hb hS'.pos.le
  have η0 : 0 < ε / 7 := by positivity
  have η0' := mul_pos hS.pos η0
  filter_upwards [eventually_isDiagonal hS'.pos η0', hS.diagonal_relVal hS' X t hc' lt' η0,
    hS.diagonal_codim hS' X t hc' lt' η0', hS.diagonal_inf_cofactor hS' X t hb one η0,
    (eventually_val_cofactor hS' hb one).diagonals, (eventually_lengthMod_cofactor hS' X hb one η0').diagonals]
    with m ⟨ζ0, hU, _, _⟩ rel codim inf hval len D hD le
  generalize cofactor d' S' b m.1 = Z at *
  generalize deg m.1 / d' = ζ at *
  have le' : base (d' • b) + D ≤ base (d' • b + c) := add_le_add (le_refl (base (d' • b))) le
  replace rel := le_of_abs_le (rel Z D _ hD ha (by rwa [add_comm]))
  replace codim := neg_le_of_abs_le (codim _ (ha.add hD) le')
  rw [add_comm D] at rel
  rw [ha.deg_add hD, deg_base, Weil.deg_smul, one] at codim
  rw [mul_assoc, ← div_le_iff₀' hS.pos] at len
  have dim : val (t.left (S (base (d' • b) + D)) ⊔ m.2) - val m.2 - val (S D) * ζ ≤ 2 * (ε / 7) * ζ :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right (hS.le_val hD) ζ0.le]) hS.pos
  have sum := val_sup_add_val_inf (t.left (S D) ⊓ t.right Z) m.2
  rw [t.val_inf, hval] at sum
  rw [dist_eq_two_mul_relVal, relVal_sup_eq_of_le le_sup_right]
  linarith [val_mono (inf_le_inf_right m.2 (inf_le_right : t.left (S D) ⊓ t.right Z ≤ _))]

theorem diagonal_exchange {b : ℝ → ℝ} (hb : BaseCurve.IsDivisor b) (one : Weil.deg b = 1) (hL : IsDivisor L)
    (hD : IsDivisor D) (adm : Admissible (d - d') (L + D)) (pos : 0 < ε) :
    ∀ᶠ m in X.diagonals d S d' S' t, relVal (t.left (S (base ((d' - deg m.1) • b) + L)) ⊓ t.right (S' D))
      (t.left (S (L + D)) ⊓ t.right (S' (base ((d' - deg m.1) • b))) ⊔ m.2) ≤ ε * (deg m.1 / d') := by
  have hH := hL.add hD
  obtain ⟨c, hc, le, lt⟩ := adm.exists_divisor hH.nonneg
  rw [lt_sub_iff_add_lt'] at lt
  obtain ⟨hc', lt'⟩ := room hb one hS'.pos hc lt
  have ha := isDivisor_smul (K := K) hb hS'.pos.le
  have η0 : 0 < ε / 5 := by positivity
  have η0' := mul_pos hS.pos η0
  filter_upwards [hS.diagonal_mul_le hS' X t hc' lt' hD η0, hS.diagonal_codim hS' X t hc' lt' η0',
    hS.diagonal_dist_cofactor hS' X t hb one hc lt η0, (Product.eventually_small (lt_min hS'.pos η0')).diagonals]
    with m mul codim near ⟨_, h0, small⟩
  rw [le_min_iff] at small
  have ha' := isDivisor_smul (K := K) hb (sub_nonneg.2 small.1)
  have le₁ := add_le_add (base_smul_le hb (sub_le_self d' h0.le)) (le_refl (L + D))
  have le₂ : base (d' • b) + (L + D) ≤ base (d' • b + c) := add_le_add (le_refl (base (d' • b))) le
  specialize mul _ (ha'.add hL)
  rw [add_assoc] at mul
  have h₁ := neg_le_of_abs_le (codim _ (ha'.add hH) (le₁.trans le₂))
  have h₂ := le_of_abs_le (codim _ (ha.add hH) le₂)
  simp only [ha.deg_add hH, ha'.deg_add hH, deg_base, Weil.deg_smul, one] at h₁ h₂
  have step : relVal (t.left (S (base ((d' - deg m.1) • b) + (L + D))) ⊔ m.2)
      (t.left (S (base (d' • b) + (L + D))) ⊔ m.2) ≤ 3 * (ε / 5) * (deg m.1 / d') := by
    rw [relVal_of_ge (sup_le_sup_right (t.left_mono (hS.anti (ha'.add hH) (ha.add hH) le₁)) _)]
    exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right small.2 (div_pos h0 hS'.pos).le]) hS.pos
  exact ((relVal_triangle _ _ _).trans (add_le_add (mul (le₁.trans le₂)) ((relVal_triangle _ _ _).trans
    (add_le_add step (relVal_le_of_dist (near _ hH le)).2)))).trans (by linarith)

end IsWeakCurve

end FontaineMazurTheory.Cover
