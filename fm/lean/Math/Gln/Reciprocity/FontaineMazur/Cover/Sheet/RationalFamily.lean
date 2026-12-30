import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Separation
import Gln.Reciprocity.FontaineMazur.Cover.Sections.Conditions

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {E W T : Bundle Λ}

variable {X : Scales ℕ} [X.IsFar] {d ε κ : ℝ} {S : (Pt OneSheet → ℝ) → E.Sub} {Q F : Pt OneSheet → ℝ}
  {Y : (X.farBundle W).Sub} {fibre : ℝ → W.Sub}

theorem val_le_one_of_isSpace [IsSpace W] (U : W.Sub) : val U ≤ 1 := (val_mono le_top).trans (IsSpace.dim_eq (W := W)).le

namespace NearlyRational

theorem eventually_lengthMod_le (h : NearlyRational X P ε Y fibre) : ∀ᶠ ψ in thin OneSheet, IsTestDivisor ψ → ∀ y,
    lengthMod (X.farDepth P.line (left y ψ)) (X.old (fibre y.u)) Y ≤ ε * deg ψ := by
  obtain ⟨θ, pos, le⟩ := h.lengthMod_le
  filter_upwards [thin_le pos, thin_livesNear pos] with ψ low near hψ y
  obtain ⟨c, e, test, c0⟩ := exists_eq_base_test (hψ.left y)
  have near := near.left y
  rw [e, add_zero] at near
  rw [← deg_left y, e, deg_base]
  exact le y.u c (.of_isTest test c0) (fun v => (congrFun e ⟨v, 1⟩).ge.trans (low _)) fun v => near ⟨v, 1⟩

theorem specialises (h : NearlyRational X P ε Y fibre) (y : Pt OneSheet) :
    X.Specialises P.line Y y (fibre y.u) (2 * ε) := fun θ pos => by
  obtain ⟨ψ, hψ, le, low, near, big⟩ := (frequently_thin_isTestDivisor.and_eventually
    (h.eventually_lengthMod_le.and ((thin_le pos).and ((thin_dist_lt pos).and thin_deg_pos)))).exists
  have div := (hψ.left y).isDivisor
  have nonneg := X.farDepth_nonneg P.line div
  have size_eq := (X.size_farDepth P.line div.integrable).trans (deg_left y ψ)
  refine ⟨_, Depth.pos_of_size_pos nonneg (size_eq ▸ big),
    X.farDepth_le_ballDepth _ div.integrable (fun _ => low _) fun x hx => by simpa using near _ hx, ?_⟩
  have := lengthMod_sub_lengthMod nonneg Y (X.old (fibre y.u))
  rw [size_eq] at this ⊢
  rw [Scales.BundleLimit.val_constLimit] at this
  nlinarith [le hψ y, (abs_le.1 (h.val_sub y.u)).1]

variable [IsSpace W]

theorem exists_conditions (h : NearlyRational X P ε Y fibre) (hS : IsWeakCurve P.line d S) (t : Tensor E W T)
    (hQ : IsTestDivisor Q) {a : ℝ} (ha : 0 ≤ a) (pos : 0 < κ) : ∃ b ∈ Icc a (a + κ), ∃ Γ ≤ t.left (S Q), ∃ D, IsBump D ∧
    deg D = deg Q + b ∧ IsTight P (fun D => t.left (S D)) Γ ∧ Sections.Vanishes P.line X d S t Y Γ D (ε * b) ∧
    d - deg Q - b * (1 - val Y + ε) ≤ d * val Γ := by
  obtain ⟨ψ, hψ, le, small, big⟩ := (frequently_thin_isTestDivisor.and_eventually
    (h.eventually_lengthMod_le.and ((thin_deg_lt pos).and thin_deg_pos))).exists
  refine ⟨⌈a / deg ψ⌉₊ * deg ψ, ⟨(div_le_iff₀ big).1 (Nat.le_ceil _), ?_⟩, ?_⟩
  · have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg ha big.le)).le big.le
    rw [add_mul, div_mul_cancel₀ _ big.ne'] at this
    linarith
  generalize ⌈a / deg ψ⌉₊ = n
  induction n with
  | zero =>
    refine ⟨_, le_rfl, Q, hQ.isBump, by simp, isTight_sections (hS.tensorLeft t) hQ, ?_, ?_⟩
    · simpa [lengthMod_of_le] using (Sections.vanishes_zero (t := t) (Y := Y) hS).add hS (Z := ⊥) .zero hQ.isDivisor
        (fun _ => .inl rfl) le_rfl le_sup_left
    · simpa [IsSpace.dim_eq] using hS.le_val hQ.isDivisor
  | succ n ih =>
    obtain ⟨Γ, sub, D, hD, degD, tight, van, dim⟩ := ih
    obtain ⟨u, disj⟩ := (eventually_disjoint_left hD hψ.isBump).exists
    have hu := hψ.left (.central u)
    refine ⟨Γ ⊓ (t.left (S (left (.central u) ψ)) ⊔ t.right (fibre u)), inf_le_left.trans sub, _, hD.add hu.isBump, ?_,
      tight.inf (hS.tensorLeft t) ((isTight_sections hS hu).condition hS t (h.finDeg u)),
      (van.add hS hD.isDivisor hu.isDivisor disj inf_le_left inf_le_right).mono ?_, ?_⟩ <;> push_cast
    · rw [hD.deg_add hu.isBump, deg_left]; linarith
    · have := le hψ (.central u)
      rw [Pt.central_u] at this
      linarith
    · have h₁ := t.dim_sub_val_sup (S (left (.central u) ψ)) (fibre u)
      have h₂ := hS.le_val hu.isDivisor
      rw [hS.dim_eq, IsSpace.dim_eq (W := W)] at h₁
      rw [deg_left] at h₂
      generalize t.left (S (left (.central u) ψ)) ⊔ t.right (fibre u) = C at h₁ ⊢
      have h₃ : val (Γ ⊔ C) ≤ T.dim := val_mono le_top
      linear_combination dim + d * h₁ - d * val_sup_add_val_inf Γ C + mul_le_mul_of_nonneg_left h₃ hS.pos.le +
        mul_le_mul_of_nonneg_right h₂ (sub_nonneg.2 (val_le_one_of_isSpace (fibre u))) +
        mul_le_mul_of_nonneg_left (abs_le.1 (h.val_sub u)).1 big.le

theorem exists_sections (h : NearlyRational X P (κ ^ 2) Y fibre) (hS : IsWeakCurve P.line d S) (t : Tensor E W T)
    (hQ : IsTestDivisor Q) {e : ℝ} (he : 0 < e) (eq : d - deg Q = e) (pos : 0 < κ) (le : κ ≤ 1)
    (hY : Y.DegGE (-(κ ^ 2 * e))) : ∃ Γ ≤ t.left (S Q), IsTight P (fun D => t.left (S D)) Γ ∧
    X.farRank d S t Γ Y ≤ 4 * κ ∧ e * (val Y - 5 * κ) ≤ d * val Γ := by
  have room := mul_pos pos he
  obtain ⟨b, ⟨lo, hi⟩, Γ, sub, D, hD, degD, tight, van, dim⟩ := h.exists_conditions hS t hQ (add_pos he room).le room
  have h₁ : κ ^ 2 * b ≤ κ ^ 2 * (3 * e) := by gcongr; nlinarith
  refine ⟨Γ, sub, tight, le_of_mul_le_mul_left ?_ room, ?_⟩
  · have h₂ := van.farRank_le hS hD.isDivisor hY (by linarith)
    have h₃ := mul_le_mul_of_nonneg_right (by linarith : κ * e ≤ deg D - d) (hS.farRank_nonneg t Γ Y)
    rw [dist_self] at h₂
    linarith
  · linarith [mul_le_mul_of_nonneg_right hi (sub_nonneg.2 (val_le_one_of_isSpace Y)),
      mul_nonneg room.le (CompleteMetricLattice.val_nonneg Y), mul_le_mul_of_nonneg_left le room.le]

end NearlyRational

theorem eventually_le_relVal_far (hS : IsWeakCurve P.line d S) (hQ : IsDivisor Q) (hF : IsBump F) (big : 0 < deg F)
    {U : E.Sub} {e r : ℝ} (sub : U ≤ S Q) (he : 0 < e) (eq : d - deg Q = e) (pos : 0 < κ) (small : deg F ≤ κ * e)
    (dim : e * r ≤ d * val U) : ∀ᶠ u in atTop, deg F * (r - 2 * κ) ≤ d * relVal U (S (left (.central u) F)) := by
  refine eventually_of_forall_far fun X _ => ((((X.farLimit E).subLim_constLimit U).tendsto_relVal
    (hS.subLim_farSections X hF.isDivisor)).const_mul d).eventually_const_le ?_
  have hd := hS.pos
  have div : ∀ m : ℕ, IsDivisor (Q + (m : ℝ) • F) := fun m => hQ.add (hF.isDivisor.smul m.cast_nonneg)
  have key : ∀ m : ℕ, val U ≤ val (U ⊓ S (Q + (m : ℝ) • F)) + m * relVal (X.old U) (X.farSections S F) := fun m => by
    induction m with
    | zero => simp [sub]
    | succ m ih =>
      have := hS.relVal_le_far X hF (div m) 1 U
      rw [left_one, relVal, inf_assoc, inf_eq_right.2 (hS.add_le_left (div m) hF.isDivisor)] at this
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc]
      linarith
  have lo := (div_le_iff₀ big).1 (Nat.le_ceil (e / deg F))
  have hi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos he big).le).le big.le
  generalize ⌈e / deg F⌉₊ = m at lo hi
  rw [add_mul, div_mul_cancel₀ _ big.ne'] at hi
  have zero := hS.val_eq (div m)
  rw [hQ.deg_add (hF.isDivisor.smul m.cast_nonneg), deg_smul, max_eq_right (by linarith)] at zero
  have h₁ := (key m).trans (add_le_add_left (val_mono inf_le_right) _)
  have h₂ := (le_div_iff₀' hd).1 (hS.relVal_farSections_le X hF.isDivisor (X.old U))
  have h₃ := mul_nonneg hd.le (relVal_nonneg (X.old U) (X.farSections S F))
  refine lt_of_mul_lt_mul_left ?_ he.le
  linear_combination deg F * (dim + d * h₁ + zero) + mul_le_mul_of_nonneg_left (hi.trans (by linarith : _ ≤ e + κ * e)) h₃ +
    (κ * e) * h₂ + mul_pos (mul_pos pos he) big

end FontaineMazurTheory.Cover.Sheet
