import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Rank
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.ThinBumps
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Product.LatticesInProducts

noncomputable section

open Filter MetricLattice CompleteMetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ} {X : Scales ℕ} [X.IsFar] [law.Along X] {d : ℝ} {S : (Pt K → ℝ) → E.Sub}
  {t : Tensor E W T} {Γ Γ' : T.Sub} {Y Y' : (X.farBundle W).Sub} {D D' : Pt K → ℝ} {e e' h ε : ℝ}

namespace Sections

variable (X S t Y) in
def kernel (ψ : Pt K → ℝ) : (X.farBundle T).Sub :=
  (X.farTensor t).left (X.farSections S ψ) ⊔ (X.farTensor t).right Y

variable (X V d S t Y) in
def Vanishes (Γ : T.Sub) (D : Pt K → ℝ) (e : ℝ) : Prop := ∀ e' > e,
  ∀ᶠ ψ in thin K, lengthMod (X.farDepth V D) (X.old Γ) (kernel X S t Y ψ) ≤ e' * (deg ψ / d)

omit [law.Along X] in
theorem Vanishes.mono (v : Vanishes V X d S t Y Γ D e) (le : e ≤ e') : Vanishes V X d S t Y Γ D e' :=
  fun a lt => v a (le.trans_lt lt)

omit [X.IsFar] in
variable (X V) in
theorem exists_chart : ∃ C : Chart (X.farDepths Λ) (MeasureTheory.volume : MeasureTheory.Measure (Pt K)),
    X.farDepth V = C := ⟨X.farChart V, rfl⟩

variable (hS : IsWeakCurve V d S)
include hS

omit [law.Along X] in
variable (X) in
theorem thin_val : ∀ᶠ ψ in thin K, IsBump ψ ∧ 0 < deg ψ / d ∧ 1 - val (X.farSections S ψ) = deg ψ / d ∧
    ∀ y, 1 - val (S (left y ψ)) = deg ψ / d := by
  filter_upwards [thin_isBump, thin_deg_pos, hS.eventually_val_farSections X, thin_admissible hS.pos] with ψ hψ pos eq adm
  refine ⟨hψ, div_pos pos hS.pos, by linarith, fun y => (eq_div_iff hS.pos.ne').2 ?_⟩
  linarith [hS.val_of_admissible (hψ.left y).isDivisor (adm.left y), deg_left y ψ]

theorem vanishes_zero : Vanishes V X d S t Y Γ 0 0 := fun e pos => by
  obtain ⟨C, hC⟩ := exists_chart V X
  filter_upwards [thin_val X hS] with ψ h
  simpa [hC] using (mul_pos pos h.2.1).le

omit hS in
theorem Vanishes.le_deg (v : Vanishes V X d S t Y Γ D e) (hD : IsDivisor D) (lt : e < e') :
    ∀ᶠ ψ in thin K, ∀ N : (X.farBundle T).Sub, N.FinDeg → deg D * relVal (X.old Γ) N ≤
      (X.old Γ ⊔ N).deg - N.deg + e' * (deg ψ / d) + deg D * relVal (kernel X S t Y ψ) N := by
  obtain ⟨C, hC⟩ := exists_chart V X
  have nonneg := C.nonneg hD.integrable hD.nonneg
  have sz : size (C D) = deg D := C.size_eq hD.integrable
  filter_upwards [v e' lt] with ψ h N fin
  have old := (X.farLimit T).finDeg_constLimit Γ
  have l := liouville old fin nonneg
  have tri := lengthMod_triangle (C D) (X.old Γ) (kernel X S t Y ψ) N
  have le := lengthMod_le nonneg (kernel X S t Y ψ) N
  simp only [contact, sz, hC, Scales.BundleLimit.deg_constLimit] at l le h
  linarith [Bundle.IsNeutral.deg_nonpos (old.inf fin)]

variable [IsSpace W]

theorem Vanishes.add (v : Vanishes V X d S t Y Γ D e) (hD : IsDivisor D) (hD' : IsDivisor D')
    (disjoint : ∀ x, D x = 0 ∨ D' x = 0) {Z : W.Sub} (le : Γ' ≤ Γ) (le' : Γ' ≤ t.left (S D') ⊔ t.right Z) :
    Vanishes V X d S t Y Γ' (D + D') (e + lengthMod (X.farDepth V D') (X.old Z) Y) := fun a lt => by
  obtain ⟨C, hC⟩ := exists_chart V X
  obtain ⟨ε, pos, rfl⟩ := exists_pos_add_of_lt' lt
  filter_upwards [v (e + ε / 2) (by linarith), thin_val X hS, hS.eventually_lengthMod_le X hD' (half_pos pos)]
    with ψ h₁ ⟨_, _, z, _⟩ h₂
  rw [hC] at h₁ h₂ ⊢
  have apart := C.inf_eq_zero hD.integrable hD'.integrable (funext fun x => by
    rcases disjoint x with h | h <;> simp [h, hD.apply_nonneg, hD'.apply_nonneg])
  rw [C.map_add hD.integrable hD'.integrable, lengthMod_add apart]
  have a := lengthMod_mono (le_refl (C D)) (OrderHomClass.mono X.old le) (le_refl (kernel X S t Y ψ))
  have b := lengthMod_mono (le_refl (C D')) (OrderHomClass.mono X.old le') (le_refl (kernel X S t Y ψ))
  rw [SupHomClass.map_sup, X.farSubspace_left, X.farSubspace_right] at b
  replace b := b.trans ((X.farTensor t).lengthMod_sup_sup_le (Depth.nonneg_right apart) ..)
  rw [X.dim_farBundle, X.dim_farBundle, hS.dim_eq, IsSpace.dim_eq, z] at b
  linarith [mul_nonneg (val_nonneg Y) (lengthMod_nonneg (C D') (X.old (S D')) (X.farSections S ψ))]

variable (t Y) in
theorem eventually_val_kernel : ∀ᶠ ψ in thin K, 1 - val (kernel X S t Y ψ) = deg ψ / d * (1 - val Y) := by
  filter_upwards [thin_val X hS] with ψ ⟨_, _, z, _⟩
  rw [kernel, Tensor.val_sup, X.dim_farBundle, X.dim_farBundle, hS.dim_eq, IsSpace.dim_eq, ← z]; ring

variable (t Y) in
theorem eventually_exists_kernel (hY : Y'.DegGE (-h)) (pos : 0 < ε) : ∀ᶠ ψ in thin K,
    ∃ N : (X.farBundle T).Sub, N.FinDeg ∧ dist N (kernel X S t Y ψ) ≤ (dist Y' Y + ε) * (deg ψ / d) ∧
      ∀ U ≥ N, U.FinDeg → U.deg - N.deg ≤ d * (val U - val N) + (h + ε) * (deg ψ / d) := by
  have := hS.isSpace
  have h0 : 0 ≤ h := by linarith [hY.nonpos]
  obtain ⟨η, hη, one, small⟩ : ∃ η > 0, η ≤ 1 ∧ η * (h + 2) ≤ ε :=
    ⟨min 1 (ε / (h + 2)), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  filter_upwards [thin_val X hS, hS.eventually_exists_isFibre X hη] with ψ ⟨_, hz, eq, _⟩ ⟨Φ, fibre⟩
  have near := fibre.dist_le
  have slopes := fibre.slopesLE
  generalize deg ψ / d = z at *
  have small := mul_le_mul_of_nonneg_right small hz.le
  have hΦ : 1 - val Φ ≤ z + η * z := by linarith [(abs_le.1 (abs_val_sub_val_le Φ (X.farSections S ψ))).1]
  refine ⟨(X.farTensor t).left Φ ⊔ (X.farTensor t).right Y', by fin_deg, ?_, fun U le fin => ?_⟩
  · refine (Tensor.dist_sup_sup_le ..).trans ?_
    simp only [IsSpace.dim_eq, eq]
    linarith [mul_nonneg (val_nonneg Y') (dist_nonneg (x := Φ) (y := X.farSections S ψ)),
      mul_pos hη hz, mul_nonneg (mul_pos hη hz).le h0]
  have a := (le_slopeExcess Bundle.Sub.deg (d + η + 0) fin le le_top).trans
    ((X.farTensor t).slopeExcess_top_le Bundle.Sub.deg Bundle.Sub.deg slopes.finDeg_left hY.1 _ _)
  have b : slopeExcess Bundle.Sub.deg Y' ⊤ 0 ≤ h := slopeExcess_le (.top hY.1) fun U fin _ _ => by
    linarith [Bundle.IsNeutral.deg_nonpos fin, hY.2]
  have c : val U - val ((X.farTensor t).left Φ ⊔ (X.farTensor t).right Y') ≤ 2 * z := by
    have top := val_mono (le_top (a := U))
    have := val_mono (le_sup_left (a := (X.farTensor t).left Φ) (b := (X.farTensor t).right Y'))
    simp only [Bundle.val_top, (X.farTensor t).dim_eq, Tensor.val_left, IsSpace.dim_eq] at top this
    nlinarith
  simp only [slopes.slopeExcess_eq, IsSpace.dim_eq] at a
  linarith [mul_le_mul hΦ b slopeExcess_nonneg (by positivity), mul_le_mul_of_nonneg_left c hη.le]

theorem Vanishes.farRank_le (v : Vanishes V X d S t Y Γ D e) (hD : IsDivisor D) (hY : Y'.DegGE (-h))
    (lt : d < deg D) : (deg D - d) * X.farRank d S t Γ Y ≤ h + e + deg D * dist Y' Y := by
  have pos := sub_pos.2 lt
  have b := hD.deg_nonneg
  refine (le_div_iff₀' pos).1 ((hS.farRank_le_iff t).2 fun ε' hε' => ?_)
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, ε * (deg D + 2) / (deg D - d) = ε' :=
    ⟨ε' * (deg D - d) / (deg D + 2), by positivity, by field_simp⟩
  filter_upwards [eventually_exists_kernel t Y hS hY hε, v.le_deg hD (lt_add_of_pos_right e hε)]
    with ψ ⟨N, fin, near, upper⟩ lower
  specialize lower N fin
  specialize upper (X.old Γ ⊔ N) le_sup_right (.sup (by simp) fin)
  rw [← relVal_eq_val_sup_sub] at upper
  rw [dist_eq_relVal_add_relVal] at near
  rw [← kernel, ← add_div, div_mul_eq_mul_div, le_div_iff₀' pos]
  linarith [mul_le_mul_of_nonneg_left (relVal_triangle (X.old Γ) N (kernel X S t Y ψ)) pos.le,
    mul_le_mul_of_nonneg_left near b, mul_nonneg hS.pos.le (relVal_nonneg N (kernel X S t Y ψ))]

theorem vanishes_of_conditions {ι : Type*} {s : Finset ι} {D : ι → Pt K → ℝ} {Z : ι → W.Sub}
    (hD : ∀ i ∈ s, IsDivisor (D i)) (disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, D i x = 0 ∨ D j x = 0)
    (le : ∀ i ∈ s, Γ ≤ t.left (S (D i)) ⊔ t.right (Z i)) :
    Vanishes V X d S t Y Γ (∑ i ∈ s, D i) (∑ i ∈ s, lengthMod (X.farDepth V (D i)) (X.old (Z i)) Y) := by
  classical
  induction s using Finset.induction with
  | empty => exact vanishes_zero hS
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at hD disjoint le
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_comm (D i), add_comm (lengthMod ..)]
    refine (ih hD.2 (fun j hj => (disjoint.2 j hj).2) le.2).add hS (.sum hD.2) hD.1
      (fun x => or_iff_not_imp_right.2 fun ne => ?_) le_rfl le.1
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => (disjoint.1.2 j hj (fun e => hi (e ▸ hj)) x).resolve_left ne

end Sections

theorem IsWeakCurve.farRank_le_of_conditions (hS : IsWeakCurve V d S) [IsSpace W] (t : Tensor E W T) {ι : Type*}
    {s : Finset ι} {D : ι → Pt K → ℝ} {Z : ι → W.Sub} {Γ : T.Sub} {Y : (X.farBundle W).Sub} {h : ℝ}
    (hD : ∀ i ∈ s, IsDivisor (D i)) (disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, D i x = 0 ∨ D j x = 0)
    (le : ∀ i ∈ s, Γ ≤ t.left (S (D i)) ⊔ t.right (Z i)) (hY : Y.DegGE (-h)) :
    (∑ i ∈ s, deg (D i) - d) * X.farRank d S t Γ Y ≤ h + ∑ i ∈ s, lengthMod (X.farDepth V (D i)) (X.old (Z i)) Y := by
  rw [← deg_sum fun i hi => (hD i hi).integrable]
  rcases lt_or_ge d (deg (∑ i ∈ s, D i)) with lt | ge
  · simpa using (Sections.vanishes_of_conditions (Y := Y) hS hD disjoint le).farRank_le hS (.sum hD) hY lt
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ge) (hS.farRank_nonneg t Γ Y)).trans
      (add_nonneg (by linarith [hY.nonpos]) (Finset.sum_nonneg fun _ _ => lengthMod_nonneg ..))

end FontaineMazurTheory.Cover
