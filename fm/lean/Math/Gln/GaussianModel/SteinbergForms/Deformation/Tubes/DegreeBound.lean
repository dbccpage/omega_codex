import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Geometry
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Approximations

noncomputable section

namespace SteinbergForms.Deform.Tube

open SteinbergRankThree.Half SteinbergRankThree.Half.Coef Filter Topology Abelian Pair Matrix
open Fintype (card)
open scoped NNReal

variable [Datum] {ι α : Type} [Fintype ι] [DecidableEq ι] {k j R : ℕ} {g h a : LocalGL₂} {z : Hs₂} {𝕜 𝕜₀ : Coef} {w : ι → ℝ} {κ ε : ℝ} {x x' : Series ι α}

theorem smul_mem_of_near {a : GL (Fin n) ℚ_[ℓ]} {z : Hs m} (r : z ∈ region _ R) (h : ∀ j k, ‖(a.1 - 1) j k‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (R + (R + 1))) : a • z ∈ region _ R := by
  have (b : Fin n → ℚ_[ℓ]) : ‖z.form (b ᵥ* a.1)‖₊ = ‖z.form b‖₊ := nnnorm_form_eq r <| by
    have : ‖b ᵥ* (a.1 - 1)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (R + (R + 1)) * ‖b‖₊ := pi_nnnorm_le_iff.2 fun k => by
      rw [vecMul, dotProduct]; refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => ?_
      rw [nnnorm_mul, mul_comm]; exact mul_le_mul' (h j k) (nnnorm_le_pi_nnnorm b j)
    rw [vecMul_sub, vecMul_one] at this
    grw [← map_sub, z.form_le_height, this, mem_region_iff_height.1 r, pow_add, ← mul_assoc, inv_pow, mul_inv_cancel_left₀ (pow_pos ell_pos _).ne']
  exact (Lam.mem_region_congr (Lam.spread_eq_one.2 fun b => by
    rw [Hs.nnnorm_form_smul, this, show ‖z.factor a‖₊ = 1 by simpa [Hs.form_single] using! this (Pi.single (.last m) 1), div_one])).2 r

theorem exists_compact_frames {V : Set G} (v : V ∈ 𝓝 1) (R) : ∃ C : Set (Fin 2 → Mat ℚ_[ℓ]), IsCompact C ∧ (∀ M ∈ C, ∃ h, IsFrame R h ∧ (fun i => (h i).1) = M) ∧
    ∀ h, IsFrame R h → ∃ γ, Γ.toG γ ∈ V ∧ (fun i => ((unitMat γ.1 * h) i).1) ∈ C := by
  obtain ⟨C, c, H⟩ := Γ.exists_compact_SL v
  let d (c : ℚ_[ℓ]) : Mat ℚ_[ℓ] := diagonal (Pi.mulSingle 0 c)
  have det (c) : (d c).det = c := by simp [d]
  have : Continuous d := (continuous_mulSingle (A := fun _ => ℚ_[ℓ]) 0).matrix_diagonal
  have pos := pow_pos ell_pos R
  have k : IsCompact {c : ℚ_[ℓ] | ‖c‖₊ ≤ ℓ ^ R ∧ ((ℓ : ℝ≥0) ^ R)⁻¹ ≤ ‖c‖₊} := (isCompact_closedBall 0 (ℓ ^ R)).of_isClosed_subset
    ((isClosed_le continuous_nnnorm continuous_const).and (isClosed_le continuous_const continuous_nnnorm)) fun _ m => mem_closedBall_zero_iff.2 m.1
  refine ⟨(fun p i => (p.1 i).1 * d (p.2 i)) '' _, (c.prod (isCompact_univ_pi fun _ : Fin 2 => k)).image
    (continuous_pi fun i => (continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)).mul (this.comp (by fun_prop))), ?_, fun h f => ?_⟩
  · rintro _ ⟨⟨s, c⟩, ⟨-, m⟩, rfl⟩
    have p (i) := (inv_pos.2 pos).trans_le (m i trivial).2
    exact ⟨fun i => .mkOfDetNeZero ((s i).1 * d (c i)) (by simpa [det] using p i), fun i => by simpa [det, inv_le_comm₀ pos (p i)] using m i trivial, rfl⟩
  have z (i) := (h i).det_ne_zero
  obtain ⟨γ, a, b⟩ := H 1 fun i => ⟨h i * d (h i).1.det⁻¹, by simp [det, z]⟩
  refine ⟨γ, by simpa using a, (_, fun i => (h i).1.det), ⟨b, fun i _ => ⟨(f i).1, inv_le_of_inv_le₀ (nnnorm_pos.2 (z i)) (f i).2⟩⟩, funext fun i => ?_⟩
  rw [Pi.mul_apply, ← Γ.toGL_toSL]
  change (Γ.toSL γ i).1 * ((h i).1 * d (h i).1.det⁻¹) * d (h i).1.det = (Γ.toSL γ i).1 * (h i).1
  simp [mul_assoc, d, ← Pi.mul_def, ← Pi.mulSingle_mul, z]

namespace Setting

variable (S : Setting ι)

abbrev Moves (x x' : Series ι α) := x.Moves S.q S.Lifts x'

structure Above (x : Series ι α) (𝕜₀ : Coef) : Prop where
  q_pos : 0 < S.q
  field : x.field ≤ 𝕜₀
  level : ∀ 𝕜 ≥ 𝕜₀, ∀ (k j : ℕ) (c : ℝ), ∀ ε > 0, ∀ᶠ t : ℝ in atTop,
    Copies 𝕜 (fun _ => S.φ.iterate j) ((S.q ^ j) ^ card ι) ⌊c * t⌋₊ (ε * (S.q ^ (k + j) * t) ^ card ι) (x.set k t) (x.set (k + j) t)
  small : ∀ ε > 0, ∃ V ∈ 𝓝 (1 : G), ∀ γ, Γ.toG γ ∈ V → ∀ 𝕜 ≥ 𝕜₀, S.Moves x x 𝕜 γ ε

theorem exists_above (r : x.Rules S.q S.φ S.Lifts) : ∃ 𝕜₀, S.Above x 𝕜₀ := by
  obtain ⟨N, n, C, c, s⟩ := r.small
  obtain ⟨𝕜₀, H⟩ := eventually_atTop.1 ((eventually_ge_atTop x.field).and (r.level.and s))
  have := r.q_pos
  refine ⟨𝕜₀, this, (H _ le_rfl).1, fun 𝕜 l k j c ε p => ?_, fun ε p => ?_⟩
  · simp only [mul_pow, ← mul_assoc]; exact (H 𝕜 l).2.1 k j c _ (by positivity)
  have q : 0 < min ε 1 / C := by positivity
  refine ⟨_, ((Units.continuous_val.comp continuous_subtype_val).sub (continuous_const (y := 1))).tendsto' (1 : G) 0 (by simp) (Addr.small_mem_nhds n.ne' q), fun γ m 𝕜 l => ?_⟩
  refine ((H 𝕜 l).2.2 _ ⟨q, by grw [min_le_right, one_div]⟩ γ m).imp fun j h c => (h c).mono fun k ⟨ψ, a, b⟩ => ⟨ψ, a, ?_⟩
  filter_upwards [b, eventually_ge_atTop 0] with t ⟨e, s, a, b, l, d⟩ p
  exact ⟨e, s, a, b, by grw [l, mul_div_cancel₀ _ (by positivity), min_le_left], d⟩

def limDeg (h : LocalGL₂) (z : Hs₂) : ℝ := limUnder atTop (S.deg · h z)

variable {S}

theorem Carried.deg {ψ} {e : Fin ((S.q ^ j) ^ card ι) → _} (c : S.Carried w κ ψ g h j k) (hw : ∀ i, 0 < w i) (p : 0 < S.q) (m : z ∈ region Hs₂ S.R) (l : S.base z ≤ 𝕜)
    (b : IsBasis 𝕜 ψ e) : S.deg (k + j) g z = S.deg k h z := by
  rw [Setting.deg, Setting.deg, ← c.1.degree m l, ← c.2.1.degree m l, ← (c.2.2 z m 𝕜 l b).degree hw, b.splits.degree (c.1.describes m l).tube,
    Real.logb_self_eq_one 𝕜.one_lt_residues, pow_add, mul_pow]
  simp; field_simp

namespace Above

variable [Nonempty α] (A : S.Above x 𝕜₀) (f : IsFrame S.R h)

include A f

theorem eventually_deg : ∀ᶠ k in atTop, ∀ z ∈ region Hs₂ S.R, S.deg k h z = S.limDeg h z := by
  filter_upwards [S.eventually_iterate 1 f one_pos] with k c z m
  refine (tendsto_atTop_of_eventually_const (i₀ := k) fun _ l => ?_).limUnder_eq.symm
  obtain ⟨j, rfl⟩ := exists_add_of_le l
  obtain ⟨t, e, -, b, -⟩ := (A.level (S.base z ⊔ _) le_sup_right k j 0 1 one_pos).exists
  exact (c j).deg (fun _ => one_pos) A.q_pos m le_sup_left (b (Classical.arbitrary α))

theorem limDeg_move {γ} (M : S.Moves x x' 𝕜 γ ε) (m : z ∈ region Hs₂ S.R) (l : S.base z ≤ 𝕜) : S.limDeg (unitMat γ.1 * h) z = S.limDeg h z := by
  obtain ⟨j, M⟩ := M
  obtain ⟨k, ⟨ψ, L, M⟩, c, a, b⟩ := ((M 0).and ((S.eventually_lifts (w := 1) (fun _ _ _ => rfl) f one_pos γ j).and
    ((A.eventually_deg f).and ((tendsto_add_atTop_nat j).eventually (A.eventually_deg (f.move γ)))))).exists
  obtain ⟨t, e, -, B, -⟩ := M.exists
  rw [← a z m, ← b z m, (c _ (L (Classical.arbitrary α))).deg (fun _ => one_pos) A.q_pos m l (B _)]

theorem limDeg_frame (f' : IsFrame S.R (h * a)) (m : z ∈ region Hs₂ S.R) (m' : a • z ∈ region Hs₂ S.R) : S.limDeg (h * a) z = S.limDeg h (a • z) := by
  have (i : Fin 2) : ∃ C, Mild C (a i) (z i) := by
    obtain ⟨K, b⟩ := Finite.exists_le fun p : Fin n × Fin n => max ‖(a i).1 p.1 p.2‖₊ ‖(a i)⁻¹.1 p.1 p.2‖₊
    exact (pow_unbounded_of_one_lt (max _ _) one_lt_ell).imp fun C l => .inr ⟨K, fun j k => max_le_iff.1 (b (j, k)), max_le_iff.1 l.le⟩
  choose C c using this
  obtain ⟨k, H, r, r', d, d'⟩ := ((S.eventually_frame (w := 1) (fun _ _ _ => rfl) f f' m m' c one_pos).and ((S.eventually_ready f).and ((S.eventually_ready f').and
    ((A.eventually_deg f).and (A.eventually_deg f'))))).exists
  obtain ⟨𝕜, l, l'⟩ := exists_ge_ge (S.base z) (S.base (a • z))
  obtain ⟨T, T', s, s', e⟩ := H 𝕜 l l'
  rw [← d _ m', ← d' _ m, deg, deg, ← r.degree m' l', ← r'.degree m l, ← ((r.describes m' l').tube.join s fun _ => one_pos).2,
    ← ((r'.describes m l).tube.join s' fun _ => one_pos).2, e.degree fun _ => one_pos]

omit f in
theorem exists_limDeg_le : ∃ B, ∀ h, IsFrame S.R h → ∀ z ∈ region Hs₂ S.R, S.limDeg h z ≤ B := by
  obtain ⟨V, v, M⟩ := A.small 1 one_pos
  obtain ⟨C, c, F, H⟩ := exists_compact_frames v S.R
  obtain ⟨B, b⟩ : ∃ B, ∀ h, IsFrame S.R h → (fun i => (h i).1) ∈ C → ∀ z ∈ region Hs₂ S.R, S.limDeg h z ≤ B := by
    refine c.induction_on (by simp) (fun _ _ l ⟨B, b⟩ => ⟨B, fun h f m => b h f (l m)⟩) (fun _ _ ⟨B, b⟩ ⟨B', b'⟩ =>
      ⟨max B B', fun h f k z m => le_max_iff.2 (k.imp (b h f · z m) (b' h f · z m))⟩) fun _ m => ?_
    obtain ⟨h, f, rfl⟩ := F _ m
    obtain ⟨k, ⟨B, b⟩, e⟩ := ((S.eventually_deg_le f).and (A.eventually_deg f)).exists
    have (i : Fin 2) (j k : Fin n) := (Continuous.tendsto' (f := fun M : Fin 2 → Mat ℚ_[ℓ] => ‖((h i)⁻¹.1 * M i - 1) j k‖₊) (Continuous.matrix_elem (by fun_prop) j k).nnnorm
      (fun i => (h i).1) 0 (by simp)).eventually_le_const (pow_pos (inv_pos.2 ell_pos) (S.R + (S.R + 1)))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 (this i j)), B, fun g f' n z m => ?_⟩
    have m' : (h⁻¹ * g) • z ∈ region Hs₂ S.R := mem_region_pi.2 fun i => smul_mem_of_near (mem_region_pi.1 m i) (n i)
    rw [← mul_inv_cancel_left h g] at f' ⊢
    rw [A.limDeg_frame f f' m m', ← e _ m']; exact b _ m'
  refine ⟨B, fun h f z m => ?_⟩
  obtain ⟨γ, v, c⟩ := H h f
  rw [← A.limDeg_move f (M γ v (S.base z ⊔ _) le_sup_right) m le_sup_left]; exact b _ (f.move γ) c z m

end Above

end Setting

end SteinbergForms.Deform.Tube
