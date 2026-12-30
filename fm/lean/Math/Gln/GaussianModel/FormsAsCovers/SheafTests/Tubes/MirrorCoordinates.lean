import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.LineBeforeLattice
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.ChangeOfBasis

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
open NumberField
variable {n : ℕ} {c : Chain n} {g h : GL (Fin n) 𝔸}

theorem Stays.dualGL_inv_smul_mirror (s : Stays (g⁻¹ • c).mirror) : Stays ((dualGL g)⁻¹ • c.mirror) ∧
    absDet g * duration ((dualGL g)⁻¹ • c.mirror) = duration (g⁻¹ • c).mirror ∧ ∀ v, absDet g * age ((dualGL g)⁻¹ • c.mirror) v = age (g⁻¹ • c).mirror v := by
  have q := absDet_pos g
  have z : ((dualGL g)⁻¹ • c.mirror).z = 0 := by
    have := ((g⁻¹ • c).mirror.beginsSharp s.sharp).anomaly_nonneg two_ne_zero
    rw [mirror_anomaly _ (by simp), mul_nonneg_iff_of_pos_left q] at this
    rw [smul_z, z, max_eq_right (by simpa), zero_div]
  have stab (r) := mirror_stab (c := c) (g := g⁻¹) (r := r)
  have upto (a b φ) : (g⁻¹ • c).mirror.upto b φ - (g⁻¹ • c).mirror.upto a φ =
      absDet g * (((dualGL g)⁻¹ • c.mirror).upto b φ - ((dualGL g)⁻¹ • c.mirror).upto a φ) := by simp [mirror_upto, upto_smul]
  rw [map_inv] at stab
  generalize (g⁻¹ • c).mirror = X at *
  generalize (dualGL g)⁻¹ • c.mirror = Y at *
  have atomic {r} : X.Atomic r ↔ Y.Atomic r := by rw [Atomic, Atomic, stab]
  have pts {r} (R : Y.Atomic r) : points X (X.time 1 r) = points Y (Y.time 1 r) := by simp only [points, R.group_time 1, (atomic.2 R).group_time 1, stab]
  have sub {a b} (B : Y.Atomic b) (l : a ≤ b) : X.time 1 b - X.time 1 a = absDet g * (Y.time 1 b - Y.time 1 a) := by
    obtain ⟨φ, -, -, t⟩ := exists_narrow z B
    have A := B.mono l
    have i := points_mono Y (((Y.beginsSharp z).timed 1).mono.monotoneOn A B l)
    rw [← t z B le_rfl, ← t z A i, ← t s.sharp (atomic.2 B) (pts B).le, ← t s.sharp (atomic.2 A) ((pts A).trans_le i), upto]
  obtain ⟨a, A⟩ := Y.exists_atomic
  let f : ℝ ≃o ℝ := (OrderIso.mulLeft₀ _ q).trans (.addRight (X.time 1 a - absDet g * Y.time 1 a))
  have hf (t) : f t = absDet g * t + (X.time 1 a - absDet g * Y.time 1 a) := rfl
  have time {r} (R : Y.Atomic r) : X.time 1 r = f (Y.time 1 r) := by
    rw [hf]; obtain l | l := le_total a r
    exacts [by linarith [sub R l], by linarith [sub A l]]
  have e : stay X (grid n) = f '' stay Y (grid n) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨r, R, rfl⟩, p⟩
      replace R := atomic.1 R
      exact ⟨_, ⟨R.time_mem 1, pts R ▸ p⟩, (time R).symm⟩
    · rintro _ ⟨_, ⟨⟨r, R, rfl⟩, p⟩, rfl⟩
      exact time R ▸ ⟨(atomic.2 R).time_mem 1, (pts R).trans p⟩
  have s' : Stays Y := ⟨z, (e ▸ s.nonempty).of_image⟩
  rw [s.stay_eq, s'.stay_eq, f.image_Ico, Ico_eq_Ico_iff (.inl s.start_lt)] at e
  refine ⟨s', by simp only [duration, e, hf]; ring, fun v => ?_⟩
  obtain rfl | o := eq_or_ne v 0
  · simp
  obtain ⟨t, k⟩ := f.surjective (start X - age X v)
  have p {b} (l : b ≤ start Y) : t ≤ b ↔ start Y - age Y v ≤ b := by
    obtain ⟨r, R, rfl⟩ := Y.exists_time (s'.mem_times (l.trans_lt s'.start_lt))
    rw [← f.le_iff_le, k, ← s.mem_points o, ← s'.mem_points o, ← time R, pts R]
  rw [((p (sub_le_self _ (s'.age_nonneg v))).2 le_rfl).antisymm ((p (f.le_iff_le.1 (by linarith [e.1, s.age_nonneg v]))).1 le_rfl), e.1, hf, hf] at k
  linarith

theorem Stays.intChange (s : Stays c) (γ : GL (Fin n) ℤ) : let c' := (GeneralLinearGroup.map (Int.castRingHom 𝔸) γ)⁻¹ • c
    Stays c' ∧ duration c' = duration c ∧ ∀ v, age c' v = age c (γ.1 *ᵥ v) := by
  have k := s.change (g := .map (Int.castRingHom ℝ) γ) (γ := γ) rfl (.map (Int.castRingHom _) γ)
  rw [show Chain.join _ _ = GeneralLinearGroup.map (Int.castRingHom 𝔸) γ from Units.ext rfl] at k
  exact ⟨k.1, k.2.2.1, k.2.2.2.1⟩

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem exists_mirror_frame (m : h ∈ linearGL n) (s : Stays (view c h)) : ∃ h' ∈ linearGL n, absDet h' = (absDet h)⁻¹ ∧ Stays (view c.fieldMirror h') ∧
    absDet h * duration (view c.fieldMirror h') = duration (view c h) ∧
    ∀ i, absDet h * left (view c.fieldMirror h') i = right (view c h) i ∧ absDet h * right (view c.fieldMirror h') i = left (view c h) i := by
  obtain ⟨U, hU⟩ : ∃ U : GL (Fin n) ℤ, ∀ v, U.1 *ᵥ (coords n).vec v = (coords n).covec v :=
    let e := ((coords n).vec.symm.trans (coords n).covec).toIntLinearEquiv
    ⟨(mulVec_surjective_iff_isUnit (A := LinearMap.toMatrix' e.toLinearMap) |>.1 fun v => ⟨e.symm v, by simp⟩).unit, by simp [e]⟩
  have symm : U.1ᵀ = U.1 := mulVec_injective <| funext <| (coords n).vec.surjective.forall.2 fun w => dotProduct_eq _ _ <| (coords n).vec.surjective.forall.2 fun v => by
    rw [mulVec_transpose, ← dotProduct_mulVec, hU, hU, dotProduct_comm, Coords.pair, Coords.pair, dotProduct_comm]
  obtain ⟨s₁, d₁, a₁⟩ := s.mirror.dualGL_inv_smul_mirror
  obtain ⟨s₂, d₂, a₂⟩ := s₁.intChange U
  obtain ⟨-, -, a₃⟩ := s.intChange U⁻¹
  rw [map_inv, inv_inv] at a₃
  have i : IsInt (.map (Int.castRingHom 𝔸) U) U.1 := rfl
  generalize GeneralLinearGroup.map (Int.castRingHom 𝔸) U = u at *
  have du : (dualGL u)⁻¹ = u := Units.ext (by rw [← map_inv, i.transpose, symm, i])
  set γ := ratGL (coords n).mat with hγ
  have e : view c.fieldMirror (twist n * dualGL (h * γ) * u * γ⁻¹) = u⁻¹ • (dualGL (h * γ))⁻¹ • c.mirror := by
    rw [view, ← hγ, inv_mul_cancel_right, _root_.mul_inv_rev, _root_.mul_inv_rev, mul_smul, mul_smul, twist_inv, twist_fmirror]
  rw [← e] at s₂ d₂ a₂
  have det : absDet (h * γ) = absDet h := by simp [hγ]
  rw [det] at d₁ a₁
  refine ⟨_, ?_, by simp [hγ, i.absDet], s₂, by rw [d₂, d₁]; exact s.duration_mirror, fun j => ⟨by rw [left, a₂, hU, a₁]; rfl, ?_⟩⟩
  · rw [show twist n * dualGL (h * γ) * u * γ⁻¹ = inverseTransposeOverField h * reframe (γ⁻¹ * twist n * dualGL γ * u) by
      simp only [inverseTransposeOverField_eq, reframe, MulAut.conj_apply, ← hγ, map_mul dualGL]; nth_rw 4 [← twist_inv]; group]
    refine mul_mem (inverseTransposeOverField_mem m) (reframe_mem fun a => ?_)
    obtain rfl | z := eq_or_ne a 0
    · simp
    obtain ⟨b, o⟩ : IsUnit (a : Fld n) := by simpa
    have k := isInt_mult o
    have p : SemiconjBy u (reframe.symm (multGL n b)) (dualGL (reframe.symm (multGL n b))⁻¹) := Units.ext <| by
      rw [Units.val_mul, Units.val_mul, k.transpose, k, i]
      refine SemiconjBy.map (mulVec_injective <| funext <| (coords n).vec.surjective.forall.2 fun v => ?_) (Int.castRingHom 𝔸).mapMatrix
      simp only [← mulVec_mulVec, transpose_toInt, hU, toInt_mulVec, transpose_smul, transpose_one]
    rw [← k]
    refine Commute.units_val (SemiconjBy.mul_left ?_ p)
    have d : dualGL (multGL n b) = (twist n)⁻¹ * (multGL n b)⁻¹ * twist n := by
      rw [← inverseTransposeOverField_multGL, inverseTransposeOverField_eq]; nth_rw 4 [← twist_inv]; group
    simp only [SemiconjBy, reframe, MulAut.conj_symm_apply, ← hγ, map_inv dualGL, map_mul dualGL, d]; group
  have a₄ := s₂.mirror.dualGL_inv_smul_mirror.2.2 ((coords n).covec (Pi.single j 1))
  have f : (dualGL (twist n * dualGL (h * γ) * u))⁻¹ • c.fieldMirror.mirror = u • view c h := by simp [view, hγ, mul_smul, du]
  rw [← view, ← right, ← hγ, inv_mul_cancel_right, f, a₃, ← hU, mulVec_mulVec, U.inv_mul, one_mulVec] at a₄
  rw [← a₄]; simp [left, hγ, i.absDet, (absDet_pos h).ne']

end FormsAsCovers.Tube
