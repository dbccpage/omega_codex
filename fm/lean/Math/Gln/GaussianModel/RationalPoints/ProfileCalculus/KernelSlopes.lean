import Gln.GaussianModel.RationalPoints.ProfileCalculus.SymmetryLeadingTerms
import Gln.GaussianModel.RationalPoints.TestFunctions.Main

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Rules Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {B : L.Sub ι} {J : L.Sub Unit}
  {R φ ψ : Z → ℝ} {a a' d t w w' : ℝ}

theorem exists_mass_le {U : Set (Z → ℝ)} (inf : InfClosed U) (h : ∀ u ∈ U, Profile u ∧ Continuous u) (zero : ∀ z, ∃ u ∈ U, u z = 0)
    {ε : ℝ} (p : 0 < ε) : ∃ u ∈ U, mass u ≤ ε := by
  obtain ⟨v, m, -⟩ := zero 1
  have q := (h v m).1
  obtain ⟨n, tail⟩ := (q.tendsto_mass.eventually_const_le (sub_lt_self _ (half_pos p))).exists
  have k := Z.isCompact_setOf_pos_mem_Icc (-n) n
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt (half_pos p) (volume.real {z | -n ≤ Z.pos z ∧ Z.pos z ≤ n})
  have : Nonempty U := ⟨v, m⟩
  obtain ⟨u, l⟩ := k.elim_directed_cover (fun u : U => {z | u.1 z < η}) (fun u => isOpen_lt (h _ u.2).2 continuous_const)
    (fun z _ => (zero z).elim fun u e => Set.mem_iUnion.2 ⟨⟨u, e.1⟩, e.2.trans_lt pos⟩)
    fun u u' => ⟨⟨_, inf u.2 u'.2⟩, by simp +contextual, by simp +contextual⟩
  have r := (IsProfile.const k.measurableSet k.isBounded pos.le).profile
  have s := q.sub (q.cut n).profile (q.cut_le n)
  refine ⟨_, inf u.2 m, ((h _ (inf u.2 m)).1.mass_mono (r.add s) fun z => ?_).trans ?_⟩
  · by_cases i : |Z.pos z| < n
    · have j := abs_le.1 i.le
      simpa [cut, i, j] using .inl (le_of_lt (l j))
    · exact inf_le_right.trans (le_add_of_nonneg_of_le (r.1 z) (by simp [cut, i]))
  · rw [r.mass_add s, q.mass_sub (q.cut n).profile, mass, integral_indicator_const _ k.measurableSet, smul_eq_mul]; linarith

theorem Axis.h0_K_T (F : Axis c) (h : IsOpenProfile ψ) (l : w ≤ F.width) (t : ℝ) : F.width * h0 ⊥ (F.K ψ ⊓ F.T w) t = c.square.V ψ w t :=
  F.K_eq h.profile ▸ F.factor.h0_K_T h l t

theorem Axis.h0_Γ_K (F : Axis c) (h : c.square.Fin ψ) (o : F.Off B) (b : Bdl B) (l : w ≤ F.width) (w' : ℝ) :
    F.width * h0 ⊥ (F.Γ B ⊓ (F.K ψ ⊓ F.T w).pow ι) w' = ∫ x, c.square.V ψ (x + w) w' ∂slopes ⊥ B := by
  obtain ⟨S, n, s⟩ := exists_on B
  obtain ⟨G, l', d⟩ := Axis.exists_wide c (F.countable.union n) w'
  rw [Set.disjoint_union_left] at d
  have o' := On.compl s d.2.symm
  have e := Axis.h0_swap d.1 h.1.isOpen F.ideal_top o ⟨o.1, o'⟩ l l'
  have k : Bdl (G.K (Z.adj ψ) ⊓ G.T w') := G.K_eq h.adj.profile ▸ (G.factor.bundle_kernel_inf_truncation h.adj l').1
  have i : Indep B (G.K (Z.adj ψ) ⊓ G.T w') := (On.indep_compl (by in_class) o').symm
  have q := (adds_pow_sub (isSubbundlePair_bot b) k (.of_apart (Class.prod _ (Class.bot _) i.apart))).h0_eq w
  rw [top_inf_eq, sub_zero] at e; rw [bot_inf_eq] at q
  simp only [e, q, ← integral_const_mul, G.h0_K_T h.1.adj l', c.square.V_adj h.1]

variable [c.Spectral] [c.spectrum.Growth]

variable (c) in
theorem Smooth.square_fin (s : Smooth ψ) (k : HasCompactSupport ψ) : c.square.Fin ψ ∧ c.square.E ψ = c.spectrum.energy ψ :=
  c.solved.gives.of_smooth s k

namespace Axis
variable (F : Axis c)

private theorem tendsto_K_T {φ : ℕ → Z → ℝ} (h : ∀ n, Smooth (φ n)) (s : Smooth ψ) (t : Converges atTop φ ψ) (w : ℝ) :
    Tendsto (fun n => F.K (φ n) ⊓ F.T w) atTop (𝓝 (F.K ψ ⊓ F.T w)) :=
  (F.tendsto_K (fun n => (h n).profile) s.profile t.tendsto_dist₁).inf_nhds tendsto_const_nhds

theorem ht_K_le (s : Smooth ψ) (l : w ≤ F.width) :
    Bdl (F.K ψ ⊓ F.T w) ∧ F.width * ht (F.K ψ ⊓ F.T w) ≤ max (w - mass ψ) 0 * comass ψ + c.spectrum.energy ψ := by
  obtain ⟨φ, -, t, h⟩ := s.exists_cutoffs
  rw [← le_div_iff₀' F.width_pos]
  refine bdl_and_height_le_of_tendsto (F.tendsto_K_T (fun n => (h n).1) s t w) (((((t.tendsto_mass.const_sub w).max tendsto_const_nhds).mul t.tendsto_comass).add
    (c.spectrum.tendsto_energy t)).div_const _) (.of_forall fun n => ?_)
  obtain ⟨f, e⟩ := (h n).1.square_fin c (h n).2.1
  rw [le_div_iff₀' F.width_pos, ← e, F.K_eq f.profile]; exact F.factor.bundle_kernel_inf_truncation f l

omit [c.Spectral] [c.spectrum.Growth] in
theorem h0_K_le (o : OpenProfile ψ) (l : w ≤ F.width) (t : ℝ) : F.width * h0 ⊥ (F.K ψ ⊓ F.T w) t ≤ max (w - mass ψ) 0 * max (t - comass ψ) 0 := by
  have z : h0 ⊥ (F.K ψ ⊓ F.T w) (comass ψ) ≤ 0 := (h0_bot_mono (by simp) le_rfl).trans (F.h0_K_comass (ι := Unit) o).le
  have := F.width_pos
  grw [h0_bot_mono le_rfl (le_max_left t (comass ψ)), h0_le_add' _ (le_max_right ..), z, ← F.rk_K_T o.1 l, ← max_sub_sub_right, sub_self]; linarith

theorem h0_principal (s : Smooth R) (p : c.spectrum.Principal R) (l : w ≤ F.width) (t : ℝ) :
    F.width * h0 ⊥ (F.K R ⊓ F.T w) t = max (w - mass R) 0 * max (t - comass R) 0 := by
  refine (F.h0_K_le s.isOpen l t).antisymm ?_
  obtain ⟨b, e⟩ := F.ht_K_le s l
  have := F.width_pos
  obtain k | k := le_total (t - comass R) 0
  · simp [k, this]
  · rw [← F.rk_K_T s.profile l] at e ⊢
    grw [max_eq_left k, ← le_h0_bot b le_rfl]; linarith [p.energy]

theorem bundle_kernel_inf_truncation (s : Smooth ψ) (w : ℝ) : Bdl (F.K ψ ⊓ F.T w) := Bdl.inf (by simpa using (F.ht_K_le s le_rfl).1) (by in_class)
theorem bundle_kernel (s : Smooth ψ) : Bdl (F.K ψ) := by simpa using F.bundle_kernel_inf_truncation s F.width

theorem slopesGe_principal (s : Smooth R) (p : c.spectrum.Principal R) (l : w ≤ F.width) : SlopesGe 0 ⊥ (F.K R ⊓ F.T w) (-comass R) := by
  have e := (F.ht_K_le s l).2
  rw [p.energy, ← F.rk_K_T s.profile l, add_zero, mul_assoc, mul_le_mul_iff_right₀ F.width_pos] at e
  exact slopesGe_zero.2 fun X b _ k => by linarith [comass_mul_le (F := F) s.isOpen b (k.trans (by simp))]

theorem slopesGe_K (s : Smooth ψ) (m : c.spectrum.Margin ψ a a') (r : mass ψ + a ≤ w) (l : w ≤ F.width) :
    SlopesGe 0 ⊥ (F.K ψ ⊓ F.T w) (-(comass ψ + a')) := by
  obtain ⟨m, p, μ, ν, h⟩ := m
  have q := isSubbundlePair_bot (F.bundle_kernel_inf_truncation s w)
  have o := s.profile
  refine (step_eq_right q).1 (F.eq_of_le (step_le q _) (le_of_forall_pos_le_add fun ε pos => ?_))
  obtain ⟨u, ⟨⟨k, -⟩, -, le⟩, small⟩ := exists_mass_le
    (U := {u | (Profile u ∧ Continuous u) ∧ u ≤ m ∧ F.K (ψ + u) ⊓ F.T w ≤ step ⊥ (F.K ψ ⊓ F.T w) (-(comass ψ + a'))})
    (fun u ⟨⟨k, i⟩, j, le⟩ u' ⟨⟨k', i'⟩, j', le'⟩ => ⟨⟨k.inf k', i.inf i'⟩, inf_le_of_left_le j, by
      rw [add_inf, F.K_inf (o.add k) (o.add k') _ l]
      · exact sup_le le le'
      · grw [← add_sup, o.mass_add (k.sup k'), (k.sup k').mass_mono p (sup_le j j'), μ, r]⟩) (fun _ h => h.1)
    (fun z => (h z).imp fun u ⟨k, j, z, i⟩ => ⟨⟨⟨k.profile, k.continuous⟩, j,
      ((F.slopesGe_principal (s.add k) i l).mono (by grw [o.comass_add k.profile, k.profile.comass_mono p j, ν])).le_step q
        (isSubbundlePair_bot (F.bundle_kernel_inf_truncation (s.add k) w)) bot_le (inf_le_inf_right _ (F.K_anti o (o.add k.profile) (le_add_of_nonneg_right k.2)))⟩, z⟩) pos
  have := F.width_pos
  grw [← le, F.rk_K_T o l, F.rk_K_T (o.add k) l, o.mass_add k]
  exact max_le (by linarith [le_max_left (w - (mass ψ + mass u)) 0]) (by positivity)

private theorem h0_add_ht (s : Smooth ψ) (m : c.spectrum.Margin ψ a a') (r : mass ψ + a ≤ w) (r' : comass ψ + a' ≤ t) (l : w ≤ F.width) :
    F.width * h0 ⊥ (F.K ψ ⊓ F.T w) t + F.width * ht (F.K ψ ⊓ F.T w) = t * (w - mass ψ) := by
  rw [(F.slopesGe_K s m r l).h0_eq (isSubbundlePair_bot (F.bundle_kernel_inf_truncation s w)) (by linarith), ← max_eq_left (a := w - mass ψ) (b := 0) (by linarith [m.nonneg.1]),
    ← F.rk_K_T s.profile l, ht_bot, rk_bot]; ring

private theorem ht_K_of_compact (s : Smooth ψ) (k : HasCompactSupport ψ) (r : mass ψ < w) (l : w ≤ F.width) :
    F.width * ht (F.K ψ ⊓ F.T w) = (w - mass ψ) * comass ψ + c.spectrum.energy ψ := by
  obtain ⟨a, p, rfl⟩ := exists_pos_add_of_lt' r
  obtain ⟨f, e⟩ := s.square_fin c k
  rw [← e, ← tendsto_nhds_unique (F.factor.tendsto_defect f.1 p.le l (F.factor.bundle_kernel_inf_truncation f l).1) (Square.Flat.out f p), F.K_eq f.profile]; simp

theorem ht_K (s : Smooth ψ) (r : mass ψ < w) (l : w ≤ F.width) :
    F.width * ht (F.K ψ ⊓ F.T w) = (w - mass ψ) * comass ψ + c.spectrum.energy ψ := by
  refine le_antisymm (by simpa [r.le] using (F.ht_K_le s l).2) ?_
  obtain ⟨a, p, room⟩ := exists_pos_mul_lt (sub_pos.2 r) 2
  obtain ⟨a', m⟩ := c.spectrum.exists_margin s.test p
  obtain ⟨t, large⟩ := exists_gt (comass ψ + (a' + a))
  obtain ⟨φ, -, k, h⟩ := s.exists_cutoffs
  suffices e : F.width * h0 ⊥ (F.K ψ ⊓ F.T w) t ≤ (w - mass ψ) * (t - comass ψ) - c.spectrum.energy ψ by
    linarith [F.h0_add_ht (t := t) s m (by linarith) (by linarith) l]
  refine ge_of_tendsto (((k.tendsto_mass.const_sub w).mul (k.tendsto_comass.const_sub t)).sub (c.spectrum.tendsto_energy k)) ?_
  filter_upwards [m.eventually k p, (k.tendsto_mass.add_const (a + a)).eventually_le_const (u := w) (by linarith),
    (k.tendsto_comass.add_const _).eventually_le_const large] with n m r r'
  have := F.width_pos
  grw [F.K_anti (h n).1.profile s.profile (h n).2.2.1]; linarith [F.h0_add_ht (h n).1 m r r' l, F.ht_K_of_compact (h n).1 (h n).2.1 (by linarith) l]

theorem h0_K (s : Smooth ψ) (m : c.spectrum.Margin ψ a a') (r : mass ψ + a < w) (r' : comass ψ + a' ≤ t) (l : w ≤ F.width) :
    F.width * h0 ⊥ (F.K ψ ⊓ F.T w) t = (w - mass ψ) * (t - comass ψ) - c.spectrum.energy ψ := by
  linarith [F.h0_add_ht s m r.le r' l, F.ht_K s (by linarith [m.nonneg.1]) l]

end Axis

theorem Smooth.square_V (s : Smooth ψ) (k : HasCompactSupport ψ) (m : c.spectrum.Margin ψ a a') (r : mass ψ + a < w) (r' : comass ψ + a' ≤ t) :
    c.square.V ψ w t = (w - mass ψ) * (t - comass ψ) - c.spectrum.energy ψ := by
  obtain ⟨F, l, -⟩ := Axis.exists_wide c Set.countable_empty w
  rw [← F.h0_K_T (s.square_fin c k).1.1 l, F.h0_K s m r r' l]

end GaussianFoundations.Points
