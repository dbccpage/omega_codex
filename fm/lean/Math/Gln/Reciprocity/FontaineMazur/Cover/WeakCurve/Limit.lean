import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Operations
import Gln.Reciprocity.FontaineMazur.Ground.Limit.CopiesInLimit
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.PartitionOfUnity

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub} {ι : Type} {c : Scales ι} {Λ' : DepthSpace}
  {E' : Bundle Λ'} {D : Pt K → ℝ}

section

variable {Λs : ι → DepthSpace} {Δ : c.DepthLimit Λs Λ'} {Es : ∀ i, Bundle (Λs i)} (A : c.BundleLimit Δ Es E')
  {φ : ∀ i, DepthHom Λ (Λs i)} {ψ : DepthHom Λ Λ'} {Ss : ∀ i, (Pt K → ℝ) → (Es i).Sub}

def limitSections (Ss : ∀ i, (Pt K → ℝ) → (Es i).Sub) (D : Pt K → ℝ) : E'.Sub :=
  A.limSub fun i => Ss i (left (.central (log (c.factor i))) D)

variable (h : ∀ i, IsPrecurve (V.map (φ i)) d (Ss i))
  (lim : ∀ D, IsTestDivisor D → Admissible d D → A.HasLim fun i => Ss i (left (.central (log (c.factor i))) D))
include h lim

theorem subLim_limitSections (hD : IsDivisor D) :
    A.SubLim (fun i => Ss i (left (.central (log (c.factor i))) D)) (limitSections A Ss D) := by
  obtain ⟨i₀⟩ := nonempty_of_neBot (c.filter : Filter ι)
  have dpos := (h i₀).pos
  refine (Scales.BundleLimit.HasLim.of_approx fun ε pos => ?_).subLim
  obtain ⟨D', hD', near⟩ := hD.exists_test_near (mul_pos dpos pos)
  refine ⟨_, .of_approx fun ε pos => ?_, .of_forall fun i => (h i).dist_left_le hD hD'.isDivisor near _⟩
  obtain ⟨C, -, bound⟩ := hD'.isBump.exists_le
  obtain ⟨r, hr, small⟩ := exists_pos_mul_lt dpos (2 * C)
  obtain ⟨n, F, x, le, large, apart, hF⟩ := hD'.isBump.exists_cells hr (mul_pos dpos pos)
  have div (k) := (hF k).1.isDivisor
  have adm (k) : Admissible d (F k) :=
    LivesNear.admissible (fun y hy => (Pt.abs_u_sub_le ..).trans ((hF k).2.2 y hy).le) hr.le
      (fun y => ((Finset.single_le_sum (fun k _ => (div k).1) (Finset.mem_univ k)).trans le y).trans (bound y)) (by linarith)
  refine ⟨_, ⟨_, .finset_inf .univ fun k _ => (lim _ (hF k).1 (adm k)).subLim⟩, .of_forall fun i => ?_⟩
  rw [← (h i).map_sum fun k _ => (div k).left _, ← left_sum, dist_comm]
  · refine le_of_mul_le_mul_left (((h i).dist_le_of_le (.left (.sum fun k _ => div k) _) (hD'.isDivisor.left _)
      (left_mono _ le)).trans ?_) dpos
    rw [deg_left, deg_left, deg_sum fun k _ => (div k).2]
    linarith
  · exact fun k _ l _ ne y => or_iff_not_imp_left.2 fun hy =>
      image_eq_zero_of_notMem_tsupport (f := F l) ((apart ne).notMem_of_mem_left (subset_tsupport (F k) hy))

theorem isPrecurve_limitSections (hψ : ∀ δ, Δ.Lim (fun i => c.factor i • φ i δ) (ψ δ)) :
    IsPrecurve (V.map ψ) d (limitSections A Ss) := by
  obtain ⟨i₀⟩ := nonempty_of_neBot (c.filter : Filter ι)
  have one : E'.dim = 1 := A.dim_eq (.of_forall fun i => (h i).dim_eq)
  have lim {D} := subLim_limitSections (D := D) A h lim
  refine ⟨(h i₀).pos, one, ?_, fun hD hD' => ?_, fun hD hD' le => ?_, fun hp hj hδ hA hL hD hD' adm dom => ?_⟩
  · obtain ⟨T, hT, l⟩ := IsBaseCurve.exists_limit (P := fun i => P.map (φ i)) (P' := P.map ψ) A (fun p => hψ (P p))
      fun i => (h i).isBaseCurve
    rw [← isBaseCurveOf_one one] at hT ⊢
    exact hT.congr fun hD => (l _ hD).eq (lim (hD.base.right _)) (.of_forall fun i => by rw [← right_left, left_base]; rfl)
  · exact (lim (hD.sup hD')).eq ((lim hD).inf (lim hD')) (.of_forall fun i => (h i).map_sup (hD.left _) (hD'.left _))
  · exact le_of_tendsto' (((lim hD).tendsto_val.sub (lim hD').tendsto_val).const_mul d) fun i =>
      ((h i).val_sub_le (hD.left _) (hD'.left _) (left_mono _ le)).trans (by simp)
  · refine (lim (hL.add hD)).red_le_red (lim (hL.add hD')) ((hψ _).smul _) (.of_forall fun i => ?_)
    have := (h i).fermat hp hj (mul_pos (exp_pos _) hδ) hA (hL.left _) (hD.left _) (hD'.left _) (adm.left _)
      fun g hg => (dom g hg).left (log (c.factor i))
    rwa [exp_log (c.factor_pos i), mul_comm, mul_smul] at this

end

theorem tendsto_log_factor_add (c : Scales ι) [c.IsFar] (u : ℝ) : Tendsto (fun i => log (c.factor i) + u) c.filter atTop :=
  tendsto_atTop_add_const_right _ u (tendsto_log_atTop.comp Scales.IsFar.tendsto)

omit [SheetGroup K] in
theorem left_central_left (u : ℝ) (x : Pt K) : left (.central u) (left x D) = left ⟨u + x.u, x.sheet⟩ D := by
  rw [left_left]; congr 1; ext <;> simp

namespace IsWeakCurve

variable [c.IsFar] {Δ : c.DepthLimit (fun _ => Λ) Λ'} (h : IsWeakCurve V d S) (A : c.BundleLimit Δ (fun _ => E) E')
include h

theorem subLim_limit (hD : IsDivisor D) :
    A.SubLim (fun i => S (left (.central (log (c.factor i))) D)) (limitSections A (fun _ => S) D) := by
  refine (Scales.BundleLimit.HasLim.of_approx_degGE fun ε pos => ?_).subLim
  obtain ⟨C, -, ev⟩ := h.approx_left hD pos
  refine ⟨-C, ((tendsto_log_factor_add c 0).eventually ev).mono fun i all => ?_⟩
  simpa [exp_log (c.factor_pos i), and_comm, dist_comm, Pt.central] using all 1

theorem approx_limit (hD : IsDivisor D) {ε : ℝ} (pos : 0 < ε) : ∃ C > 0, ∀ x : Pt K,
    ∃ Y : E'.Sub, dist Y (limitSections A (fun _ => S) (left x D)) ≤ ε ∧ Y.DegGE (-(C * x.freq)) := by
  obtain ⟨C, hC, ev⟩ := h.approx_left hD pos
  refine ⟨C, hC, fun x => ((h.subLim_limit A (hD.left x)).exists_degGE_near ?_).imp
    fun Y hY => ⟨(dist_comm ..).trans_le hY.2, hY.1⟩⟩
  filter_upwards [(tendsto_log_factor_add c x.u).eventually ev] with i all
  obtain ⟨Y, near, hY⟩ := all x.sheet
  exact ⟨Y, hY.mono (by rw [exp_add, exp_log (c.factor_pos i), Pt.freq]; linarith), by rwa [dist_comm, left_central_left]⟩

theorem approx_thin_limit (hD : IsBump D) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x : Pt K,
    ∃ Y : E'.Sub, dist Y (limitSections A (fun _ => S) (left x (t • D))) ≤ t * ε ∧
      Y.DegGE (-(t * (x.freq * (wt D + ε)))) := by
  filter_upwards [h.approx_thin_left hD (half_pos pos), self_mem_nhdsWithin] with t ev (ht : 0 < t) x
  refine ((h.subLim_limit A ((hD.isDivisor.smul ht.le).left x)).exists_degGE_near ?_).imp
    fun Y hY => ⟨(dist_comm ..).trans_le hY.2, hY.1⟩
  filter_upwards [(tendsto_log_factor_add c x.u).eventually
    ((eventually_sup.1 ev).2.and (tendsto_exp_atTop.eventually_ge_atTop 1))] with i ⟨all, large⟩
  obtain ⟨Y, near, hY⟩ := all x.sheet
  rw [exp_add, exp_log (c.factor_pos i), ← Pt.freq] at hY large
  exact ⟨Y, hY.mono (by linear_combination t * ε / 2 * large), by rw [dist_comm, left_central_left]; nlinarith⟩

theorem limit : IsWeakCurve (V.map Δ.hom) d (limitSections A fun _ => S) := by
  refine ⟨isPrecurve_limitSections (φ := fun _ => .id Λ) A (fun _ => h.1)
    (fun D hD _ => (h.subLim_limit A hD.isDivisor).hasLim) Δ.lim_hom,
    fun hD ε pos => (h.approx_limit A hD.isDivisor pos).imp fun C all => .of_forall fun u => all.2 _, fun hχ ε pos => ?_⟩
  filter_upwards [h.approx_thin_limit A hχ pos, self_mem_nhdsWithin] with t all (ht : 0 < t)
  exact .of_forall fun u => (all (.central u)).imp fun Y hY => ⟨hY.1, hY.2.mono (by rw [Pt.frequency_central]; nlinarith)⟩

end IsWeakCurve

end FontaineMazurTheory.Cover
