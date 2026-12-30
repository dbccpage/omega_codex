import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Degrees.Defs
import Gln.GaussianModel.MaassForms.RichFields.Ultraproduct

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Degrees
open GaussianFoundations GaussianFoundations.Galois Filter Topology Set Line Descent MeasureTheory

variable {k : Lin} [Tensor k] [Complete k] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {u : Spectator k} {T : Frame k G P} {M : Problem k G P}
  {m : Modulus G} {B : Set P} {r : ℝ → ℝ} {U : P → ℝ → k.Sub Unit} {N : ℝ → k.Sub Unit} {X Y : k.Sub Unit} {x : P}

def digit (n : ℕ) (t : ℝ) : Fin (n + 1) := .clamp ⌊t * n⌋₊ n

theorem measurableSet_digit (n a) : MeasurableSet (digit n ⁻¹' {a}) :=
  (measurable_from_nat (f := (Fin.clamp · n))).comp (Nat.measurable_floor.comp (measurable_mul_const _)) (.singleton a)

theorem dist_digits (h : u.HasIntegral N X) (m : Monotone N) {n : ℕ} (p : 0 < n) :
    dist X ((u.partition _ (measurableSet_digit n)).mix fun a => N (a / n)) ≤ 2 / n := by
  have q : (0 : ℝ) < n := by positivity
  refine (u.uniform.dist_le_of_shift (ε := 1 / n) h (u.hasIntegral_mix _ _ fun _ => h.off _) m
    (fun s t l => m (by simp only [digit, Fin.clamp]; gcongr)) (by positivity) fun t a b => ⟨m ?_, m ?_⟩).trans (by simp [div_eq_mul_inv])
  · have := Nat.lt_floor_add_one ((t + 1 / n) * n); have : 0 < 1 / (n : ℝ) := by positivity
    simp only [digit, Fin.clamp, Nat.cast_min, le_div_iff₀ q, le_min_iff]
    constructor <;> nlinarith [one_div_mul_cancel q.ne']
  · simp only [digit, Fin.clamp, div_le_iff₀ q]
    grw [min_le_left, Nat.floor_le (by positivity)]; gcongr; simp

theorem hasIntegral_ultralimit₂ {I : Type} [Countable I] (𝒲 : Ultrafilter I) {A : I → ℝ → k.Sub Unit} (m : ∀ i, Monotone (A i)) (o : ∀ i t, On u.ownᶜ (A i t)) :
    (u.map (udiag 𝒲 k)).HasIntegral (fun t => ulim 𝒲 (A · t)) (ulim 𝒲 fun i => u.integral (A i)) := by
  have mono : Monotone fun t => ulim 𝒲 (A · t) := fun _ _ l => ultralimit_mono₄ (.of_forall fun i => m i l)
  have h := (u.map (udiag 𝒲 k)).hasIntegral mono fun t => on_ultralimit (.of_forall (o · t))
  refine ⟨h.1, dist_le_zero.1 (ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)) ((eventually_gt_atTop 0).mono fun n p => ?_))⟩
  have a := dist_digits h mono p
  have b := dist_ultralimit_le (𝒰 := 𝒲) (.of_forall fun i => dist_digits (u.hasIntegral (m i) (o i)) (m i) p)
  refine (dist_triangle_right _ _ _).trans ((add_le_add a (le_of_eq_of_le (congrArg _ ?_) b)).trans (le_of_eq (by ring)))
  simp only [Partition.mix, ultralimit_finsetSup, ultralimit_inf, ultralimit_pow, ulim_const_eq_ultrapowerDiagonal]; rfl

theorem Steps.exists_limit (h : Steps u B r U) {l : Filter P} [l.NeBot] (b : B ∈ l) (t : Tendsto (fun x => u.integral (U x)) l (𝓝 Y)) :
    ∃ Z : ℝ → k.Sub Unit, Monotone Z ∧ (∀ D, On u.W (Z D)) ∧ u.HasIntegral Z Y ∧ ∀ᵐ D ∂u.law, HasDerivAt r (rk (Z D)) D := by
  choose x near i using fun n : ℕ => ((Metric.tendsto_nhds.1 t ((1 / 2) ^ n) (by positivity)).and b).exists
  let V (n D) := ⨅ j, U (x (n + j)) D
  have mono (n) : Monotone (V n) := fun _ _ l => iInf_mono fun _ => h.mono _ l
  have on (n D) : On u.W (V n D) := on_iInf fun _ => h.on ..
  have up (D) : Monotone (V · D) := monotone_nat_of_le_succ fun n => le_iInf fun j => iInf_le_of_le (1 + j) (by rw [add_assoc])
  have int (n) : u.HasIntegral (V n) (⨅ j, u.integral (U (x (n + j)))) :=
    have k := u.hasIntegral (mono n) fun D => u.off (on n D)
    ⟨k.1, tendsto_nhds_unique (k.tendsto (fun j => .finsetInf (s := .range j) fun j _ => h.hasIntegral (x (n + j)))
      fun _ => (tendsto_finsetInf _).comp tendsto_finset_range) ((tendsto_finsetInf _).comp tendsto_finset_range)⟩
  have mono' : Monotone fun D => ⨆ n, V n D := fun _ _ l => iSup_mono (mono · l)
  have k := u.hasIntegral mono' fun D => u.off (on_iSup (on · D))
  replace k : u.HasIntegral (fun D => ⨆ n, V n D) Y := by
    refine ⟨k.1, tendsto_nhds_unique (k.tendsto int fun D => tendsto_iSup_of_monotone (up D)) (tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (g := fun n => (1 / 2) ^ n * 3) (fun _ => dist_nonneg) (fun n => ?_) <| zero_mul (3 : ℝ) ▸
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 3)⟩
    have a := excess_iInf_le_sum (A := Y) (X := fun j => u.integral (U (x (n + j)))) (fun j => by grw [excess_le_dist₂, dist_comm, near, pow_add])
      (hasSum_geometric_two.mul_left ((1 / 2) ^ n))
    have b : exc (⨅ j, u.integral (U (x (n + j)))) Y ≤ (1 / 2) ^ n := by grw [iInf_le _ 0, excess_le_dist₂, near, add_zero]
    rw [dist_eq_excess_add_excess]; linarith
  refine ⟨_, mono', fun D => on_iSup (on · D), k, ?_⟩
  have le : ∀ᵐ D ∂u.law, rk (⨆ n, V n D) ≤ rk (U (x 0) D) := (h.ae_hasDerivAt (i 0)).mono fun D d =>
    rk_iSup_le (up D).directed_le fun n => (rk_mono (iInf_le _ 0)).trans ((h.slope _ (i _) D).eq d).ge
  have e : rk Y = rk (u.integral (U (x 0))) := tendsto_nhds_unique_of_eventuallyEq ((continuous_rk.tendsto _).comp t) tendsto_const_nhds
    (mem_of_superset b fun _ b => (h.rk_stack b).trans (h.rk_stack (i 0)).symm)
  rw [k.rk_eq, (h.hasIntegral _).rk_eq, integral_eq_iff_of_ae_le (integrable_rk k.measurable) (integrable_rk (h.hasIntegral _).measurable) le] at e
  filter_upwards [e, h.ae_hasDerivAt (i 0)] with D e d using e ▸ d

def rightward (N : ℝ → k.Sub Unit) (D : ℝ) : k.Sub Unit := ⨅ t : Ioi D, N t

theorem Follows.rightward (h : Follows u T M m B U N) : Follows u T M m B U (rightward N) := by
  have le {D D'} (l : D < D') : Degrees.rightward N D ≤ N D' := iInf_le (fun t : Ioi D => N t) ⟨D', l⟩
  have mono : Monotone (Degrees.rightward N) := fun _ _ l => le_iInf fun t => le (l.trans_lt t.2)
  have on (D) : On (u.W ∪ T.sites) (Degrees.rightward N D) := on_iInf fun _ => h.on_N _
  have e : u.integral N = u.integral (Degrees.rightward N) := eq_of_forall_dist_le fun ε e =>
    (u.uniform.dist_le_of_shift (ε := ε / 2) h.hasIntegral_N (u.hasIntegral mono fun D => by sites [on D, h.new, u.apart]) h.mono_N mono (by positivity)
      fun t _ _ => ⟨le_iInf fun s => h.mono_N (by linarith [s.2.out]), le (by linarith)⟩).trans (by simp; linarith)
  exact ⟨h.new, mono, on, fun D => (le (lt_add_one D)).trans (h.le_sol _), e ▸ h.follows⟩

theorem Follows.sections (h : Follows u T M m B U N) (s : Steps u B r U) (b : x ∈ B) (p : 0 < T.width)
    (le : ∀ D' D, 0 ≤ D' → D' < D → D < T.width → T.unit * (r D' + (T.width - D') * rk (U x D')) ≤ rk (N D)) :
    Sections u T M m B r U (Degrees.rightward N) := by
  refine ⟨s, h.rightward, fun D i ρ slope => le_rk_iInf (h.mono_N.comp (Subtype.mono_coe _)).directed_ge fun t => ?_⟩
  have := T.unit_pos
  obtain rfl | l := i.2.eq_or_lt
  · rw [sub_self, zero_mul, add_zero]
    refine le_of_tendsto (((s.lipschitz b).continuous.continuousWithinAt (s := Iio _)).tendsto.const_mul _) (mem_of_superset (Ioo_mem_nhdsLT p) fun D' i => ?_)
    obtain ⟨D, lo, hi⟩ := exists_between i.2
    have := mul_nonneg (sub_pos.2 i.2).le (rk_nonneg (U x D'))
    exact le_trans (by gcongr; linarith) ((le D' D i.1.le lo hi).trans (rk_mono (h.mono_N (hi.trans t.2).le)))
  obtain ⟨D₂, lo, hi⟩ := exists_between (lt_min l t.2)
  obtain ⟨D₁, a, c⟩ := exists_between lo
  rw [lt_min_iff] at hi
  grw [slope.tangent_le (s.slope x b D₁) a (c.trans hi.1).le, le D₁ D₂ (i.1.trans a.le) c hi.1]
  exact rk_mono (h.mono_N hi.2.le)

end Maass.Legs.ReciprocityClassField.Degrees
