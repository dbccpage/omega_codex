import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.LeadingDigits.Offset

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Filter Topology MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {ℓ N : ℕ} {x : State ℓ → UnitAddCircle}

namespace Projection
variable (R : Digits L ℓ)

def fine (ℓ : ℕ) : Filter (Control ℓ Digit) := comap (fun K => K.digits.card) atTop ⊓ comap (fun K => (K.digits : Set Digit)) cofinite.smallSets

theorem tendsto_card : Tendsto (fun K => K.digits.card) (fine ℓ) atTop := tendsto_inf_left tendsto_comap

theorem avoids (S : Finset Digit) : ∀ᶠ K in fine ℓ, Disjoint S K.digits :=
  ((tendsto_inf_right tendsto_comap).eventually (eventually_smallSets_subset.2 S.finite_toSet.compl_mem_cofinite)).mono
    fun _ h => Finset.disjoint_right.2 h

instance : (fine ℓ).NeBot := ((atTop_basis.comap _).inf (hasBasis_cofinite.smallSets.comap _)).neBot_iff.2 fun {a} h => by
  obtain ⟨T, s, c⟩ := h.2.infinite_compl.exists_subset_card_eq a.1
  obtain ⟨K, rfl⟩ := Control.exists_digits (ℓ := ℓ) T
  exact ⟨K, c.ge, s⟩

variable [l : Fact (1 < ℓ)]

open Classical in
def limit (N : ℕ) (x : State ℓ → UnitAddCircle) : L.SubspaceFlag :=
  if IsVariable N x then (@limUnder _ _ _ ⟨⟨0⟩⟩ (fine ℓ) fun K => Sq.mk (cut R N K x)).1 else 0

theorem limit_eq_zero (h : ¬IsVariable N x) : limit R N x = 0 := by simp [limit, h]

theorem tendsto_mesh : Tendsto (fun K => K.U⁻¹) (fine ℓ) (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt (r := (ℓ : ℝ)) (mod_cast l.out)).comp tendsto_card).inv_tendsto_atTop

theorem tendsto_err (N : ℕ) {e : Control ℓ Digit → ℝ} {ε} (t : Tendsto e (fine ℓ) (𝓝 ε)) :
    Tendsto (fun K => err N K (e K)) (fine ℓ) (𝓝 (2 * √(N + 6) * (4 * (ε * ℓ ^ N)) ^ (3⁻¹ : ℝ))) := by
  rw [show 4 * (ε * ℓ ^ N) = 2 * ((ℓ ^ N : ℕ) * (2 * ε + 0)) by push_cast; ring]
  exact (((((t.const_mul _).add tendsto_mesh).const_mul _).const_mul _).rpow_const (by simp)).const_mul _

theorem converges (h : IsVariable N x) : Converges (cut R N · x) (fine ℓ) (limit R N x) := by
  obtain ⟨S, s⟩ := h.2
  simp only [limit, h, ite_true, converges_iff]
  refine tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε p => ?_⟩))
  have e := (avoids S).and ((tendsto_err (ℓ := ℓ) N tendsto_mesh).eventually_lt_const (u := ε / 4) (by simpa))
  obtain ⟨K, d, b⟩ := e.exists
  refine ⟨{y | dist (Sq.mk (cut R N K x)) y < ε / 2}, (e.and (avoids K.digits)).mono fun _ a => ?_, fun y a z b => ?_⟩
  · exact (d2_cut_cut R h s d a.1.1 a.2).trans_lt (by linarith [a.1.2])
  · linarith [a.out, b.out, dist_triangle_left y z ⟨cut R N K x⟩]

open Classical in
theorem limit_in {P} (lat : IsLat P) (cl : IsClosed {X | P X}) (H : IsVariable N x → ∀ᶠ K in fine ℓ, (cut R N K x).In P) :
    ((√N)⁻¹ • limit R N x).In P :=
  In.smul (if h : IsVariable N x then (converges R h).isIn cl (H h) else limit_eq_zero R h ▸ lat.zero) lat _

def printed : Lead R where
  flag N x := (√N)⁻¹ • limit R N x
  neutral N x := limit_in R (isLat_class _) (closed_neutral _) fun _ => .of_forall fun _ t => ((nearest ..).off t).1
  mean_eq N x := by
    by_cases h : IsVariable N x; swap; · simp [limit_eq_zero R h]
    obtain ⟨S, s⟩ := h.2
    rw [mean_smul _ (by positivity),
      tendsto_nhds_unique_of_eventuallyEq (converges R h).mean tendsto_const_nhds ((avoids S).mono fun _ => mean_cut R h s), mul_zero]
  on N x S d := limit_in R (isLat_class _) (On.closed _ _) fun h =>
    let ⟨T, l, s⟩ := h.2.exists_subset d; (avoids T).mono fun _ D t => On.mono (on_cut R h s D t) (image_mono l)
  gate N γ x := by
    rw [aut_smul]; congr 1
    by_cases h : IsVariable N x; swap
    · rw [limit_eq_zero R h, limit_eq_zero R fun v => h (by simpa using v.comp γ), aut_zero]
    obtain ⟨S, s, g⟩ := h.2.exists_dependsOn_and_gateOn γ
    refine Converges.unique (Tendsto.congr' ?_ ((converges R h).aut (R.gate γ))) (converges R (x := x ∘ γ⁻¹.1) (h.comp γ⁻¹))
    filter_upwards [avoids S] with K D; rw [gate_cut R h s D g]
  C := 2 * √7 * 4 ^ (3⁻¹ : ℝ)
  C_pos := by positivity
  near {N x} h := by
    obtain ⟨S, s⟩ := h.2
    grw [d2_smul _ _ (by positivity), le_of_tendsto ((converges R h).d2 (.const _)) ((avoids S).mono fun _ => cut_near R h s), inv_mul_eq_div,
      ← Real.one_le_rpow (x := 4) (by simp) (by simp), mul_one]
    gcongr; norm_num
  moment N x φ Y := by
    have m := Y.continuous.measurable
    rw [← cost_differenceMean_zero _ m]
    by_cases h : IsVariable N x; swap; · simp [limit_eq_zero R h, Y.cost_diffMean_self]
    obtain ⟨S, s⟩ := h.2
    have g : gaussianReal 0 1 = (gaussianReal 0 N).map ((√N)⁻¹ * ·) := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; ext; simp [h.pos.ne']
    rw [← Flag.smul_zero (√N)⁻¹, cost_differenceMean_smul _ _ m (by positivity), g, lintegral_map (by fun_prop) (by fun_prop)]
    exact (Y.mul _).cost_diffMean_le_of_tendsto (converges R h).tendsto tendsto_const_nhds ((avoids S).mono fun _ D => cost_cut R h s D (Y.mul _))
  d2_le {N x x' ε} h h' e := by
    obtain ⟨S, s⟩ := h.2.pair h'.2
    have o : (1 : ℝ) ≤ N := mod_cast h.pos
    have q : (0 : ℝ) < ℓ ^ N := mod_cast NeZero.pos _
    have p : 0 ≤ ε := by simpa [le_div_iff₀ q] using dist_nonneg.trans (e 0)
    grw [d2_smul _ _ (by positivity), le_of_tendsto_of_tendsto ((converges R h).d2 (converges R h')) (tendsto_err N tendsto_const_nhds)
      ((avoids S).mono fun _ D => d2_cut_le R h (dependsOn_map s Prod.fst) D h' (dependsOn_map s Prod.snd) e), div_mul_cancel₀ _ q.ne',
      show (N + 6 : ℝ) ≤ 7 * N by linarith, Real.mul_rpow (by simp) p, Real.sqrt_mul (by simp)]
    apply le_of_eq; field_simp
  pair_nonneg {α k N n x} r h := by
    obtain ⟨S, s⟩ := r.1.pair h.2
    rw [pair_smul_left _ _ (by positivity)]
    exact mul_nonneg (by positivity) <| ge_of_tendsto ((converges R h.isVariable).pair (.const _)) <|
      (avoids S).mono fun _ D => pair_cut_nonneg R h.isVariable (dependsOn_map s Prod.snd) D r (dependsOn_map s Prod.fst) h
  carry {α k N n x U γ} f t r h s d H le := by
    obtain ⟨⟨S, a, s⟩, T, b, d⟩ := And.intro (h.2.exists_subset s) (r.1.exists_subset d)
    obtain ⟨⟨V, g⟩, m, M⟩ := And.intro (Gate.exists_finset γ) (exists_torsion r h.2 H)
    have D := disjoint_compl_right.mono a b
    have C := (converges R h).add (.const (R.flag k))
    have e : R.gate γ • (limit R N x + R.flag k) = limit R N x + R.flag k := Converges.unique (Tendsto.congr' (by
      filter_upwards [avoids S, avoids T, avoids V, tendsto_card.eventually_ge_atTop m] with K u v w l
      rw [carry_cut R h s u r d (mod_cast D) v g w H (M _ l)]) (C.aut (R.gate γ))) C
    obtain ⟨t, p, rfl⟩ := exists_nonneg_add_of_le le
    have o := (R.on_flag r d).smul (isLat_class _)
    rw [Flag.add_smul _ (by positivity) p, ← (R.factors D).add_assoc
      (limit_in R (isLat_class _) (On.closed _ _) fun _ => (avoids S).mono fun _ => on_cut R h s) (o _) (o _), ← Flag.smul_add _ _ (by positivity),
      aut_add, aut_smul, e, aut_smul, R.gate_smul_flag_of_reads r]
    congr; exact funext (γ.1.surjective.forall.2 (by simp [H]))

end Projection

theorem Digits.nonempty_lead [Fact (1 < ℓ)] (R : Digits L ℓ) : Nonempty (Lead R) := ⟨Projection.printed R⟩

end GaussianFoundations.SlidingFunctions
