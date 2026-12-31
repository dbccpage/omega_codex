import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Sections
import Gln.GaussianModel.SteinbergRankThree.Line.Box.Defs
import Gln.GaussianModel.MaassForms.TwoLegs.ExactSolutions.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Basic

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Legs Filter Topology Finset NumberField.mixedEmbedding
open GaussianFoundations.Ideles (Idele Adele arch site primeIdele primeClass atFin)
open Away (adele)
open scoped Classical Pointwise

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L]

structure Design (𝔩 : Ideles.Place F) (𝓦 : Wide τ F L) where
  dim : ℕ
  real : mixedSpace F ≃L[ℝ] Fin dim → ℝ
  P₀ : Maass.Legs.Pattern L (Fin dim → ℝ)
  δ : ℝ
  balanced : Balanced P₀ δ
  gain : ℝ
  gain_nonneg : 0 ≤ gain
  lt : δ < gain ^ 2
  big : ∀ᶠ x in Ideles.fine F, ∀ z, ∀ s > 0, let X := (P₀.comap real).line x z; gain * (s * #X.support) ≤ count 𝓦.toMatrices X s (s * #X.support / 2)
  R : Set Site
  dial : Dial L
  finite : (R ∪ dial.sites).Finite
  spec : R.Countable ∧ Disjoint R dial.sites ∧ ∀ y, On R (P₀ y)

theorem tendsto_pow (𝔩 : Ideles.Place F) (c : Cl F) : Tendsto (fun m : ℕ => c * primeClass 𝔩 ^ m) atTop (fine F) := tendsto_comap_iff.2 <| by
  simpa [Function.comp_def] using tendsto_atTop_add_const_left _ (Ideles.pos c)
    (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (Ideles.one_lt_pnorm' 𝔩)))

theorem tendsto_zpow (𝔩 : Ideles.Place F) (x : Idele F) (j : ℤ) : Tendsto (fun m : ℕ => x * primeIdele 𝔩 ^ (m + j)) atTop (Ideles.fine F) := tendsto_comap_iff.2 <| by
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_comap_iff.1 (tendsto_pow 𝔩 (x * primeClass 𝔩 ^ j)))).congr fun m => ?_
  simp only [Function.comp_apply, Ideles.inorm_eq_exp]; congr 2; simp [primeClass]; ring

namespace Design
variable {𝔩 : Ideles.Place F} {𝓦 : Wide τ F L} (S : Design 𝔩 𝓦) {v w : Away 𝔩} {s ε : ℝ}

def P : Maass.Legs.Pattern L (mixedSpace F) := S.P₀.comap S.real

theorem off (y) : On S.dial.sitesᶜ (S.P y) := On.compl (S.spec.2.2 _) S.spec.2.1.symm

def μ (v : Away 𝔩) : L.Sub Unit := if v ∈ Line.integral 𝔩 then S.P₀ (re S.real v) else ⊤

theorem marking : Marking S.μ (height 𝔩 S.real) S.δ := Theta.marking _ S.balanced

theorem mark_lift (v : Away 𝔩) : S.P.mark (adele v) = S.μ v := if_congr mem_integral.symm rfl rfl

theorem on_μ (v) : On S.R (S.μ v) := S.mark_lift v ▸ S.P.class_mark (fun _ => S.spec.2.2 _) _

theorem areBoxes (t : (Away 𝔩)ˣ) (j : ℤ) : AreBoxes (fun v => S.μ (t • v)) j fun m => S.P.line (idele t * primeIdele 𝔩 ^ (m + j)) (adele (0 : Away 𝔩)) :=
  fun m a => by
    simp only [← mark_lift, Pattern.line_toFun, Pattern.mark, site_mem_integral, arch_site, zero_add, ite_and, mem_integral]

def V (v : Away 𝔩) : Cl F → ℝ → L.Sub Unit := S.P.box 𝓦.toMatrices S.dial (adele v)

variable (𝔩) in
def ball : Set (Away 𝔩) := (exists_compact_mem_nhds (0 : Away 𝔩)).choose

def B : Set (Away 𝔩) := {v | ∀ w, w - v ∈ ball 𝔩 → S.μ w = ⊤}

theorem far : S.B ∈ cocompact _ := by
  obtain ⟨D, -, h⟩ := S.marking.outer 1 one_pos
  exact mem_cocompact.2 ⟨_, (IsCompact.prod (hasCompactSupport_div D) (exists_compact_mem_nhds (0 : Away 𝔩)).choose_spec.1).image continuous_sub,
    fun v n w b => by_contra fun t => n ⟨(w, w - v), ⟨subset_tsupport _ (one_pos.trans_le (h w t)).ne', b⟩, sub_sub_cancel ..⟩⟩

theorem unmarked (b : v ∈ S.B) : S.P.mark (adele v) = ⊤ :=
  (S.mark_lift v).trans (b v (sub_self v ▸ mem_of_mem_nhds (exists_compact_mem_nhds _).choose_spec.2))

theorem small_mem {δ : ℝ} (p : 0 < δ) : ∀ᶠ v in 𝓝 0, ‖arch (adele v)‖ ≤ δ ∧ v ∈ Line.integral 𝔩 :=
  .and ((Continuous.tendsto (f := fun v : Away 𝔩 => ‖arch (adele v)‖) (by fun_prop) 0).eventually_le_const (by simpa)) (isOpen_integral.mem_nhds (zero_mem _))

theorem mem_small {x : Adele F} {δ} : x ∈ Ideles.small F 1 δ ↔ ‖arch x‖ ≤ δ ∧ x ∈ Ideles.integral F := by simp [Ideles.small, Ideles.multiples, Ideles.integral]

theorem on_V (b : v ∈ S.B) (p : 0 < s) (c) : On (S.R ∪ S.dial.sites) (S.V v c s) :=
  (ExactLines.out 𝓦).on_value _ p (by simpa [site] using S.unmarked b) (fun _ => S.P.class_mark S.off _) fun _ => S.P.class_mark (fun _ => S.spec.2.2 _) _

theorem V_unit (b : v ∈ S.B) (p : 0 < s) {x : (𝔩.adicCompletion F)ˣ} (m : ‖x.1‖ = 1) (c) : S.V v (c * atFin 𝔩 x) s = S.V v c s := by
  refine S.P.box_unit' (ExactLines.out 𝓦) _ (S.unmarked b) p ⟨by simp, fun w => ?_⟩ (fun w => ?_) c <;> obtain rfl | n := eq_or_ne w 𝔩
  · simpa [m] using Ideles.norm_sub_le_max x.1 1
  · simp [Ideles.fin_ne n]
  · simp
  · simp [Ideles.fin_ne n]

variable [Boxes]

theorem exists_dense : ∃ I : Set S.B, I.Countable ∧ ∀ v : S.B, ∀ ε > 0, ∃ w : I, ∀ᶠ c in fine F, ∀ s > 0, dist (S.V v c s) (S.V w c s) ≤ ε := by
  obtain ⟨I, c, d⟩ := TopologicalSpace.exists_countable_dense S.B
  refine ⟨I, c, fun v ε e => ?_⟩
  obtain ⟨δ, p, near⟩ := Boxes.near 𝓦 S.dial S.P S.off ε e
  obtain ⟨w, i, h⟩ := d.inter_nhds_nonempty (Continuous.tendsto' (f := fun w : S.B => w.1 - v) (by fun_prop) v 0 (sub_self _) (small_mem p))
  exact ⟨⟨w, i⟩, near.mono fun c n => n _ _ (S.unmarked v.2) (S.unmarked w.2) (by rw [← map_sub, mem_small]; exact h)⟩

theorem eventually_dist_le (b : v ∈ S.B) (e : 0 < ε) (c : Cl F) : ∀ᶠ d in 𝓝 c, ∀ᶠ m : ℕ in atTop,
    dist (S.V v (d⁻¹ * primeClass 𝔩 ^ m) (.exp (Ideles.pos d))) (S.V v (c⁻¹ * primeClass 𝔩 ^ m) (.exp (Ideles.pos c))) ≤ ε := by
  obtain ⟨O, o, near⟩ := (Boxes.isBox 𝓦 _ _ S.off (S.unmarked b)).near _ (half_pos e)
  filter_upwards [Continuous.tendsto' (f := fun d => c / d) (by fun_prop) c 1 (div_self' c) o,
    Metric.tendsto_nhds.1 (Continuous.tendsto (f := fun d : Cl F => Ideles.pos d) (by fun_prop) c) (ε / 4) (by positivity)] with d o p
  filter_upwards [(tendsto_pow 𝔩 c⁻¹).eventually near] with m near
  have one := near _ o _ (Real.exp_pos (Ideles.pos d))
  have two : dist (S.V v (c⁻¹ * primeClass 𝔩 ^ m) _) (S.V v (c⁻¹ * primeClass 𝔩 ^ m) _) ≤ _ := (ExactLines.out 𝓦).dist_value_log _ (Real.exp_pos (Ideles.pos d))
    (Real.exp_pos (Ideles.pos c)) (by simpa [site] using S.unmarked b) fun _ => S.P.class_mark S.off _
  rw [show c⁻¹ * primeClass 𝔩 ^ m * (c / d) = d⁻¹ * primeClass 𝔩 ^ m by rw [mul_right_comm, div_eq_mul_inv, inv_mul_cancel_left]] at one
  rw [Real.log_exp, Real.log_exp, ← Real.dist_eq] at two
  exact (dist_triangle ..).trans ((add_le_add one two).trans (by linarith))

end Design
end SteinbergRankThree.Line.Theta
