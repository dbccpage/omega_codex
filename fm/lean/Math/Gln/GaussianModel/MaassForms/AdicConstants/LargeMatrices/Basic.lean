import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Size
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Extension
import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.Defs
import Gln.GaussianModel.Foundations.Limit.Extensions

noncomputable section
namespace Maass
open Filter Topology GaussianFoundations GaussianFoundations.Galois Module
open Finsupp (linearCombination)
open GaussianFoundations.Motives.Fields.NumberFieldEmbedding (under weight)

variable {τ : Scale} {K F F' : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field F'] [NumberField F'] {ι : τ → Type} {L L' : Lin}
  {a b : ∀ i, Matrix (ι i) (ι i) K} {D : Spot K →₀ ℝ}

namespace Matrices
variable [Sited L] [Sited L'] (𝓜 : Matrices τ K Adic.Admissible L) (R : Chart ι)

@[simp] theorem act_zero : 𝓜.act (R.kernel fun _ => 0) = 0 := by simpa using 𝓜.act_add R .zero .zero

theorem act_sub (h : Adic.Admissible a) (h' : Adic.Admissible b) : 𝓜.act (R.kernel fun i => a i - b i) = 𝓜.act (R.kernel a) - 𝓜.act (R.kernel b) :=
  eq_sub_of_add_eq (by simpa using (𝓜.act_add R (h.sub h') h').symm)

theorem act_neg (h : Adic.Admissible a) : 𝓜.act (R.kernel fun i => -a i) = -𝓜.act (R.kernel a) := by simpa using 𝓜.act_sub R .zero h

theorem act_of_isEmpty (h : ¬∀ᶠ i in τ.𝒰, Nonempty (R.Copy i)) (a) : 𝓜.act (R.kernel a) = 0 := by
  classical
  have e : ∀ᶠ i in τ.𝒰, 0 = if Nonempty (R.Copy i) then a i else 0 := (Ultrafilter.eventually_not.2 h).mono fun _ h => (ite_eq_right h).symm
  rw [← 𝓜.act_zero R, 𝓜.act_congr R .zero (Adic.Admissible.zero.congr e) e]
  congr 1; ext i x y; unfold Chart.kernel; split
  · rename_i h; obtain ⟨_, _, c, _⟩ := id h; simp [Nonempty.intro c]
  · rfl

def restrict (f : F →+* K) : Matrices τ F Adic.Admissible L :=
  have e {ι : τ → Type} (R : Chart ι) a := (R.kernel_map a (fun _ => f) fun _ => f.map_zero).symm
  { act k := 𝓜.act fun i x y => f (k i x y)
    act_unit := by simpa [e] using 𝓜.act_unit
    act_congr R _ _ a b h := by simpa only [e] using 𝓜.act_congr R (a.map f) (b.map f) (h.mono fun _ h => by rw [h])
    act_add R _ _ a b := by simpa only [e, Matrix.map_add _ f.map_add] using 𝓜.act_add R (a.map f) (b.map f)
    act_mul R _ _ a b := by simpa only [e, Matrix.map_mul] using 𝓜.act_mul R (a.map f) (b.map f)
    act_tens R R' d _ _ a b := by simp only [e]; rw [← 𝓜.act_tens R R' d (a.map f) (b.map f)]; congr 2; ext; simp
    perm_act R g _ a := by simpa only [e] using 𝓜.perm_act R g (a.map f) }

theorem restrict_act (f : F →+* K) (a) : (𝓜.restrict f).act (R.kernel a) = 𝓜.act (R.kernel fun i => (a i).map f) :=
  congrArg 𝓜.act (R.kernel_map a (fun _ => f) fun _ => f.map_zero).symm

theorem extends_restrict (f : F →+* K) : 𝓜.Extends (𝓜.restrict f) f := fun R _ _ => (𝓜.restrict_act R f _).symm

variable {𝓜} {𝓦 : Matrices τ F Adic.Admissible L} {𝓥 : Matrices τ F' Adic.Admissible L} {f : F →+* K} {g : F' →+* F}

theorem Extends.refl : 𝓜.Extends 𝓜 (.id K) := fun _ _ _ => rfl

theorem Extends.trans (h : 𝓜.Extends 𝓦 f) (h' : 𝓦.Extends 𝓥 g) : 𝓜.Extends 𝓥 (f.comp g) := fun R _ a => (h R (a.map g)).trans (h' R a)

theorem Extends.map (h : 𝓜.Extends 𝓦 f) (φ : SitedFieldEmbedding L L') : (𝓜.map φ).Extends (𝓦.map φ) f := fun R _ a => congrArg φ.onMap (h R a)

end Matrices

namespace Wide
variable [World L] [World L'] (𝓦 : Wide τ K L) (R : Chart ι)

theorem ext {𝓦 𝓥 : Wide τ K L} (h : 𝓦.act = 𝓥.act) (d : ∀ v, 𝓦.div v = 𝓥.div v) : 𝓦 = 𝓥 := by
  have : 𝓦.unit = 𝓥.unit := by rw [← 𝓦.divisorDegree_div none, d, divisorDegree_div]
  have := Matrices.ext h
  have := funext d
  cases 𝓦; congr

abbrev divisor : (Spot K →₀ ℝ) →ₗ[ℝ] L.Div := linearCombination ℝ 𝓦.div

theorem divisor_nonneg (h : 0 ≤ D) : 0 ≤ 𝓦.divisor D := Finset.sum_nonneg fun v _ x => mul_nonneg (h v) (𝓦.div_nonneg v x)

theorem divisor_mono : Monotone 𝓦.divisor := fun _ _ h => by simpa using 𝓦.divisor_nonneg (sub_nonneg.2 h)

theorem divisorDegree_divisor_eq_sum_mul_unit (D) : ddeg (𝓦.divisor D) = (D.sum fun _ c => c) * 𝓦.unit := by
  simp [Finsupp.linearCombination_apply, map_finsuppSum, divisorDegree_div, Finsupp.sum_mul]

theorem exists_place (x) : ∃ v, ∀ D, (𝓦.divisor D).1 x = D v * (𝓦.div v).1 x := by
  obtain ⟨v, h⟩ : ∃ v, ∀ w ≠ v, (𝓦.div w).1 x = 0 := by
    by_cases! h : ∀ v, (𝓦.div v).1 x = 0
    · exact ⟨none, fun w _ => h w⟩
    refine h.imp fun v h w n => ?_
    have : min ((𝓦.div w).1 x) ((𝓦.div v).1 x) = 0 := congr($(𝓦.div_inf n).1 x)
    grind
  refine ⟨v, fun D => ?_⟩
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Finset.sum_apply]
  exact Finset.sum_eq_single v (fun w _ n => by simp [h w n]) (by simp +contextual)

theorem divisor_inf (D E) : 𝓦.divisor (D ⊓ E) = 𝓦.divisor D ⊓ 𝓦.divisor E := Subtype.ext <| funext fun x => by
  obtain ⟨v, h⟩ := 𝓦.exists_place x
  exact (h _).trans ((min_mul_of_nonneg _ _ (𝓦.div_nonneg v x)).trans (congrArg₂ min (h D) (h E)).symm)

theorem ht_graph_le (h : Adic.Admissible a) (s : Adic.SizeLe a D) (p : 0 ≤ D) : ht (𝓦.act (R.kernel a)).graph ≤ (D.sum fun _ c => c) * 𝓦.unit := by
  rw [← sub_eq_zero.1 (𝓦.deg_graph R h s), ← divisorDegree_divisor_eq_sum_mul_unit]
  exact (vol_mono (D' := fun _ => 𝓦.divisor D) (by simpa using 𝓦.divisor_nonneg p) _).trans (by simp)

theorem neutral (h : Adic.Admissible a) (s : Adic.SizeLe a 0) : Neutral.HasMap (𝓦.act (R.kernel a)) :=
  ⟨𝓦.bdl_graph R h, le_antisymm (by simpa using 𝓦.ht_graph_le R h s le_rfl) (ht_nonneg (𝓦.bdl_graph R h))⟩

def restrict (f : F →+* K) : Wide τ F L where
  toMatrices := 𝓦.toMatrices.restrict f
  div u := 𝓦.divisor (Adic.liftSize f (.single u 1))
  div_nonneg u := 𝓦.divisor_nonneg fun v => by rw [Adic.liftSize_apply]; exact mul_nonneg (by positivity) (Finsupp.single_nonneg.2 zero_le_one _)
  unit := finrank ℚ K / finrank ℚ F * 𝓦.unit
  unit_pos := mul_pos (div_pos (mod_cast finrank_pos) (mod_cast finrank_pos)) 𝓦.unit_pos
  divisorDegree_div u := by
    have := Adic.weight_cast_pos u
    simp [Adic.liftSize, divisorDegree_div, ← Finset.sum_mul, Adic.sum_weight]; field
  div_inf {u w} n := by
    classical
    rw [← divisor_inf, ← 𝓦.divisor.map_zero]; congr 1; ext v
    have : (0 : ℝ) ≤ weight v / weight (v.map (under f)) := by positivity
    simp only [Finsupp.inf_apply, Adic.liftSize_apply, Finsupp.single_apply, Finsupp.zero_apply, ← mul_min_of_nonneg _ _ this]
    exact mul_eq_zero_of_right _ (by grind)
  bdl_graph R _ h := by rw [Matrices.restrict_act]; exact 𝓦.bdl_graph R (h.map f)
  deg_graph R _ D h s := by
    rw [Matrices.restrict_act, show (linearCombination ℝ fun u => 𝓦.divisor (Adic.liftSize f (.single u 1))) = 𝓦.divisor ∘ₗ Adic.liftSize f by ext : 2; simp]
    exact 𝓦.deg_graph R (h.map f) (s.map f)

variable (f : F →+* K)

@[simp] theorem restrict_toMatrices : (𝓦.restrict f).toMatrices = 𝓦.toMatrices.restrict f := rfl

@[simp] theorem restrict_unit : (𝓦.restrict f).unit = finrank ℚ K / finrank ℚ F * 𝓦.unit := rfl

theorem restrict_div (u) : (𝓦.restrict f).div u = (weight u : ℝ)⁻¹ • ∑ v ∈ Adic.placesAbove₂ f u, (weight v : ℝ) • 𝓦.div v := by simp [restrict, Adic.liftSize]

theorem restrict_divisor (D) : (𝓦.restrict f).divisor D = 𝓦.divisor (Adic.liftSize f D) :=
  LinearMap.congr_fun (g := 𝓦.divisor ∘ₗ Adic.liftSize f) (by ext : 2; simp [restrict]) D

@[simp] theorem restrict_restrict (g : F' →+* F) : (𝓦.restrict f).restrict g = 𝓦.restrict (f.comp g) :=
  ext rfl fun _ => (𝓦.restrict_divisor f _).trans (congrArg _ (Adic.liftSize_liftSize ..))

variable (φ : Ext L L')

def map : Wide τ K L' where
  toMatrices := 𝓦.toMatrices.map ⟨φ.toEmb, φ.map_perm⟩
  div v := φ.div (𝓦.div v)
  div_nonneg v := φ.div_nonneg (𝓦.div_nonneg v)
  unit := 𝓦.unit
  unit_pos := 𝓦.unit_pos
  divisorDegree_div v := (φ.divisorDegree_div _).trans (𝓦.divisorDegree_div v)
  div_inf h := by rw [← φ.div_inf, 𝓦.div_inf h, map_zero]
  bdl_graph R _ h := by rw [Matrices.graph_map]; exact φ.bdl_iff.2 (𝓦.bdl_graph R h)
  deg_graph R _ D h s := by
    rw [Matrices.graph_map, ← 𝓦.deg_graph R h s, ← φ.deg_eq _ (𝓦.bdl_graph R h)]
    congr 1; funext k; cases k <;> simp [Finsupp.apply_linearCombination, Function.comp_def]

theorem map_toMatrices : (𝓦.map φ).toMatrices = 𝓦.toMatrices.map ⟨φ.toEmb, φ.map_perm⟩ := rfl

@[simp] theorem map_act (k) : (𝓦.map φ).act k = φ.onMap (𝓦.act k) := rfl

theorem graph_map (k) : ((𝓦.map φ).act k).graph = φ (𝓦.act k).graph := Matrices.graph_map ..

@[simp] theorem map_div (v) : (𝓦.map φ).div v = φ.div (𝓦.div v) := rfl

@[simp] theorem map_unit : (𝓦.map φ).unit = 𝓦.unit := rfl

theorem map_divisor (D) : (𝓦.map φ).divisor D = φ.div (𝓦.divisor D) := (Finsupp.apply_linearCombination ..).symm

theorem restrict_map : (𝓦.map φ).restrict f = (𝓦.restrict f).map φ := ext rfl fun _ => 𝓦.map_divisor φ _

end Wide
end Maass
