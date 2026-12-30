import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Limit
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Rescaling
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Main

noncomputable section
namespace Maass
open Filter Topology GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding Adic Module NumberField Finset
open GaussianFoundations.Theta (ratPrimes)
open GaussianFoundations.Theta.Marks (HasCharges)

structure AllFields (τ : Scale) (L : Lin) [World L] where
  wide {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) : Wide τ K L
  unit_wide {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) : (wide i).unit = (finrank ℚ K : ℝ)⁻¹
  restrict_wide {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] (i : K →+* Qbar) (f : F →+* K) : (wide i).restrict f = wide (i.comp f)

namespace AllFields
variable {τ : Scale} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {L' : Lin} [World L']
attribute [simp] unit_wide

section
variable {L : Lin} [World L] (𝔸 : AllFields τ L) (i : K →+* Qbar) (f : F →+* K)

abbrev rat : Wide τ ℚ L := 𝔸.wide (Rat.castHom _)

theorem unit_rat : 𝔸.rat.unit = 1 := by simp

theorem extends_wide : (𝔸.wide i).Extends (𝔸.wide (i.comp f)).toMatrices f := 𝔸.restrict_wide i f ▸ Matrices.extends_restrict _ f

theorem extends_rat (f : ℚ →+* K) : (𝔸.wide i).Extends 𝔸.rat.toMatrices f := by rw [rat, Subsingleton.elim (Rat.castHom _) (i.comp f)]; exact 𝔸.extends_wide i f

@[simps] def map (φ : Ext L L') : AllFields τ L' := ⟨fun i => (𝔸.wide i).map φ, 𝔸.unit_wide, fun i f => by rw [Wide.restrict_map, restrict_wide]⟩

def part (v : Spot K) : L.Div := (weight v : ℝ) • (𝔸.wide i).div v

theorem part_nonneg (v) : 0 ≤ 𝔸.part i v := fun x => mul_nonneg (Nat.cast_nonneg _) ((𝔸.wide i).div_nonneg v x)

theorem divisorDegree_part_eq_weight_div_finrank (v) : ddeg (𝔸.part i v) = weight v / finrank ℚ K := by simp [part, Wide.divisorDegree_div, div_eq_mul_inv]

theorem part_inf {v w} (h : v ≠ w) : 𝔸.part i v ⊓ 𝔸.part i w = 0 := by
  rw [inf_eq_zero (𝔸.part_nonneg i v) (𝔸.part_nonneg i w)]
  simp [part, (inf_eq_zero ((𝔸.wide i).div_nonneg v) ((𝔸.wide i).div_nonneg w)).1 ((𝔸.wide i).div_inf h)]

theorem sum_part (u) : ∑ v ∈ placesAbove₂ f u, 𝔸.part i v = 𝔸.part (i.comp f) u := by
  rw [part, ← restrict_wide, Wide.restrict_div, smul_inv_smul₀ (weight_cast_pos u).ne']; rfl

theorem part_rat (i : ℚ →+* Qbar) (p) : 𝔸.part i (some p) = 𝔸.rat.div (some p) := by
  rw [part, le_antisymm ((weight_le p).trans (finrank_self ℚ).le) (weight_pos _), Subsingleton.elim i (Rat.castHom _)]; simp

@[simps div part] def splitting : Splitting L where
  div p := 𝔸.rat.div (some (ratPrimes p).1)
  div_nonneg _ := 𝔸.rat.div_nonneg _
  divisorDegree_div _ := (𝔸.rat.divisorDegree_div _).trans 𝔸.unit_rat
  div_inf h := 𝔸.rat.div_inf (((Option.some_injective _).comp (Subtype.val_injective.comp ratPrimes.injective)).ne h)
  part n 𝔭 := 𝔸.part (algebraMap (layer n) Qbar) (some 𝔭)
  part_nonneg _ _ := 𝔸.part_nonneg _ _
  divisorDegree_part_pos _ _ := by rw [divisorDegree_part_eq_weight_div_finrank]; exact div_pos (weight_cast_pos _) (mod_cast finrank_pos)
  part_inf h := 𝔸.part_inf _ (by simpa)
  sum_part {n p} s h := by
    rw [← 𝔸.part_rat ((algebraMap (layer n) Qbar).comp (Rat.castHom _)), ← sum_part,
      show placesAbove₂ _ _ = s.map .some by ext v : 1; cases v <;> simp [h, under_rat], sum_map]; rfl
  part_le {m n 𝔭 𝔓} l h := (single_le_sum (fun v _ => 𝔸.part_nonneg _ v) ((mem_placesAbove₂ _ (v := some 𝔓)).2
    (congrArg some (IsDedekindDomain.HeightOneSpectrum.ext h)))).trans_eq
      (𝔸.sum_part (algebraMap (layer n) Qbar) (IntermediateField.inclusion (layer_mono l)).toRingHom (some 𝔭))

theorem splitting_map (φ : Ext L L') : (𝔸.map φ).splitting = 𝔸.splitting.map φ := by
  simp only [splitting, Splitting.map, Splitting.push, part, map_smul]; rfl

variable (𝔸 : AllFields .factorial L) (s : Site)

variable (K) in
def degree : ℕ+ := ⟨finrank ℚ K, finrank_pos⟩

@[simp] theorem coe_degree : degree K = finrank ℚ K := rfl

def large : LargeMatrices K (DegreeRescaled L (degree K)) := ((𝔸.wide i).rescaleDegree (degree K)).large (by simp [finrank_pos.ne']) s

def scaling : Scaling (𝔸.large i s) fun 𝔭 => 𝔸.part i (some 𝔭) where
  toEmb := DegreeRescaled.val.toEmb
  ht_le h := ⟨h, le_mul_of_one_le_left (ht_nonneg ((DegreeRescaled.finiteHeight_iff_val _).1 h)) (Nat.one_le_cast.2 (degree K).2)⟩
  distAt_le := ⟨finrank ℚ K, mod_cast finrank_pos, fun t p 𝔭 X Y => by
    rw [DegreeRescaled.distAt_eq X, map_smul, part, smul_smul, mul_comm, large, Wide.large_div, Wide.div_rescaleDegree]
    have l : (weight (some 𝔭) * t : ℝ) ≤ finrank ℚ K * t := by gcongr; exact weight_le 𝔭
    exact distAt_smul_mono _ _ ((𝔸.wide i).div_nonneg _) (mul_pos (weight_cast_pos _) p) l⟩

@[simps toSplitting rat] def base (swaps : (Neutral : Class L).HasSwaps) (charges : ∃ C, HasCharges L C) [HasReadings L] : Base L where
  toSplitting := 𝔸.splitting
  swaps := swaps
  charges := charges
  readings := inferInstance
  rat := 𝔸.rat.large 𝔸.unit_rat s
  div_rat _ := rfl
  scaling _ := ⟨_, _, _, _, DegreeRescaled.hasCharges charges.choose_spec, ⟨𝔸.scaling _ s⟩⟩

end

variable {𝒰 : Ultrafilter ℕ} {L : ℕ → Lin} [∀ n, World (L n)] {c : ℕ → ℝ} {e : ℕ → ℕ+}

@[simps] def lim (Λ : ModelUltralimit 𝒰 L (fun _ => 1) L') (𝔸 : ∀ n, AllFields τ (L n)) : AllFields τ L' where
  wide {K} _ _ i := .lim Λ (𝔸 · |>.wide i) ⟨(finrank ℚ K)⁻¹, by simp [finrank_pos], by simp⟩
  unit_wide i := tendsto_nhds_unique (Wide.tendsto_unit_lim Λ _ _) (by simp)
  restrict_wide i f := ((Wide.isLimit_lim ..).restrict f).unique (Wide.isLimit_lim ..) (by simp only [← restrict_wide]; rfl) fun _ _ => by rw [← restrict_wide]; rfl

@[simps] def stretch (Λ : ModelUltralimit 𝒰 L (fun n => e n) L') (𝔸 : ∀ n, AllFields τ (L n)) : AllFields (τ.stretch 𝒰 e) L' where
  wide {K} _ _ i := .stretch Λ e (𝔸 · |>.wide i) ⟨(finrank ℚ K)⁻¹, by simp [finrank_pos], by simp⟩
  unit_wide i := tendsto_nhds_unique (Wide.tendsto_unit_stretch Λ _ _ _) (by simp)
  restrict_wide i f := ((Wide.isLimit_stretch ..).restrict f).unique (Wide.isLimit_stretch ..) (by simp only [← restrict_wide]; rfl) fun n _ => by
    simp only [← restrict_wide, Wide.restrict_div, liftSize, Finsupp.linearCombination_single, one_smul, map_smul, map_sum, smul_sum, smul_comm (e n : ℝ)]

theorem term_part_stretch (Λ : ModelUltralimit 𝒰 L (fun n => e n) L') (𝔸 : ∀ n, AllFields τ (L n)) (i : K →+* Qbar) (n v) :
    Λ.term n ((stretch Λ 𝔸).part i v) = (e n : ℝ) • (𝔸 n).part i v := by simp [part, smul_comm (e n : ℝ)]

theorem splitting_stretch (Λ : ModelUltralimit 𝒰 L (fun n => e n) L') (𝔸 : ∀ n, AllFields τ (L n)) {S : Splitting L'}
    (h : ∀ n k 𝔭, Λ.term n (S.part k 𝔭) = (e n : ℝ) • (𝔸 n).splitting.part k 𝔭) : (stretch Λ 𝔸).splitting = S := by
  have p : (stretch Λ 𝔸).splitting.part = S.part := funext₂ fun k 𝔭 => Λ.div_ext fun n => (term_part_stretch ..).trans (h n k 𝔭).symm
  generalize (stretch Λ 𝔸).splitting = T at p
  have d : T.div = S.div := funext fun q => by
    have m 𝔭 : 𝔭 ∈ (placesAbove₂ (Rat.castHom (layer 0)) (some (ratPrimes q).1)).eraseNone ↔ (q.1 : 𝓞 (layer 0)) ∈ 𝔭.asIdeal := by simp [under_rat]
    rw [← T.sum_part _ m, p, S.sum_part _ m]
  obtain ⟨⟨⟩⟩ := T; obtain ⟨⟨⟩⟩ := S; congr

theorem exists_of_layers (Λ : ModelUltralimit 𝒰 L c L') (W : ∀ n, Wide τ (layer n) (L n)) (hc : ∀ n, c n = finrank ℚ (layer n) * (W n).unit) :
    ∃ 𝔸 : AllFields τ L', ∀ {K : Type} [Field K] [NumberField K] (i : K →+* Qbar), (𝔸.wide i).IsLimit Λ
      (fun n k => (W n).act fun j x y => Function.invFun (algebraMap (layer n) Qbar) (i (k j x y)))
      fun n u => (weight u : ℝ)⁻¹ • ∑ v ∈ fibre i n u, (weight v : ℝ) • (W n).div v := by
  classical
  let V {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) n (u : Spot K) := (weight u : ℝ)⁻¹ • ∑ v ∈ fibre i n u, (weight v : ℝ) • (W n).div v
  have r {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) :
      ∀ᶠ n in 𝒰, ∃ f : K →+* layer n, (∀ x, Function.invFun (algebraMap (layer n) Qbar) (i x) = f x) ∧ V i n = ((W n).restrict f).div := by
    filter_upwards [Λ.le_atTop (eventually_factors i)]
    rintro n ⟨f, rfl⟩
    refine ⟨f, fun _ => Function.leftInverse_invFun (RingHom.injective _) _, funext fun u => ?_⟩
    rw [Wide.restrict_div, show placesAbove₂ f u = fibre ((algebraMap _ Qbar).comp f) n u by ext; rw [mem_fibre, below_eq, mem_placesAbove₂]]
  choose w unit h using fun (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) => Wide.exists_lim (τ := τ) (u := (finrank ℚ K)⁻¹) (V := V i) Λ
    (fun n k => (W n).act fun j x y => Function.invFun (algebraMap (layer n) Qbar) (i (k j x y)))
    (fun n u x => by
      simp only [V, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply, Finset.sum_apply]
      exact mul_nonneg (by positivity) (sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) ((W n).div_nonneg v x)))
    (fun n u u' ne => by
      have e u : V i n u = (W n).divisor ((weight u : ℝ)⁻¹ • ∑ v ∈ fibre i n u, .single v (weight v)) := by simp [V]
      rw [e, e, ← Wide.divisor_inf, ← (W n).divisor.map_zero]; congr 1; ext v
      simp [Finsupp.single_apply]; split_ifs <;> simp_all <;> positivity)
    (by simp [finrank_pos])
    (fun u => tendsto_nhds_of_eventually_eq ((r i).mono fun n ⟨f, _, e⟩ => by
      have := (W n).unit_pos; have := finrank_pos (R := ℚ) (M := layer n)
      rw [e, Wide.divisorDegree_div, Wide.restrict_unit, hc]; field_simp))
    ((r i).mono fun n ⟨f, a, e⟩ => ⟨_, by simp only [a]; rfl, e⟩)
  refine ⟨⟨w _, unit _, fun i f => ((h _ i).restrict f).unique (h _ (i.comp f)) rfl fun n u => ?_⟩, h _⟩
  simp only [liftSize, Finsupp.linearCombination_single, one_smul, map_smul, map_sum, V, smul_inv_smul₀ (weight_cast_pos _).ne']
  rw [← sum_biUnion fun a _ b _ ne => disjoint_left.2 fun v m k => ne (((mem_fibre i).1 m).symm.trans ((mem_fibre i).1 k))]
  congr 2; ext; simp only [mem_biUnion, mem_fibre, exists_eq_right', mem_placesAbove₂, below_comp]

end AllFields
end Maass
