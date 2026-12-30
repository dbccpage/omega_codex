import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.BezoutForPieces
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Topology Finset MeasureTheory
open ValuedField hiding move
open Congruence.Rows (integrable_marked)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ Λ' : Levels W} {A : F.Pt → F.K.Sub Unit} {σ : ℝ}
  (law : ∀ {φ : Lattices.Lat → ℝ}, Measurable φ → Bdd φ → (F.w fun z => φ (F.plane z)) = ∫ l, φ l)

variable (A) in
def SameExponents : Prop := ∀ Θ > 0, ∀ δ > 0, ∀ᶠ m : ℕ in atTop, ∀ᶠ R in atTop, ∀ Y ≤ ball 0, ∀ φ : Lattices.Lat → ℝ, Measurable φ → (∀ l, |φ l| ≤ 1) →
  |∫ g, φ g * ((∑ j ∈ range m, len Y (ball Θ ⊔ sub (A (collisionPt F g j)))) / m) ∂boxLaw 0 R 1 - F.w fun z => φ (F.plane z) * len Y (ball Θ ⊔ sub (A z))| ≤ δ

include law

theorem IsKernel.w_mul (k : IsKernel A) {v} (u : UniformContinuous v) (bv : Bdd v) {φ : Lattices.Lat → ℝ} (m : Measurable φ) (b : Bdd φ) :
    (F.w fun z => φ (F.plane z) * v (A z)) = ∫ l, φ l * meanAt A v (basis l) := by
  have c := k.continuous_meanAt u bv
  obtain ⟨C, p, h⟩ := bv.exists_pos
  have h' (g) : |meanAt A v g| ≤ C := Weight.abs_le_const _ fun _ => Weight.abs_le_const _ fun _ => h _
  have bm : Bdd (meanAt A v) := ⟨C, h'⟩
  have int (f : Lattices.Lat → ℝ) (m : Measurable f) (b : Bdd f) : Integrable f := .of_bound m.aestronglyMeasurable _ (.of_forall b.choose_spec)
  refine eq_of_forall_dist_le fun η e => ?_
  obtain ⟨ψ, near, -⟩ := (int φ m b).exists_boundedContinuous_integral_sub_le (ε := η / 2 / C) (by positivity)
  have bψ : Bdd ψ := ⟨_, ψ.norm_coe_le_norm⟩
  have mψ := ψ.continuous.measurable
  have := lattice_eq_integral (F := F) (Φ := fun l => ψ (limUnder F.𝒰 l) * F.slope fun y => F.slope fun x => v (A (F.point l y x)))
    (Ψ := fun g => ψ g * meanAt A v g) (by fun_prop) (by fun_prop) (by fun_prop) fun l g t => by
      rw [k.meanAt_eq bv t, Tendsto.limUnder_eq (by simpa [Function.comp_def] using (QuotientGroup.continuous_mk (N := Γ) |>.tendsto g).comp t)]
  simp only [mk_basis] at this
  replace this : (F.w fun z => ψ (F.plane z) * v (A z)) = _ := .trans (by simp only [F.w_apply, Grid.plane_point, Weight.const_mul]) this
  rw [le_div_iff₀ p] at near
  grw [dist_triangle _ (F.w fun z => ψ (F.plane z) * v (A z)), ← add_halves η, ← near]
  gcongr
  · simp only [Real.dist_eq, Real.norm_eq_abs, ← law (φ := fun l => |φ l - ψ l|) (by fun_prop) (by fun_prop), ← Weight.mul_const]
    exact (Weight.abs_sub_le _).trans (Weight.mono _ fun z => by grw [← sub_mul, abs_mul, h])
  · rw [this, dist_eq_norm, ← integral_sub (int _ (by fun_prop) (by fun_prop)) (int _ (by fun_prop) (by fun_prop)), ← integral_mul_const]
    exact norm_integral_le_of_norm_le (int (fun l => |φ l - ψ l| * C) (by fun_prop) (by fun_prop))
      (.of_forall fun l => by grw [Real.norm_eq_abs, ← sub_mul, abs_mul, h', abs_sub_comm]; rfl)

theorem sameExponents (k : IsKernel A) (o : ∀ z, On Λ.sitesᶜ (A z)) (o' : ∀ z, On Λ'.sitesᶜ (A z)) {S : Set Site} (c : S.Countable) (s : ∀ z, On S (A z))
    (r : ∀ z, rk (A z) = 1 - σ) (long : LongRows Λ' A σ) (mixed : Mixed Λ A σ) : SameExponents A := by
  intro Θ z δ d
  filter_upwards [exponents_off k o o' r long mixed z (half_pos d)] with m h
  filter_upwards [h, Congruence.Rows.eventually_lattice (ε := δ / 2 / |Θ|) (by positivity)] with R h lattice Y le φ mφ bφ
  obtain ⟨X, hX⟩ := exists_image Y
  obtain ⟨g, T, fix, -, -, t, x⟩ := exists_perm_fresh (c.mono (Set.sdiff_subset (t := Λ.sites ∪ Λ'.sites))) ((countable_levels Λ).union (countable_levels Λ')) X
  have e (z) : len Y (ball Θ ⊔ sub (A z)) = len (ValuedField.move g Y) (modulo Θ (A z)) := by
    rw [← len_move g]; simp [On.fixed (show On (S \ (Λ.sites ∪ Λ'.sites)) (A z) by sites) fix]
  have y : ValuedField.move g Y = (sub (perm g X)).relImage (ball 0) := by simp [← hX]
  replace le := move_le_ball (g := g).2 le
  replace h := h _ le (by rw [y]; sites) (by rw [y]; sites)
  simp only [e]
  generalize ValuedField.move g Y = Y at le h
  have u := (LipschitzWith.of_dist_le' (K := Θ) (f := fun B => len Y (modulo Θ B)) (abs_len_modulo z.le le)).uniformContinuous
  have b := bdd_len_modulo (Θ := Θ) le
  have : Bdd φ := ⟨1, bφ⟩
  have cm := k.continuous_meanLen z le
  have bm (g) : |meanLen A Θ Y g| ≤ |Θ| := (abs_of_nonneg (meanLen_mem le g).1).trans_le (meanLen_mem le g).2
  have : Bdd (meanLen A Θ Y) := ⟨_, bm⟩
  have cv (j) : Measurable fun g => len Y (modulo Θ (A (collisionPt F g j))) := (u.continuous.comp (k.continuous fun _ => (_, _))).measurable
  have bv (j) : Bdd fun g => len Y (modulo Θ (A (collisionPt F g j))) := b.comp _
  grw [k.w_mul law u b mφ ‹_›, abs_sub_le _ (∫ g, φ g * meanLen A Θ Y (basis g) ∂boxLaw 0 R 1), ← add_halves δ]
  gcongr
  · exact Congruence.Rows.Small.abs_integral_sub (h.of_le (fun _ => abs_nonneg _) fun g => by grw [← mul_sub, abs_mul, bφ, one_mul])
  · exact (lattice (fun l => φ l * meanLen A Θ Y (basis l)) |Θ| (by fun_prop) fun l => by grw [abs_mul, bφ, bm, one_mul]).trans_eq (by field_simp)

end RankTwoForms.Integers.Dense
