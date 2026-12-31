import Gln.GaussianModel.QuaternionForms.Spectral.SpectralParts.TensorPowers
import Gln.GaussianModel.QuaternionForms.Spectral.Potential.Results

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Parts
open scoped ENNReal

variable {E E' R R' : Type} [VField E] [VField E'] [NRing R] [NRing R'] {a b : R} {s c : ℝ}

namespace Parts
open ScalarPolynomialRing
variable {ρ : Act R (𝒪 E)} {ϖ : 𝒪 E} (f : ∀ g : 𝔖, g • ϖ = ϖ) (w : Within s s (ϖ : E))
include f w

theorem exists_len_scalar (p : a ⫫ ρ) (q : b ⫫ ρ) : ∃ ν : Measure (Pt (ScalarPolynomialRing Unit R)), ρ.measure = ν.map (Pt.comap C) ∧
    (∀ᵐ x : Pt _ ∂ν, Within s s (x (X ()))) ∧ len ((ρ.pad a + ϖ * ρ b : 𝒪 E) : E) = ∫⁻ x, x.len (C a + X () * C b) ∂ν := by
  have F {α : Type} [MulAction 𝔖 α] [Nominal α] (x : α) : ϖ ⫫ x := .of_fixed f
  obtain ⟨τ, P, o, e, x⟩ := ScalarPolynomialRing.exists_act (z := (a, b)) ρ (fun _ : Unit => ρ 1 * ϖ) (by simp [← mul_assoc]) (by simp)
    (fun _ _ _ _ => .mul_right (by simp [commute_iff_eq]) (F _).symm.comm) (by apart) (pi_apart.2 fun _ => mul_apart (by apart) (F _))
  have h (a) (p : a ⫫ (τ, ρ)) : ρ a = τ (C a) := (e.apply_hom (apart_prod.1 p).1 (apart_prod.1 p).2).symm
  obtain ⟨P, Q⟩ := apart_prod.1 P
  refine ⟨τ.measure, Act.measure_eq_map h, Eventually.mono Measure.support_mem_ae_of_regular fun y m => within_iff_rks.2 ⟨?_, ?_⟩, ?_⟩
  · exact (Act.v_le_of_support m X_apart).trans' (x () ▸ w.le.trans (v_le_mul_left (ρ 1).v_nonneg _))
  · refine Act.rks_of_support m X_apart ?_
    have := one_sub_rks_pad (ρ := τ) (a := X ()) (EReal.coe_nonneg.1 (ϖ.v_nonneg.trans w.v_le))
    rwa [x, o, 𝒪.coe_mul, w.rks_mul_right, sub_self, rks_idem Act.coe_unit_mul le_rfl, sub_self, sub_eq_zero, eq_comm] at this
  · rw [← Act.len_pad (by apart)]
    simp only [Act.pad, map_add, map_mul, o, x, ← h a (by apart), ← h b (by apart), ← (F (ρ 1)).comm.eq, mul_assoc, Act.unit_mul_apply, add_right_comm]

theorem len_wedge {k : Type} [OpField k] {c : k →ᵣ R} {γ} (g : IsGeneric c {a} γ) (p : a ⫫ ρ) (q : γ ⫫ ρ) :
    len ((ρ.pad a + ϖ * ρ (c γ) : 𝒪 E) : E) = ∫⁻ x, .ofReal (x.lenTo s a) ∂ρ.measure := by
  obtain ⟨ν, e, W, l⟩ := exists_len_scalar f w p (c.apart q)
  rw [l, e, lintegral_map (by fun_prop) (by fun_prop)]
  refine lintegral_congr_ae (W.mono fun x W => ?_)
  have r := ((g.map C).of_hull (B := {C a, X ()}) (pair_subset (subset_swapHull (by simp)) (scalar_mem_swapHull (by simp)))).isRow_point x.hom
  simpa only [Pt.len_hom, Pt.lenTo_hom, Pt.lenTo_comap, NHom.comp_apply] using (r.len_le_lenTo W).antisymm (r.lenTo_le_len W.le)

end Parts

namespace Act
variable (ρ : Act R R')

instance regular_measureAt (y : Pt R') : (ρ.measureAt y).Regular := regular_measure _
instance finite_measureAt (y : Pt R') : IsFiniteMeasure (ρ.measureAt y) := finite_measure _
instance probability_measureAt [ρ.Unital] (y : Pt R') : IsProbabilityMeasure (ρ.measureAt y) := probability_measure _
theorem measureAt_univ (y : Pt R') : ρ.measureAt y univ = .ofReal ‖y (ρ 1)‖ := measure_univ _

theorem lintegral_len_measureAt (p : a ⫫ ρ) (y : Pt R') : ∫⁻ x, x.len a ∂ρ.measureAt y = y.len (ρ.pad a) := by
  rw [measureAt, ← len_pad (by apart)]; simp

variable [HasConst R]

theorem measureAt_of_rks {x : Pt R'} {y : R' →ᵣ 𝒪 E} (e : ∀ s a, rks s (x a) = rks s (y a : E)) : ρ.measureAt x = (y.toAct.comp ρ).measure :=
  (measure_eq_of_rks (z := ()) (ρ := y.toAct.comp ρ) zero_le_one (by simp [e])).trans (by simp)

theorem measureAt_pt (y : R' →ᵣ 𝒪 E) : ρ.measureAt y.pt = (y.toAct.comp ρ).measure := ρ.measureAt_of_rks (by simp)

theorem measureAt_comap {A : Type} [NRing A] (φ : R' →ᵣ A) (y : Pt A) : ρ.measureAt (y.comap φ) = (φ.toAct.comp ρ).measureAt y :=
  ρ.measureAt_of_rks (y := y.hom.comp φ) (by simp)

theorem measureAt_scale (p : 0 < c) (y : Pt R') : ρ.measureAt (y.scale c) = (ρ.measureAt y).map (Pt.scale c) :=
  (measure_eq_of_rks_scale (z := ()) (ρ := y.hom.toAct.comp ρ) zero_le_one p (by simp [Pt.rks_scale p])).trans (by simp [measureAt])

theorem isKernel_measureAt : IsKernel ρ.measureAt := by
  refine Pt.isKernel_min inferInstance ⟨1, fun y => (ρ.measureAt_univ y).trans_le (ENNReal.ofReal_le_one.2 (GaussianFoundations.Laurent.rank_le_one _))⟩ fun a s _ => ?_
  choose b B P using fun n => exists_isPow a n ρ
  have M (n : ℕ) : Baire fun y : Pt R' => ENNReal.ofReal (y.lenTo (n * s) (ρ.pad (b n)) / n) :=
    (ENNReal.continuous_ofReal.comp (by fun_prop)).baire
  let _ := baire (Pt R')
  refine ENNReal.measurable_of_tendsto M (tendsto_pi_nhds.2 fun y => ?_)
  simpa [measureAt, lintegral_min_ne_top] using ENNReal.tendsto_ofReal (tendsto_lenTo_pow (ρ := y.hom.toAct.comp ρ) B (fun n => by have := P n; apart) s)

theorem measure_comp (τ : Act R' (𝒪 E)) (p : ρ ⫫ τ) : (τ.comp ρ).measure = mix τ.measure ρ.measureAt := by
  refine Pt.measure_ext_lenTo fun a s o => ?_
  obtain ⟨g, A⟩ := exists_apart_copy a (ρ, τ)
  simp_rw [← Pt.lenTo_smul (a := a) _ g]
  generalize g • a = a at A
  obtain ⟨k, _, c, S⟩ := HasConst.out (R := R)
  obtain ⟨γ, G, B⟩ := S.exists_generic_apart (z := (ρ, τ)) (finite_singleton a) (by simpa using A)
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (apart_prod.1 A) (apart_prod.1 B)
  obtain ⟨E', _, -, j, ϖ, f, w, -⟩ := exists_scalars E
  have F (g : 𝔖) : g • 𝒪.mk _ (le_v_of_le (w s).le o) = .mk _ (le_v_of_le (w s).le o) := 𝒪.ext (f s g)
  obtain ⟨ν, e, W, l⟩ := exists_len_scalar (ρ := j.int.toAct.comp τ) (a := ρ.pad a) (b := ρ (c γ)) F (w s) (by apart) (by apart)
  have M : Baire fun x : Pt R => ENNReal.ofReal (x.lenTo s a) := (ENNReal.continuous_ofReal.comp (by fun_prop)).baire
  rw [ρ.isKernel_measureAt.lintegral_mix _ M, ← measure_int_comp j, ← len_wedge F (w s) G (by apart) (by apart), ← measure_int_comp j τ, e,
    lintegral_map (ρ.isKernel_measureAt.baire_lintegral M).borel (by fun_prop)]
  refine Eq.trans (by simp only [pad_comp, comp_apply]) (l.trans (lintegral_congr_ae (W.mono fun x W => ?_)))
  dsimp only
  rw [measureAt_comap, measureAt, ← len_wedge (ϖ := x.hom (.X ())) (by simp [← map_smul]) W G (by apart) (by apart), ← Pt.len_hom]
  simp

theorem isPot_lintegral {K : Set (Pt R)} {K' : Set (Pt R')} {u} (h : IsPot K u) (k : Pt.Anchored K) (l : IsClosed K')
    (m : ∀ y ∈ K', ∀ᵐ x ∂ρ.measureAt y, x ∈ K) : IsPot K' fun y => ∫⁻ x, u x ∂ρ.measureAt y := .of_add fun ε p => by
  obtain ⟨a, -, i, e⟩ := h.exists_seq k subset_rfl p
  choose g P using fun n => exists_apart_copy (a n) ρ
  have L (n) (y : Pt R') : y.len (ρ.pad (g n • a n)) = ∫⁻ x, x.len (a n) ∂ρ.measureAt y := by simp [← ρ.lintegral_len_measureAt (P n)]
  have M (y) (o : y ∈ K') : ∀ᵐ x ∂ρ.measureAt y, Monotone fun n => x.len (a n) :=
    (m y o).mono fun x o => monotone_nat_of_le_succ fun n => let ⟨_, _, h⟩ := i n; le_self_add.trans (h x o)
  refine ((IsPot.iSup l (fun n => .len (ρ.pad (g n • a n))) fun y o _ _ q => ?_).add (IsContinuousPotential.lenTo ε (ρ 1)).isPot).congr fun y o => ?_
  · simpa only [L] using lintegral_mono_ae ((M y o).mono fun _ h => h q)
  · simp only [L]
    rw [← lintegral_iSup' (by fun_prop) (M y o), lintegral_congr_ae ((m y o).mono e), lintegral_add_right _ measurable_const, lintegral_const,
      measureAt_univ, add_assoc, ← ENNReal.ofReal_mul p.le, ← ENNReal.ofReal_add (by positivity) (by simp), ← Pt.lenTo_hom,
      lenTo_of_regular v_one.ge (by simp [← 𝒪.coe_mul, ← map_mul]) p.le, ← mul_add, add_sub_cancel, mul_one]

end Act
end QuaternionForms
