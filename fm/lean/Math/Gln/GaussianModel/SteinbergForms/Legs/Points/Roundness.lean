import Gln.GaussianModel.SteinbergForms.Legs.Points.CommonSize

noncomputable section
namespace SteinbergForms.CM
open NumberField Abelian Theta Matrix Filter
open scoped Classical

theorem size_positive {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} (y : Polarised A) : 0 < y.size :=
  have := y.lattice
  mul_pos (Torus.vol_pos y.posDef) (Finset.prod_pos fun i _ => y.weight_pos i)

variable [Datum] {s : Set Col} {B : GL (Fin n) Qbar}

theorem mulMat_one_apply (d k l) : mulMat s d 1 k l = if k.1 = l.1 then Abelian.flip s k.1 (d k.1.1 k.2 l.2) else 0 := by
  obtain ⟨⟨w, j⟩, i⟩ := k
  obtain ⟨⟨w', j'⟩, i'⟩ := l
  obtain rfl | a := eq_or_ne w' w
  · obtain rfl | b := eq_or_ne j' j
    · simp [mulMat, mulMatOf]
    · simp [mulMat, mulMatOf, b, b.symm]
  · simp [mulMat, mulMatOf, a, a.symm]

theorem mulMat_comm_axes (h : s = ∅ ∨ B = 1) (d) : mulMat s d 1 * (axes B).map toC = (axes B).map toC * mulMat s d 1 := by
  obtain rfl | rfl := h
  swap; simp
  ext k l
  rw [mul_apply, mul_apply, Fintype.sum_eq_single (k.1, l.2), Fintype.sum_eq_single (l.1, k.2)]
  · by_cases e : k.1.1 = l.1.1 <;> simp [mulMat_one_apply, axes, e, mul_comm]
  · rintro ⟨c, i⟩ e
    obtain rfl | a := eq_or_ne c l.1
    · simp [axes, show k.2 ≠ i by grind]
    · simp [mulMat_one_apply, a]
  · rintro ⟨c, i⟩ e
    obtain rfl | a := eq_or_ne k.1 c
    · simp [axes, show i ≠ l.2 by grind]
    · simp [mulMat_one_apply, a]

theorem mulMat_mem_axes (h : s = ∅ ∨ B = 1) (d) {g} {S : Set Col} : ∀ z ∈ (polarised s g B).axes (Prod.fst ⁻¹' S),
    mulMat s d 1 *ᵥ z ∈ (polarised s g B).axes (Prod.fst ⁻¹' S) := by
  suffices (polarised s g B).axes (Prod.fst ⁻¹' S) ≤ .comap (mulMat s d 1).mulVecLin ((polarised s g B).axes (Prod.fst ⁻¹' S)) from fun _ m => this m
  exact Submodule.span_le.2 <| Set.image_subset_iff.2 fun l m => by
    have : mulMat s d 1 *ᵥ ((axes B).map toC).col l = ∑ k, mulMat s d 1 k l • ((axes B).map toC).col k :=
      funext fun i => congr($(mulMat_comm_axes h d) i l).trans (by simp [mul_apply, mul_comm])
    refine Set.mem_of_eq_of_mem (s := ((polarised s g B).axes (Prod.fst ⁻¹' S) : Set _)) this (sum_mem fun k _ => ?_)
    by_cases e : k.1 = l.1
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, show k.1 ∈ S from e ▸ m, rfl⟩)
    · simp [mulMat_one_apply, e]

theorem eventually_polar_le (d : Mats) : ∀ᶠ C : ℝ in atTop, ∀ s g, Holo s g → ∀ z,
    (herm (polar s g) (mulMat s d 1 *ᵥ z) (mulMat s d 1 *ᵥ z)).re ≤ C * (herm (polar s g) z z).re := by
  filter_upwards [eventually_all.2 fun w => eventually_ge_atTop (∑ i, ∑ k, ‖d w i k‖ ^ 2)] with C l s g h z
  obtain ⟨a, rfl⟩ := (coords s).surjective z
  rw [mulMat_mulVec (holo_one s), herm_polar_self h, herm_polar_self h, Complex.ofReal_re, Complex.ofReal_re, mul_one, mul_assoc, Finset.mul_sum]
  generalize a * g = x
  refine Finset.sum_le_sum fun c _ => ?_
  grw [← l c.1, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => .trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq ..)
  gcongr
  rw [Pi.mul_apply, mul_apply]
  exact norm_sum_le_of_le _ fun _ _ => norm_mul_le ..

theorem exists_round : ∃ C, ∀ {s g B}, s = ∅ ∨ B = 1 → g ∈ fits s → ∀ t, ((polarised s g B).scale t).Round C := by
  have := (point ∅).finite
  let b := Module.finBasis ℚ D
  choose N o order using fun i => exists_smul_mul_lattice (b i)
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_all.2 fun i => eventually_polar_le (mats (N i • b i)), eventually_all.2 fun s => eventually_ge_atTop (polarised s 1 1).size,
    eventually_all.2 fun s => eventually_ge_atTop (1 / (polarised s 1 1).size)] with C bound hi lo s g B h f t
  refine ⟨(size_eq f B t).trans_le (hi s), (div_le_iff₀ (size_positive _)).1 (size_eq f B t ▸ lo s), ?_⟩
  obtain ⟨S, l, r, le, e⟩ : ∃ (S : Set Col) (l r : ℝ), l ≤ r ∧ ∀ k, (polarised s g B).weight k = if k.1 ∈ S then l else r := by
    obtain l | l := le_total (modulus g)⁻¹ 1
    exacts [⟨{column}, _, _, l, by simp⟩, ⟨{column}ᶜ, _, _, l, fun k => by by_cases e : k.1 = column <;> simp [e]⟩]
  refine ⟨Prod.fst ⁻¹' S, l / t.exp, r / t.exp, by gcongr, fun k (m : k.1 ∈ S) => by rw [Polarised.scale_weight, e]; simp [m],
    fun k (m : k.1 ∉ S) => by rw [Polarised.scale_weight, e]; simp [m], fun a m z => Submodule.eq_top_iff'.2 fun x => ?_⟩
  rw [← div_mul_cancel₀ x z, ← b.sum_repr (x / a), Finset.sum_mul]
  refine sum_mem fun i _ => ?_
  rw [smul_mul_assoc]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := ℚ)).2 (o i))).1 (Submodule.subset_span ?_))
  rw [Nat.cast_smul_eq_nsmul, ← smul_mul_assoc]
  refine ⟨order i g a m, mulMat s (mats (N i • b i)) 1, by rw [emb_point, emb_point, mulMat_mulVec (holo_one s), mul_one, map_mul mats], mulMat_mem_axes (g := g) h _, fun z => ?_⟩
  have (H : Matrix Ix Ix ℂ) (z) : (herm (t.exp • H) z z).re = t.exp * (herm H z z).re := by rw [herm, smul_mulVec, dotProduct_smul, Complex.smul_re]; rfl
  rw [Polarised.scale_pol, this, this, pol_of_fits f, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bound i s _ (holo_of_fits f) z) t.exp_pos.le

end SteinbergForms.CM
