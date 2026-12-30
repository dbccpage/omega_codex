import Gln.GaussianModel.SteinbergForms.Crossing.Eigenform.FiniteTestFunction
import Gln.GaussianModel.Foundations.Existence.FlatBundles

noncomputable section
namespace SteinbergForms.Crossing
open Filter Topology MeasureTheory ComplexConjugate Finset
open Complex (I)

abbrev Level := Fin 4 × ℝ

def peak {X : Type*} (f : X → ℂ) (s : Level) : Set X := {x | s.2 < (I ^ s.1.1 * f x).re}

def levels : Filter Level := comap Prod.snd cocountable

theorem eventually_levels {p : Level → Prop} : (∀ᶠ s in levels, p s) ↔ ∀ k, ∀ᶠ t in cocountable, p (k, t) := by
  rw [levels, eventually_comap, ← eventually_all]; exact eventually_congr (.of_forall (by simp))

instance instNeBotRealMinFilterNhdsWithinOfNatIoiCocountable : (𝓝[>] (0 : ℝ) ⊓ cocountable).NeBot := (nhdsGT_basis 0).inf_neBot_iff.2 fun t p s m => by
  by_contra h
  exact p.not_ge (Cardinal.Real.Ioo_countable_iff.1 ((mem_cocountable.1 m).mono fun x a b => h ⟨x, a, b⟩))

def fine : Ultrafilter ℝ := .of (𝓝[>] 0 ⊓ cocountable)

theorem fine_le : fine ≤ 𝓝[>] (0 : ℝ) := (Ultrafilter.of_le _).trans inf_le_left

theorem eventually_fine {p : Level → Prop} (h : ∀ᶠ s in levels, p s) : ∀ᶠ δ : ℝ in fine, δ ∈ Set.Ioc 0 1 ∧ ∀ (l : ℕ) k, p (k, δ * (l + 1)) :=
  Eventually.and (fine_le (Ioc_mem_nhdsGT one_pos)) <| Eventually.filter_mono ((Ultrafilter.of_le _).trans inf_le_right) <|
    eventually_countable_forall.2 fun l => eventually_all.2 fun k =>
      mem_cocountable.2 ((mem_cocountable.1 (eventually_levels.1 h k)).preimage (mul_left_injective₀ l.cast_add_one_ne_zero))

variable {V V' X : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup V'] [NormedSpace ℂ V'] {v w : Level → V} {B C C' δ : ℝ}

def stairs (B : ℝ) (v : Level → V) (δ : ℝ) : V := ∑ k : Fin 4, ∑ l ∈ range ⌈B / δ⌉₊, (δ * conj (I ^ k.1)) • v (k, δ * (l + 1))

def layer (B : ℝ) (v : Level → V) : V := limUnder fine (stairs B v)

theorem layer_congr (h : v =ᶠ[levels] w) : layer B v = layer B w :=
  congrArg lim (map_congr ((eventually_fine h).mono fun δ e => by simp only [stairs, e.2]))

theorem tendsto_stairs [ProperSpace V] (B) (h : ∀ᶠ s in levels, ‖v s‖ ≤ C) : Tendsto (stairs B v) fine (𝓝 (layer B v)) := by
  obtain ⟨x, -, t⟩ := (isCompact_closedBall (0 : V) (4 * ((|B| + 1) * |C|))).ultrafilter_le_nhds' (fine.map (stairs B v)) <|
    (eventually_fine h).mono fun δ ⟨⟨p, o⟩, b⟩ => mem_closedBall_zero_iff.2 <| by
      refine (norm_sum_le_of_le _ fun k _ => norm_sum_le_of_le (n := fun _ => δ * |C|) _ fun l _ => ?_).trans ?_
      · grw [norm_smul, b, le_abs_self C]; simp [abs_of_pos p]
      simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc _ δ]
      gcongr
      grw [le_abs_self B, Nat.ceil_lt_add_one (by positivity), add_mul, div_mul_cancel₀ _ p.ne', o]; simp
  exact tendsto_nhds_limUnder ⟨x, t⟩

theorem map_layer [FiniteDimensional ℂ V] (L : V →ₗ[ℂ] V') (h : ∀ᶠ s in levels, ‖v s‖ ≤ C) : L (layer B v) = layer B fun s => L (v s) :=
  (((L.continuous_of_finiteDimensional.tendsto _).comp (tendsto_stairs B h)).congr fun δ => by simp [stairs]).limUnder_eq.symm

theorem abs_steps_le (p : 0 < δ) (x : ℝ) (N : ℕ) (b : x ≤ δ * (N + 1)) : |∑ l ∈ range N, (if δ * (l + 1) < x then δ else 0) - max x 0| ≤ δ := by
  induction N with
  | zero => simpa [abs_of_nonneg, p.le] using b
  | succ N ih =>
    obtain h | h := le_or_gt x (δ * (N + 1))
    · simpa [sum_range_succ, h.not_gt] using ih h
    rw [sum_ite_of_true fun l m => h.trans_le' (by gcongr; exact mem_range_succ_iff.1 m), max_eq_left (h.le.trans' (by positivity)), abs_le]
    simp at b ⊢; constructor <;> linarith

theorem norm_stairs_sub_le {f : X → ℂ} (p : 0 < δ) {x} (b : ‖f x‖ ≤ B) : ‖stairs B (fun s => (peak f s).indicator 1 x) δ - f x‖ ≤ 4 * δ := by
  have e : f x = ∑ k : Fin 4, conj (I ^ k.1) * (max (I ^ k.1 * f x).re 0 : ℝ) := by
    apply Complex.ext <;> simp [Fin.sum_univ_four, pow_succ] <;> grind
  rw [stairs]; conv_lhs => arg 1; arg 2; rw [e]
  rw [← sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun _ => δ) _ fun k _ => ?_).trans (by simp)
  refine le_of_eq_of_le ?_ (abs_steps_le p (I ^ k.1 * f x).re ⌈B / δ⌉₊ (by
    grw [← Nat.le_ceil, mul_add, mul_div_cancel₀ _ p.ne', Complex.re_le_norm]; simp; linarith))
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← one_mul ‖Complex.ofReal _‖, ← show ‖conj (I ^ k.1)‖ = 1 by simp, ← norm_mul, Complex.ofReal_sub, mul_sub,
    Complex.ofReal_sum, mul_sum]
  congr! 3 with l
  simp only [Set.indicator_apply, peak, Set.mem_ofPred_eq, map_pow, norm_pow, Complex.norm_conj, Complex.norm_I, one_pow]
  split_ifs <;> simp [mul_comm]

theorem measurableSet_peak [MeasurableSpace X] {f : X → ℂ} (m : Measurable f) (s) : MeasurableSet (peak f s) := measurableSet_lt (by fun_prop) (by fun_prop)

theorem dot_layer [FiniteDimensional ℂ V] [MeasurableSpace X] {μ : Measure X} {e f g : X → ℂ} (dot : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (c : Continuous fun p : V × V => dot p.1 p.2)
    (int : Integrable e μ) (mf : Measurable f) (mg : Measurable g) (bf : ∀ x, ‖f x‖ ≤ B) (bg : ∀ x, ‖g x‖ ≤ B) {p : Level → Prop} (good : ∀ᶠ s in levels, p s)
    (bv : ∀ s, p s → ‖v s‖ ≤ C) (bw : ∀ s, p s → ‖w s‖ ≤ C') (h : ∀ s t, p s → p t → dot (v s) (w t) = ∫ x in peak f s ∩ peak g t, e x ∂μ) :
    dot (layer B v) (layer B w) = ∫ x, e x * (conj (f x) * g x) ∂μ := by
  let S (f : X → ℂ) (δ x) : ℂ := stairs B (fun s => (peak f s).indicator 1 x) δ
  have m {f} (m : Measurable f) δ : Measurable (S f δ) := Finset.measurable_sum _ fun _ _ => Finset.measurable_sum _ fun _ _ =>
    (measurable_one.indicator (measurableSet_peak m _)).const_mul _
  have b {f x δ} (b : ‖f x‖ ≤ B) (h : δ ∈ Set.Ioc 0 1) : ‖S f δ x‖ ≤ |B| + 4 := by
    linarith [norm_le_insert' (S f δ x) (f x), norm_stairs_sub_le h.1 b, h.2, le_abs_self B]
  refine tendsto_nhds_unique_of_eventuallyEq ((c.tendsto (_, _)).comp ((tendsto_stairs B (good.mono bv)).prodMk_nhds (tendsto_stairs B (good.mono bw))))
    (g := fun δ => ∫ x, e x * (conj (S f δ x) * S g δ x) ∂μ) (Tendsto.mono_left ?_ fine_le) ((eventually_fine good).mono fun δ k => ?_)
  · have t {f x} (b : ‖f x‖ ≤ B) : Tendsto (S f · x) (𝓝[>] 0) (𝓝 (f x)) := tendsto_sub_nhds_zero_iff.1 <| squeeze_zero_norm'
      (eventually_mem_nhdsWithin.mono fun δ h => norm_stairs_sub_le h b) (((continuous_const_mul 4).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun δ => int.1.mul ((Complex.continuous_conj.measurable.comp (m mf δ)).mul (m mg δ)).aestronglyMeasurable)
      (eventually_of_mem (Ioc_mem_nhdsGT one_pos) fun δ h => .of_forall fun x => ?_) (int.norm.mul_const ((|B| + 4) * (|B| + 4)))
      (.of_forall fun x => ((t (bf x)).star.mul (t (bg x))).const_mul _)
    grw [norm_mul, norm_mul, Complex.norm_conj, b (bf x) h, b (bg x) h]
  have ms s t := (measurableSet_peak mf s).inter (measurableSet_peak mg t)
  have i s t (c : ℂ) := (int.indicator (ms s t)).const_mul c
  simp only [Function.comp_apply, S, stairs, ← sum_product', map_sum, map_smulₛₗ, LinearMap.sum_apply, LinearMap.smul_apply, h _ _ (k.2 ..) (k.2 ..),
    ← integral_indicator (ms _ _), smul_eq_mul, mul_sum, ← mul_assoc, ← integral_const_mul]
  simp only [← integral_finsetSum _ fun _ _ => i ..]
  simp only [sum_mul, sum_product (univ ×ˢ _)]
  congr! 4 with x s _ t
  classical
  simp only [Set.indicator_apply, Set.mem_inter_iff]
  split_ifs <;> simp_all; ring

open IsLattice
variable [Datum] {N : ℕ} {a : GaussianFoundations.Ideles.Place F → ℂ} {φ : (Full D)ˣ → ℂ} {h h' : (Full D)ˣ}

def overlap (φ : (Full D)ˣ → ℂ) (h h' : (Full D)ˣ) (s t : Level) (u : LeafGroup) : ℝ :=
  (prob (NormOneGroup.of (B := D) FullAdeleRing)).real {x | x.1 * h ∈ peak φ s ∧ x.1 * (h' * (Function.surjInv Full.isOpenQuotientMap_toGc.surjective u).1) ∈ peak φ t}

set_option maxHeartbeats 600000 in
theorem Smoothing.dot_layer {ι : Type} [Fintype ι] (e : Smoothing N φ) (f : IsForm a φ) (dot : (ι → ℂ) →ₗ⋆[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ) {v w : Level → ι → ℂ} {κ : ℂ}
    (b : ∀ x : NormOneGroup D FullAdeleRing, ‖φ (x * h)‖ ≤ B) (b' : ∀ x : NormOneGroup D FullAdeleRing, ‖φ (x * h')‖ ≤ B) {p : Level → Prop} (good : ∀ᶠ s in levels, p s)
    (bv : ∀ s, p s → ‖v s‖ ≤ C) (bw : ∀ s, p s → ‖w s‖ ≤ C') (eq : ∀ s t, p s → p t → dot (v s) (w t) = κ * ∫ u, e.e u * overlap φ h h' s t u) :
    dot (layer B v) (layer B w) = κ * e.gram h h' := by
  classical
  have c := f.continuous
  let F (z : LeafGroup × NormOneGroup D FullAdeleRing) := φ (z.2 * h)
  let H (z : LeafGroup × NormOneGroup D FullAdeleRing) := φ (z.2 * (h' * (Function.surjInv Full.isOpenQuotientMap_toGc.surjective z.1).1))
  have mF : Measurable F := Continuous.measurable (by fun_prop)
  have mH : Measurable H := Continuous.measurable <| (Full.isOpenQuotientMap_toGc.prodMap .id).continuous_comp_iff.1 <|
    Continuous.congr (f := fun z => φ (z.2 * (h' * z.1))) (by fun_prop) fun z => by
      simpa [H, mul_assoc] using (f.unseen (x := z.1⁻¹ * Function.surjInv Full.isOpenQuotientMap_toGc.surjective (Full.toGc z.1))
        (by simp [Function.surjInv_eq]) (z.2 * (h' * z.1))).symm
  have int : Integrable (fun z : LeafGroup × _ => κ * e.e z.1) (volume.prod (prob (NormOneGroup.of (B := D) FullAdeleRing))) := (e.integrable.ofReal.const_mul κ).comp_fst _
  rw [Crossing.dot_layer dot _ int mF mH (b ·.2) (fun z => by simpa [H, mul_assoc] using b' (z.2 * G.conj h' (Function.surjInv Full.isOpenQuotientMap_toGc.surjective z.1))) good bv bw]
  · rw [integral_prod]
    · simp only [integral_const_mul, mul_assoc]; rfl
    exact int.mul_bdd (c := |B| * B) ((Complex.continuous_conj.measurable.comp mF).mul mH).aestronglyMeasurable (.of_forall fun z => norm_mul_le_of_le (by simpa using (b z.2).trans (le_abs_self B))
      (by simpa [H, mul_assoc] using b' (z.2 * G.conj h' (Function.surjInv Full.isOpenQuotientMap_toGc.surjective z.1))))
  · intro s t x y
    have m := (measurableSet_peak mF s).inter (measurableSet_peak mH t)
    rw [eq s t x y, ← integral_indicator m, integral_prod _ (int.indicator m), ← integral_complex_ofReal, ← integral_const_mul]
    congr with u
    exact .trans (by rw [Complex.real_smul, Complex.ofReal_mul, ← mul_assoc, mul_comm]; rfl) (integral_indicator_const (κ * e.e u) (measurable_prodMk_left (x := u) m)).symm
  · refine Continuous.congr (f := fun z => ∑ j, z.2 j * ∑ i, conj (z.1 i) * dot (Pi.single i 1) (Pi.single j 1)) (by fun_prop) fun z => ?_
    conv_rhs => rw [pi_eq_sum_univ' z.1, pi_eq_sum_univ' z.2]
    simp

end SteinbergForms.Crossing
