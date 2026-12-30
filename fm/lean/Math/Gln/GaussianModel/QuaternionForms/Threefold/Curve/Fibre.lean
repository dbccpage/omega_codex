import Gln.GaussianModel.QuaternionForms.Threefold.Curve.Pushforward

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff Quaternion RightActions
set_option linter.unusedSectionVars false
open Grad

variable {X X' X'' κ κ' : Type} [Fintype κ] [Fintype κ'] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] [SigmaCompactSpace X]
  {H : Set (X → ℝ≥0∞)} [Boxed H] {U K : Set X} [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] [T2Space X'] [SigmaCompactSpace X']
  {H' : Set (X' → ℝ≥0∞)} [Boxed H'] {U' : Set X'} [TopologicalSpace X''] [MeasurableSpace X''] [BorelSpace X''] [T2Space X''] [SigmaCompactSpace X'']
  {H'' : Set (X'' → ℝ≥0∞)} [Boxed H''] {U'' : Set X''} {Y : Cut H U} {Y' : Cut H' U'} {W : Cut H'' U''} {φ ψ f g w : X → ℝ} {r : ℝ}

variable {π : X'' → X} {π' : X'' → X'} {η : X → ℝ} {η' : X' → ℝ} (e : W.IsFibreProduct Y Y' π π' η η') (G : Y.Gradient) (G' : Y'.Gradient)
  (G'' : W.Gradient)
include e

namespace Grad

theorem measurable_fibre : Measurable fun y => (π y, π' y) := e.pulls.1.measurable.prodMk e.pulls'.1.measurable

variable {K' : Set X'} (k : IsCompact K) (k' : IsCompact K') (s : K ⊆ U) (s' : K' ⊆ U') {F F' : X'' → ℝ} {f' g' : X' → ℝ} {μ : Measure X''} {M : X'' → ℍ}
include k k' s s'

omit e in
theorem pushes_fibre (q : Measurable fun y => (π y, π' y)) (D : Dens μ ((fun y => (π y, π' y)) ⁻¹' K ×ˢ K') (W.Ω · F F') M) (B : ℍ →L[ℝ] ℍ →L[ℝ] ℍ)
    {L L' p p'} (d : Dens G.μ K L p) (d' : Dens G'.μ K' L' p')
    (h : ∀ {φ φ'}, TestOn φ U → TestOn φ' U' → tsupport φ ⊆ K → tsupport φ' ⊆ K' → W.Ω (φ ∘ π * φ' ∘ π') F F' = B (L φ) (L' φ')) :
    Pushes (fun y => (π y, π' y)) μ (G.μ.prod G'.μ) (K ×ˢ K') M fun z => B (p z.1) (p' z.2) := by
  refine .of_generate generateFrom_prod isPiSystem_prod ⟨_, .univ, _, .univ, univ_prod_univ⟩ q (k.measurableSet.prod k'.measurableSet) D.integrable ?_ ?_
  · rw [IntegrableOn, ← Measure.prod_restrict]
    exact Integrable.op_fst_snd B.continuous₂ ⟨_, B.le_opNorm₂⟩ d.integrable d'.integrable
  rintro _ ⟨A, m, A', m', rfl⟩
  replace m := MeasurableSet.inter m k.measurableSet
  replace m' := MeasurableSet.inter m' k'.measurableSet
  have u := tsupport_indicator (φ := 1) k.isClosed (inter_subset_right (s := A))
  have u' := tsupport_indicator (φ := 1) k'.isClosed (inter_subset_right (s := A'))
  rw [prod_inter_prod, ← Measure.prod_restrict, integral_prod_bilin B (d.integrable.mono_set inter_subset_right) (d'.integrable.mono_set inter_subset_right),
    ← d.indicator m inter_subset_right, ← d'.indicator m' inter_subset_right,
    ← D.indicator (q (m.prod m')) (preimage_mono (Set.prod_mono inter_subset_right inter_subset_right)),
    ← h (test_indicator k m inter_subset_right s) (test_indicator k' m' inter_subset_right s') u u']
  exact congrArg (W.Ω · F F') (inter_indicator_one (s := π ⁻¹' (A ∩ K)) (t := π' ⁻¹' (A' ∩ K')))

theorem pushes_left (D : Dens μ ((fun y => (π y, π' y)) ⁻¹' K ×ˢ K') (W.Ω · (f ∘ π) (g ∘ π)) M) (a : SmoothOn H f K) (b : SmoothOn H g K) :
    Pushes (fun y => (π y, π' y)) μ (G.μ.prod G'.μ) (K ×ˢ K') M fun p => ‖G'.d η' p.2‖ ^ 2 • herm (G.d f p.1) (G.d g p.1) := by
  have c (x m) := e.smooth' x (s' m)
  simpa using pushes_fibre G G' k k' s s' (measurable_fibre e) D ((ContinuousLinearMap.lsmul ℝ ℝ).comp reL).flip (dens_Ω G k s a b) (dens_Ω G' k' s' c c)
    fun t t' u _ => (e.left t t' (fun x m => a x (u m)) fun x m => b x (u m)).1

theorem pushes_right (D : Dens μ ((fun y => (π y, π' y)) ⁻¹' K ×ˢ K') (W.Ω · (f' ∘ π') (g' ∘ π')) M) (a : SmoothOn H' f' K') (b : SmoothOn H' g' K') :
    Pushes (fun y => (π y, π' y)) μ (G.μ.prod G'.μ) (K ×ˢ K') M fun p => ‖G.d η p.1‖ ^ 2 • herm (G'.d f' p.2) (G'.d g' p.2) := by
  have c (x m) := e.smooth x (s m)
  simpa using pushes_fibre G G' k k' s s' (measurable_fibre e) D ((ContinuousLinearMap.lsmul ℝ ℝ).comp reL) (dens_Ω G k s c c) (dens_Ω G' k' s' a b)
    fun t t' _ u => (e.right t t' (fun x m => a x (u m)) fun x m => b x (u m)).1

theorem pushes_mixed (D : Dens μ ((fun y => (π y, π' y)) ⁻¹' K ×ˢ K') (W.Ω · (f ∘ π) (g' ∘ π')) M) (a : SmoothOn H f K) (b : SmoothOn H' g' K') :
    Pushes (fun y => (π y, π' y)) μ (G.μ.prod G'.μ) (K ×ˢ K') M fun p => herm (G.d f p.1) (G.d η p.1) * herm (G'.d η' p.2) (G'.d g' p.2) := by
  simpa using pushes_fibre G G' k k' s s' (measurable_fibre e) D (.mul ℝ ℍ) (dens_Ω G k s a fun x m => e.smooth x (s m))
    (dens_Ω G' k' s' (fun x m => e.smooth' x (s' m)) b) fun t t' u v => e.mixed t t' (fun x m => a x (u m)) fun x m => b x (v m)

end Grad

namespace Cut

theorem IsFibreProduct.energy {f : κ → X → ℝ} {f' : κ' → X' → ℝ} {c : κ → X × X' → ℍ} {c' : κ' → X × X' → ℍ} {u : X × X' → ℝ≥0∞}
    (m : ∀ a, StronglyMeasurable (c a)) (m' : ∀ a, StronglyMeasurable (c' a)) (n : Measurable u)
    (s : ∀ p, u p ≠ 0 → p ∈ U ×ˢ U' ∧ (∀ a, SmoothAt H (f a) p.1) ∧ ∀ a, SmoothAt H' (f' a) p.2) :
    ∫⁻ y, u (π y, π' y) * ‖∑ a, G''.d (f a ∘ π) y <• c a (π y, π' y) + ∑ a, G''.d (f' a ∘ π') y <• c' a (π y, π' y)‖ₑ ^ 2 ∂G''.μ =
    ∫⁻ p, u p * .ofReal (
      let α := ∑ a, G.d (f a) p.1 <• c a p
      let β := ∑ a, G'.d (f' a) p.2 <• c' a p
      ‖α‖ ^ 2 * ‖G'.d η' p.2‖ ^ 2 + 2 * (herm α (G.d η p.1) * herm (G'.d η' p.2) β).re + ‖G.d η p.1‖ ^ 2 * ‖β‖ ^ 2) ∂G.μ.prod G'.μ := by
  obtain ⟨K, k, l, a, b⟩ := exists_compacts₂ G G'' e.pulls.1 (isRegion_family Y f)
  obtain ⟨K', k', l', a', b'⟩ := exists_compacts₂ G' G'' e.pulls'.1 (isRegion_family Y' f')
  have cover (p : X × X') (a : _ → ∃ n, p.1 ∈ K n) (b : _ → ∃ n, p.2 ∈ K' n) (z : u p ≠ 0) : ∃ n : ℕ × ℕ, p ∈ K n.1 ×ˢ K' n.2 :=
    (a (And.intro (s p z).1.1 (s p z).2.1)).elim fun i a => (b (And.intro (s p z).1.2 (s p z).2.2)).elim fun j b => ⟨(i, j), a, b⟩
  let N : κ ⊕ κ' → κ ⊕ κ' → X × X' → ℍ
    | .inl a, .inl b, p => ‖G'.d η' p.2‖ ^ 2 • herm (G.d (f a) p.1) (G.d (f b) p.1)
    | .inl a, .inr b, p => herm (G.d (f a) p.1) (G.d η p.1) * herm (G'.d η' p.2) (G'.d (f' b) p.2)
    | .inr a, .inl b, p => herm (G'.d (f' a) p.2) (G'.d η' p.2) * herm (G.d η p.1) (G.d (f b) p.1)
    | .inr a, .inr b, p => ‖G.d η p.1‖ ^ 2 • herm (G'.d (f' a) p.2) (G'.d (f' b) p.2)
  refine .trans (by simp) <| (Grad.energy (S := fun n : ℕ × ℕ => K n.1 ×ˢ K' n.2) (c := Sum.elim c c') (N := N) (ν := G.μ.prod G'.μ)
    (v := Sum.elim (fun a => G''.d (f a ∘ π)) fun a => G''.d (f' a ∘ π')) (measurable_fibre e)
    (fun _ => (k _).measurableSet.prod (k' _).measurableSet) (Sum.rec m m') n ((b.and b').mono fun y h => cover (π y, π' y) h.1 h.2)
    (((Measure.quasiMeasurePreserving_fst.ae a).and (Measure.quasiMeasurePreserving_snd.ae a')).mono fun p h => cover p h.1 h.2) fun n => ?_).trans
    (lintegral_congr fun p => ?_)
  · choose s a using l n.1
    choose s' a' using l' n.2
    have D {F F'} := dens_Ω (f := F) (g := F') G'' (e.proper.isCompact_preimage ((k n.1).prod (k' n.2))) fun _ m => e.subset ⟨s m.1, s' m.2⟩
    have p (i y) (m : (π y, π' y) ∈ K n.1 ×ˢ K' n.2) := e.pulls.smoothAt (a m.1 i)
    have q (i y) (m : (π y, π' y) ∈ K n.1 ×ˢ K' n.2) := e.pulls'.smoothAt (a' m.2 i)
    have M (i j) := pushes_mixed e G G' (k _) (k' _) s s' (D (p i) (q j)) (fun _ m => a m i) fun _ m => a' m j
    rintro (i | i) (j | j)
    · exact pushes_left e G G' (k _) (k' _) s s' (D (p i) (p j)) (fun _ m => a m i) fun _ m => a m j
    · exact M i j
    · simpa [N] using (M j i).clm starL
    · exact pushes_right e G G' (k _) (k' _) s s' (D (q i) (q j)) (fun _ m => a' m i) fun _ m => a' m j
  have A (a b c d : ℍ) : a * (b * c) * d = a * b * (c * d) := by simp only [mul_assoc]
  simp only [Fintype.sum_sum_type, Finset.sum_add_distrib, N, Sum.elim_inl, Sum.elim_inr, A, mul_smul_comm, smul_mul_assoc]
  simp only [← op_smul_herm, ← herm_op_smul (c := c _ p), ← herm_op_smul (c := c' _ p), ← Finset.smul_sum, ← Finset.sum_mul_sum, ← herm_sum, ← sum_herm]
  generalize ∑ a, G.d (f a) p.1 <• c a p = α, ∑ a, G'.d (f' a) p.2 <• c' a p = β
  rw [← star_herm (α := G'.d η' p.2) (β := β), ← star_herm (α := α) (β := G.d η p.1), ← star_mul]
  simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_star, re_herm, real_inner_self_eq_norm_sq, smul_eq_mul]
  congr 2
  ring

theorem IsFibreProduct.d_eq : ∀ᵐ y ∂G''.μ, π y ∈ U → π' y ∈ U' → G''.d (η ∘ π) y = G''.d (η' ∘ π') y := by
  refine (ae_of_compact ((e.pulls.isRegion Y.isRegion).inter (e.pulls'.isRegion Y'.isRegion)).isOpen fun L s l => ?_).mono fun _ h a b => h ⟨a, b⟩
  obtain ⟨s, s'⟩ : π '' L ⊆ U ∧ π' '' L ⊆ U' := by simpa using s
  have k := l.image e.pulls.1
  have k' := l.image e.pulls'.1
  refine ae_restrict_of_ae_restrict_of_subset (by exact fun y m => ⟨⟨y, m, rfl⟩, y, m, rfl⟩) <| d_eq_of_Ω (K := π ⁻¹' (π '' L) ∩ π' ⁻¹' (π' '' L)) G''
    (e.proper.isCompact_preimage (k.prod k')) (fun _ m => e.subset ⟨s m.1, s' m.2⟩) (fun _ m => e.pulls.smoothAt (e.smooth _ (s m.1)))
    (fun _ m => e.pulls'.smoothAt (e.smooth' _ (s' m.2))) ?_
  have t := test_indicator k k.measurableSet subset_rfl s
  have t' := test_indicator k' k'.measurableSet subset_rfl s'
  have a (x m) := e.smooth x (t.2 m)
  have b (x m) := e.smooth' x (t'.2 m)
  rw [show (π ⁻¹' (π '' L) ∩ π' ⁻¹' (π' '' L)).indicator (1 : X'' → ℝ) = (π '' L).indicator 1 ∘ π * (π' '' L).indicator 1 ∘ π' from inter_indicator_one,
    (e.left t t' a a).1, (e.right t t' b b).1, e.mixed t t' a b, Quaternion.star_eq_self.1 (Y.star_Ω t a a)]
  simp
  ring

theorem IsFibreProduct.integral {u : X × X' → ℝ} {K' f' g'} (k : IsCompact K) (k' : IsCompact K') (s : K ⊆ U) (s' : K' ⊆ U') (n : Measurable u)
    (b : ∀ p, |u p| ≤ r) (z : Function.support u ⊆ K ×ˢ K') (a : SmoothOn H f K ∧ SmoothOn H g K) (a' : SmoothOn H' f' K' ∧ SmoothOn H' g' K') :
    let φ (y) := u (π y, π' y)
    W.Ω φ (f ∘ π) (g ∘ π) = ∫ p, (u p * ‖G'.d η' p.2‖ ^ 2) • herm (G.d f p.1) (G.d g p.1) ∂G.μ.prod G'.μ ∧
    W.Ω φ (f' ∘ π') (g' ∘ π') = ∫ p, (u p * ‖G.d η p.1‖ ^ 2) • herm (G'.d f' p.2) (G'.d g' p.2) ∂G.μ.prod G'.μ ∧
    W.Ω φ (f ∘ π) (g' ∘ π') = ∫ p, u p • (herm (G.d f p.1) (G.d η p.1) * herm (G'.d η' p.2) (G'.d g' p.2)) ∂G.μ.prod G'.μ := by
  simp only [mul_smul]
  have D {F F'} (a : SmoothOn H'' F _) (b : SmoothOn H'' F' _) := exists_dens (W.measure_Ω F F') (e.proper.isCompact_preimage (k.prod k'))
    fun y m => ⟨e.subset ⟨s m.1, s' m.2⟩, a y m, b y m⟩
  have p {f : X → ℝ} (a : SmoothOn H f K) (y) (m : (π y, π' y) ∈ K ×ˢ K') := e.pulls.smoothAt (a _ m.1)
  have q {f : X' → ℝ} (a : SmoothOn H' f K') (y) (m : (π y, π' y) ∈ K ×ˢ K') := e.pulls'.smoothAt (a _ m.2)
  obtain ⟨_, _, d₁⟩ := D (p a.1) (p a.2)
  obtain ⟨_, _, d₂⟩ := D (q a'.1) (q a'.2)
  obtain ⟨_, _, d₃⟩ := D (p a.1) (q a'.2)
  exact ⟨(pushes_left e G G' k k' s s' d₁ a.1 a.2).test d₁ n b z, (pushes_right e G G' k k' s s' d₂ a'.1 a'.2).test d₂ n b z,
    (pushes_mixed e G G' k k' s s' d₃ a.1 a'.2).test d₃ n b z⟩

end Cut
end QuaternionForms.Walls
