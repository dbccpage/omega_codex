import Gln.GaussianModel.AllRanks.Variety.BoundedAmbientSpace

noncomputable section
namespace FormsAsCovers.Summit.Free
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Submodule
open scoped ENNReal

variable {K F I : Type} [OpField K] [OpField F] [Consts K F] {U : Ultrafilter I} {κ : I → ℕ} {A : I → Set F} {v η : ℝ} {n : ℕ}

theorem mem_fat_iff_cut_mul_dvd {y z : F} : z ∈ fat K n ∅ y ↔ cut K F n * ev y ∣ cut K F n * z := by simp [fat]

theorem Rk_le_size {S : Set F} (f : S.Finite) (p : 0 < n) (z0 : 0 ≤ v) {y z : F} (small : ‖y‖ ≤ η) (few : Rk (span Kᵐᵒᵖ (ev '' S)) (fat K n ∅ y) ≤ .ofReal (v + η))
    (many : v - η ≤ (v + 1) * excess K (n * (v + 1)) S ∅) (m : z ∈ span Kᵐᵒᵖ (ev '' S)) {s : ℝ} (l : Variety.size K n z < s) :
    Rk (Kᵐᵒᵖ ∙ z) (fat K n ∅ y) ≤ .ofReal ((v + 1) * s + (v + 3) * η) := by
  have n0 : (0 : ℝ) < n := mod_cast p
  obtain ⟨w, r, r0, dim, lt⟩ := exists_of_excess_lt ((lt_div_iff₀' n0).2 l)
  obtain ⟨u, a, b, sum⟩ := exists_ideal_sup K w (cut K F n * ev y)
  set X := span Kᵐᵒᵖ (ev '' S)
  let W := X ⊓ (ideal K u).comap (lmul K (cut K F n))
  have fin {Z} (l : Z ≤ X) (Y) : Rk Z Y ≠ ∞ := Rk.ne_top_of_le (Rk_ne_top (fg_span (f.image _)) Y) l le_rfl
  have split := Rk.real_sup_left W X (fat K n ∅ y) (fin (sup_le inf_le_left le_rfl) _)
  rw [sup_of_le_right inf_le_left] at split
  have hull := (excess_le_cut (K := K) (Λ := n * (v + 1)) p f Set.finite_empty).trans <| mul_le_mul_of_nonneg_left
    (excess_le (y := u) (r := Rk.real X (W ⊔ fat K n ∅ y) / (n * (v + 1))) (div_nonneg (by simp) (by positivity)) (by
      rw [mul_div_cancel₀ _ (by positivity), Rk.ofReal_real (fin le_rfl _), span_image, Rk.map_left]
      exact Rk.anti_right (sup_le (fun _ m => mem_sup_right m.2) fun _ m => mem_sup_right (b (mem_fat_iff_cut_mul_dvd.1 m))))) n0.le
  refine (Rk.triangle _ ((Kᵐᵒᵖ ∙ z) ⊓ (ideal K w).comap (lmul K (cut K F n))) _).trans (le_trans (add_le_add (b := .ofReal (n * r)) ?_
    (Rk.mono_left (X' := W) (inf_le_inf ((span_singleton_le_iff_mem ..).2 m) (comap_mono a)))) ?_)
  · rw [Rk.self_inf, ← Rk.map_left, ← span_image]; simpa using dim
  rw [← Rk.ofReal_real (fin inf_le_left _), ← ENNReal.ofReal_add (by positivity) (by simp)]
  have top : Rk.real X (fat K n ∅ y) ≤ v + η := ENNReal.toReal_le_of_le_ofReal (by linarith [norm_nonneg y]) few
  have share : n * ‖u‖ ≤ n * ‖w‖ + η := by grw [sum, mul_add, mul_norm_cut_le, small]
  grw [hull, mul_add (n : ℝ), share, mul_add, ← mul_assoc, mul_comm (v + 1) n, mul_div_cancel₀ _ (by positivity)] at many
  rw [lt_div_iff₀' n0] at lt
  exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg z0 (mul_nonneg n0.le r0)])

variable [Unbounded (U : Filter I)] (h : IsStable K U κ A v) (p : ∀ i, 0 < κ i) (f : ∀ i, (A i).Finite)
include h p f

theorem exists_share (z : 0 ≤ v) : ∃ y : I → F, (∀ ε > 0, ∀ᶠ i in U, ‖y i‖ ≤ ε) ∧ ∀ s > 0, ∀ᶠ i in U, ∀ x ∈ span Kᵐᵒᵖ (ev '' A i), Variety.size K (κ i) x < s →
    Rk (Kᵐᵒᵖ ∙ x) (fat K (κ i) ∅ (y i)) ≤ .ofReal ((2 * v + 4) * s) := by
  obtain ⟨y, k⟩ := h.dimLe.exists_eventually_rk_fat_le_of_dimLe
  refine ⟨y, fun ε q => (k ε q).mono fun _ => And.left, fun s q => ?_⟩
  filter_upwards [k s q, ((h (v + 1) (by positivity)).const_mul (v + 1)).eventually_const_le (u := v - s)
    (by rw [min_eq_right (div_le_one_of_le₀ (by simp) (by positivity)), mul_div_cancel₀ _ (by positivity)]; linarith)] with i a b x m l
  exact (Rk_le_size (f i) (p i) z a.1 a.2 b m l).trans_eq (congrArg _ (by ring))

omit h p f in
def rest : F →+* F := (MulSemiringAction.toRingHom 𝔖 F regroup⁻¹).comp od

omit h p f [Unbounded (U : Filter I)] in
theorem rest_spec (s t : F) : rest (ev s) = ev (od s) ∧ rest (od s) = od s ∧ Commute (ev (ev s)) (rest t) :=
  ⟨inv_smul_eq_iff.2 (regroup_smul s).2.1.symm, inv_smul_eq_iff.2 (regroup_smul s).2.2.symm,
    inv_smul_eq_iff.2 (regroup_smul s).1.symm ▸ ((evenEmbedding_apart_oddEmbedding s t).smul regroup⁻¹).commute⟩

omit h p f [Unbounded (U : Filter I)] in
theorem rest_emb (a : K) : rest (emb K F a) = emb K F (rest a) := by simp [rest]

attribute [irreducible] rest

omit h p f [Unbounded (U : Filter I)] in
theorem lim_span [Countable I] {α : Type} (t : Finset α) (z : α → I → F) :
    Ambient.lim U κ (fun i => span Kᵐᵒᵖ ((z · i) '' t)) ≤ span _ ((Ambient.mk K U κ <| z ·) '' t) := by
  rintro _ ⟨x, m, rfl⟩
  choose c e using fun i => (mem_span_image_finset_iff_exists_fun' Kᵐᵒᵖ).1 (m i)
  obtain rfl : ∑ a ∈ t, (fun i => c i a • z a i) = x := funext (by simpa only [Finset.sum_apply])
  rw [map_sum]
  refine Submodule.sum_mem _ fun a m => ?_
  simp only [smul_eq, ← Ambient.op_smul]
  exact smul_mem _ _ (subset_span ⟨a, m, rfl⟩)

omit h p f [Unbounded (U : Filter I)] in
theorem rest_mem {S : Set F} {x} (m : x ∈ span Kᵐᵒᵖ S) : rest x ∈ span Kᵐᵒᵖ (rest '' S) := by
  have := map_mem_span (rest (F := K)) (rest (F := F) : F →+ F) (by simp [rest_emb]) m
  rwa [AddMonoidHom.coe_coe] at this

omit h p f [Unbounded (U : Filter I)] in
theorem Rk_rest (S T : Set F) (y : F) : Rk (span Kᵐᵒᵖ (rest '' S)) (span Kᵐᵒᵖ (rest '' T) ⊔ (ideal K (cut K F n * ev (od y))).comap (lmul K (cut K F n))) ≤
    Rk (span Kᵐᵒᵖ S) (span Kᵐᵒᵖ T ⊔ (ideal K (cut K F n * ev y)).comap (lmul K (cut K F n))) := by
  rw [← AddMonoidHom.coe_coe (rest (F := F))]
  refine Rk_image_le (rest (F := K)) (rest (F := F) : F →+ F) (by simp [rest_emb]) S fun x m => ?_
  rw [AddMonoidHom.coe_coe]
  obtain ⟨a, ma, b, mb : cut K F n * ev y ∣ cut K F n * b, rfl⟩ := mem_sup.1 m
  replace mb := map_dvd rest mb
  rw [map_mul, map_mul, (rest_spec _ (0 : F)).1, (rest_spec _ (0 : F)).2.1] at mb
  exact mem_sup.2 ⟨_, rest_mem ma, rest b, mb, (map_add rest ..).symm⟩

theorem exists_rest [Countable I] : ∃ t : Finset (I → F), (∀ z ∈ t, ∀ i, rest (z i) ∈ span Kᵐᵒᵖ (ev '' (od '' A i))) ∧
    Rk (Ambient.of K U κ (od '' A ·)) (span _ ((fun z : I → F => Ambient.mk K U κ (rest <| z ·)) '' t)) = 0 := by
  obtain ⟨t, y, m, small, gen⟩ := Ambient.exists_finset f h.dimLe
  have img (S : Set F) : rest '' (ev '' S) = ev '' (od '' S) := by simp only [Set.image_image, (rest_spec _ (0 : F)).1]
  have key := Ambient.Rk_lim_le (κ := κ) (gen.mono fun i e => (Rk_rest ..).trans e.le)
  simp only [img, Set.image_image rest (fun z : I → F => z _)] at key
  refine ⟨t, fun z j i => by rw [← img]; exact rest_mem (m z j i), le_antisymm (le_trans (Rk.anti_right ?_) key) zero_le⟩
  exact (Ambient.lim_sup_comap_ideal_le (y := (od <| y ·)) (by simpa only [norm_hom] using small)).trans (lim_span t fun z i => rest (z i))

end FormsAsCovers.Summit.Free
