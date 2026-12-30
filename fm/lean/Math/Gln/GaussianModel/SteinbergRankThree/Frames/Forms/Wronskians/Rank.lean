import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Operator
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.LocalGeneration

noncomputable section

namespace SteinbergRankThree.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory Function Submodule

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {t q h : ℝ}

theorem le_realDim_of_generates_jets {P H κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Fintype κ] {L : Cuts K P H} {Z : κ → Set H} {A : κ → _} {r : κ → ℝ}
    {D s e} {B : L.Sub} (p : 0 ≤ h) (m : ∀ k, MeasurableSet (Z k)) (d : Pairwise (Disjoint on Z)) (a : ∀ k, IsProjection (A k) (r k)) (o : IsOper D)
    (l : ∀ k, RankLe (fun i f => A k i (D i f)) (h * r k)) (f : ∀ u, ∃ c : (Bop K)ᵐᵒᵖ, ∀ k, c • L.only (Z k) (L.app (A k) (s + L.app D e)) = L.only (Z k) (L.app (A k) u))
    (b : ∀ k, ∀ u ∈ B, L.only (Z k) (L.app (A k) u) = 0) :
    (1 - h) * ∑ k, L.unit * volume.real (Z k ∩ L.window) * r k ≤ realModuleDim₂ ((span _ {s}).map B.mkQ) := by
  classical
  let Φ := ∑ k, L.only (Z k) * L.app (A k)
  have c : ⨆ k, LinearMap.range (L.only (Z k) * L.app (A k)) ≤ (span _ {s}).map Φ ⊔ ⨆ k, LinearMap.range (L.only (Z k) * L.app fun i f => A k i (D i f)) := by
    refine iSup_le fun k => ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨c, f⟩ := f (L.only (Z k) u)
    convert add_mem_sup (mem_map_of_mem (f := Φ) (smul_mem _ c (mem_span_singleton_self s))) 
      (sum_mem_iSup fun k => LinearMap.mem_range_self (L.only (Z k) * L.app fun i f => A k i (D i f)) (c • e)) using 1
    simp only [map_add, smul_add] at f
    simp only [Φ, LinearMap.sum_apply, L.app_comp (a _).isOper o, Module.End.mul_apply, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib, f]
    rw [Fintype.sum_eq_single k fun j n => ?_]
    · rw [← L.only_app _ (a k).isOper, L.only_only (m k) (m k), Set.inter_self]
    · rw [← L.only_app _ (a j).isOper, L.only_only (m j) (m k), (d n).inter_eq, L.only_empty]; rfl
  have F : dim (span (Bop K)ᵐᵒᵖ {s}) ≠ ⊤ := dim_ne_top_of_fg (fg_span_singleton s)
  have n (k) (_ : k ∈ Finset.univ) : 0 ≤ L.unit * volume.real (Z k ∩ L.window) * (h * r k) := by have := (a k).nonneg; have := L.unit_pos; positivity
  replace c := dim_mono c
  grw [L.dim_iSup_range m d a, dim_sup_le, dim_iSup_le, Finset.sum_le_sum fun k _ => L.dim_range_le (m k) ((a k).isOper.comp o) (l k),
    dim_map_le_dim_map (g := B.mkQ) (f := Φ) fun u _ z => by simp [Φ, b _ u (by simpa using z)],
    ← ENNReal.ofReal_sum_of_nonneg n, ← ENNReal.ofReal_toReal (dim_map_ne_top F _), ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Finset.sum_nonneg n),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg n))] at c
  simpa [sub_mul, realModuleDim₂, Finset.mul_sum, mul_left_comm h] using c

theorem integral_steps {α : Gt → ℝ} (s : IsSimple α) {Z : Set G} (m : MeasurableSet Z) (c : IsCompact (closure Z)) (l : support α ⊆ onLeaf 1 '' Z) :
    haarRatio * ∫ u, α u ^ 2 = ∑ t ∈ s.finite.toFinset, volume.real (Z ∩ onLeaf 1 ⁻¹' (α ⁻¹' {t})) * t ^ 2 := by
  classical
  have n (t) := ((isOpenEmbedding_onLeaf 1).measurableEmbedding.measurableSet_image.2 m).inter (s.measurable (.singleton t))
  have e (u) : α u ^ 2 = ∑ t ∈ s.finite.toFinset, (onLeaf 1 '' Z ∩ α ⁻¹' {t}).indicator (fun _ => t ^ 2) u := by
    by_cases h : u ∈ onLeaf 1 '' Z
    · simp [Set.indicator, h, -Set.mem_image]
    · simpa [Set.indicator, h, -Set.mem_image] using mt (@l u) h
  simp only [e]
  rw [integral_finsetSum _ fun t _ => (integrable_indicator_iff (n t)).2 (integrableOn_const <| measure_ne_top_of_subset
    (Set.inter_subset_left.trans (Set.image_mono subset_closure)) (c.image (continuous_onLeaf _)).measure_ne_top), Finset.mul_sum]
  simp only [integral_indicator_const _ (n _), volume_onLeaf 1, Set.image_inter_preimage, smul_eq_mul, mul_assoc]

variable {J : Type} [Fintype J] [DecidableEq J] {L : Cuts K (Option J → Hs) (Option J → G)} {s e : L.Fun} {Z : Option J → Set G}

theorem Slow.mul_area_le_realModuleDim (S : Slow σ J t q h) (z : 0 ≤ h) (f : Fills L (.pi .univ Z) (box L (fun _ => S.y) fun _ => t) (s + (e - L.app S.op e)))
    (m : ∀ a, MeasurableSet (Z a)) (w : .pi .univ Z ⊆ L.window) (c : IsCompact (closure (Z none))) {A : Option J → Profile 𝔾} (b : ∀ u, A none u ≤ t)
    (l : support (A none) ⊆ onLeaf 1 '' Z none) (p : ∀ j : J, ∀ g ∈ Z j, t ≤ A j (onLeaf 1 g)) :
    (1 - h) * (L.unit / 2 * ∏ j : J, volume.real (Z j) * (t ^ 2 / 2)) * (haarRatio * (A none).area) ≤
      realModuleDim₂ ((span _ {s}).map (L.boxKer Finset.univ.toList (fun _ => point S.y) (A ·)).mkQ) := by
  refine le_of_tendsto (((tendsto_below (A none)).const_mul _).const_mul _) (eventually_mem_nhdsWithin.mono fun ε (o : 0 < ε) => ?_)
  have a := isSimple_below o (A none)
  have u := below_le o (A none)
  rw [integral_steps a (m none) c (support_below.trans l)]
  generalize below ε (A none) = α at a u
  have i (k : a.finite.toFinset) : k.1 ∈ Set.Icc 0 t := let ⟨x, e⟩ := a.finite.mem_toFinset.1 k.2; e ▸ ⟨a.nonneg x, (u x).trans (b x)⟩
  let Y (k : a.finite.toFinset) (j : Option J) := j.elim (Z none ∩ onLeaf 1 ⁻¹' (α ⁻¹' {k.1})) fun j => Z j
  have M (k) : ∀ j, MeasurableSet (Y k j) := Option.rec ((m _).inter (measurable_onLeaf 1 (a.measurable (.singleton _)))) fun _ => m _
  have Yl (k) : Set.univ.pi (Y k) ⊆ Set.univ.pi Z := Set.pi_mono (Option.rec (fun _ => Set.inter_subset_left) fun _ _ => le_rfl)
  convert le_realDim_of_generates_jets (L := L) (s := s) (e := e) z (fun k => .univ_pi (M k))
    (fun k j n => Set.disjoint_left.2 fun g x y => n (Subtype.ext ((x none trivial).2.symm.trans (y none trivial).2)))
    (fun k => isProjection_taylorBox (t := (·.elim k.1 fun _ => t)) (fun _ : Option J => S.y) (Option.rec (i k).1 fun _ => S.pos.le))
    (IsOper.id.sub S.isOper) (fun k => ?_) (fun u => (f u).imp fun c f k => ?_) fun k x n => mem_boxKer.1 n _ _ _ ?_ using 1
  · rw [mul_assoc, ← Finset.sum_coe_sort, Finset.mul_sum]
    congr! 2 with k
    rw [Set.inter_eq_left.2 ((Yl k).trans w)]
    simp only [Measure.real, volume_pi_pi, ENNReal.toReal_prod]
    simp only [Fintype.prod_option, Y, Option.elim, Finset.prod_mul_distrib]; ring
  · convert S.rankLe (i k).1 using 1; simp only [Fintype.prod_option, Option.elim, Finset.prod_const, Finset.card_univ]; ring
  · have E (s) : L.only (.pi .univ (Y k)) (box L (fun _ => S.y) (·.elim k.1 fun _ => t) s) =
        L.only (.pi .univ (Y k)) (box L (fun _ => S.y) (·.elim k.1 fun _ => t) (L.only (.pi .univ Z) (box L (fun _ => S.y) (fun _ => t) s))) := by
      rw [← only_box (.pi .univ Z), L.only_only (.univ_pi (M k)) (.univ_pi m), Set.inter_eq_left.2 (Yl k), ← Module.End.mul_apply (box ..),
        box_mul_box (t := fun a : Option J => a.elim k.1 fun _ => t) (u := fun _ => t) (Option.rec (i k).2 fun _ => le_rfl)]
    erw [L.app_sub .id S.isOper, L.app_id, ← box, E, E u, ← f, map_smul, map_smul]; rfl
  rintro (_ | j)
  exacts [⟨M k _, 1, one_smul .., fun g x => x.2.symm.trans_le (u _)⟩, ⟨m _, 1, one_smul .., p j⟩]

end SteinbergRankThree.Lam.Wronskian
