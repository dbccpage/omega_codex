import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Twists.PoincareSeries
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Rank
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Wronskians.Products

noncomputable section

namespace SteinbergRankThree.Lam.Twists
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Filter Topology MeasureTheory Function Submodule MulOpposite Stars Wronskian

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {t : ℝ} {α : Gt → ℝ}

theorem sum_volume_mul_le_realDim {P H κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Fintype κ] {L : Cuts K P H} {Z : κ → Set H} {A : κ → _} {r : κ → ℝ}
    {s} {B : L.Sub} (m : ∀ k, MeasurableSet (Z k)) (d : Pairwise (Disjoint on Z)) (a : ∀ k, IsProjection (A k) (r k))
    (f : ∀ u, ∃ c : (Bop K)ᵐᵒᵖ, ∀ k, c • L.only (Z k) (L.app (A k) s) = L.only (Z k) (L.app (A k) u))
    (b : ∀ k, ∀ u ∈ B, L.only (Z k) (L.app (A k) u) = 0) : ∑ k, L.unit * volume.real (Z k ∩ L.window) * r k ≤ realModuleDim₂ ((span _ {s}).map B.mkQ) := by
  let Φ := ∑ k, L.only (Z k) * L.app (A k)
  have c : ⨆ k, LinearMap.range (L.only (Z k) * L.app (A k)) ≤ (span _ {s}).map Φ := by
    refine iSup_le fun k => ?_
    rintro _ ⟨u, rfl⟩
    obtain ⟨c, f⟩ := f (L.only (Z k) u)
    refine ⟨_, smul_mem _ c (mem_span_singleton_self s), ?_⟩
    simp only [Φ, LinearMap.sum_apply, Module.End.mul_apply, map_smul, Finset.smul_sum, f]
    rw [Fintype.sum_eq_single k fun j n => ?_]
    · rw [← L.only_app _ (a k).isOper, L.only_only (m k) (m k), Set.inter_self]
    · rw [← L.only_app _ (a j).isOper, L.only_only (m j) (m k), (d n).inter_eq, L.only_empty]; rfl
  replace c := (dim_mono c).trans (dim_map_le_dim_map (g := B.mkQ) fun u _ z => by simp [Φ, b _ u (by simpa using z)])
  rw [L.dim_iSup_range m d a] at c
  exact (ENNReal.ofReal_le_iff_le_toReal (dim_map_ne_top (dim_ne_top_of_fg (fg_span_singleton s)) _)).1 c

def step (Z : Set G) (α : Gt → ℝ) (t : ℝ) : Set G := Z ∩ onLeaf 1 ⁻¹' (α ⁻¹' {t})

theorem measurable_step {Z} (m : MeasurableSet Z) (a : IsSimple α) (t) : MeasurableSet (step Z α t) :=
  m.inter (measurable_onLeaf 1 (a.measurable (.singleton _)))

variable {L : Label K (Two → Hs) (Two → Γ) (Two → G)} (S : Small)

theorem Small.mul_prod_le_realModuleDim {s e : L.Fun} {Z : Two → Set G} {α A : Two → Gt → ℝ} (f : Fills L.toCuts (.pi .univ Z) (S.box L t t) (s + e))
    (c : ∀ a, IsCompact (Z a)) (w : .pi .univ Z ⊆ L.window) (h : ∀ a, IsSimple (α a)) (l : α ≤ A) (b : ∀ a u, A a u ≤ t)
    (o : ∀ a, support (α a) ⊆ onLeaf 1 '' Z a) (z : ∀ τ ∈ Set.range (α leaf), L.only (rect .univ (step (Z leaf) (α leaf) τ)) (S.box L t τ e) = 0) :
    L.unit * ∏ a, (haarRatio * ∫ u, α a u ^ 2) / 2 ≤ realModuleDim₂ ((span _ {s}).map (L.boxKer Finset.univ.toList (fun _ => point S.y) A).mkQ) := by
  let κ := ∀ a, (h a).finite.toFinset
  have i (k : κ) (a) : (k a).1 ∈ Set.Icc 0 t := let ⟨x, e⟩ := (h a).finite.mem_toFinset.1 (k a).2; e ▸ ⟨(h a).nonneg x, (l a x).trans (b a x)⟩
  let Y (k : κ) := Set.univ.pi fun a => step (Z a) (α a) (k a)
  have m (a) := measurable_step (c a).measurableSet (h a)
  have M (k) : MeasurableSet (Y k) := .univ_pi fun _ => m ..
  have Yl (k) : Y k ⊆ Set.univ.pi Z := Set.pi_mono fun _ _ => Set.inter_subset_left
  refine le_of_eq_of_le ?_ (sum_volume_mul_le_realDim (L := L.toCuts) (s := s) M
    (fun k j n => Set.disjoint_left.2 fun g x y => n (funext fun a => Subtype.ext ((x a trivial).2.symm.trans (y a trivial).2)))
    (fun k => isProjection_taylorBox (t := fun a => k a) (fun _ : Two => S.y) fun a => (i k a).1) (fun u => (f u).imp fun r f k => ?_)
    fun k x n => mem_boxKer.1 n _ _ _ fun a => ⟨m .., 1, one_smul .., fun g x => x.2.symm.trans_le (l ..)⟩)
  · simp only [fun a => integral_steps (h a) (c a).measurableSet (c a).closure (o a), ← Finset.sum_coe_sort (h _).finite.toFinset, Finset.sum_div]
    rw [Fintype.prod_sum, Finset.mul_sum]
    congr! 1 with k
    rw [Set.inter_eq_left.2 ((Yl k).trans w)]
    simp only [Y, Measure.real, volume_pi_pi, ENNReal.toReal_prod, mul_assoc, mul_div_assoc, Finset.prod_mul_distrib, step]
  have E {X τ} (x : MeasurableSet X) (l : Y k ⊆ X) (o : (k leaf).1 ≤ τ) (s) : L.only (Y k) (Wronskian.box L.toCuts (fun _ => S.y) (k ·) s) =
      L.only (Y k) (Wronskian.box L.toCuts (fun _ => S.y) (k ·) (L.only X (S.box L t τ s))) := by
    rw [← only_box X, L.only_only (M k) x, Set.inter_eq_left.2 l, ← Module.End.mul_apply (Wronskian.box ..), box_mul_box (Option.rec (i k _).2 fun _ => o)]
  have z := z _ ((h _).finite.mem_toFinset.1 (k leaf).2)
  have q := E (measurable_rect .univ (m leaf (k leaf))) (fun _ h => ⟨trivial, h _ trivial⟩) le_rfl e
  replace E := E (.univ_pi fun a => (c a).measurableSet) (Yl k) (i k _).2
  rw [← Wronskian.box, E u, ← f, map_smul, map_smul, ← E, map_add, map_add, q, z]; simp

variable {T U : Two → Frame K 𝔾 Point} {w w' : Two → ℝ} {s : L.Source (bundle w)} {s' : L.Source (bundle w')} {ψ : Profile 𝔾}

abbrev cells (L : Label K (Two → Hs) (Two → Γ) (Two → G)) (x : Two → Point) (β ψ : Profile 𝔾) : L.Sub := L.boxKer Finset.univ.toList x (pair (α := Profile 𝔾) β ψ ·)

theorem exists_map_of_section (a : IsProduct w s T) (b : IsProduct w' s' U) {F} (m : F ∈ L.sections (bundle w')) (e : op s.proj • F = F) (y β ψ) :
    ∃ f : K.Map Unit Unit, f.image (spaces T) ≤ spaces U ∧
      realModuleDim₂ ((span _ {F}).map (cells L (fun _ => y) β ψ).mkQ) = exc (f.image (spaces T)) (kernels U (pair β ψ) y) ∧
      ∀ x x', (∀ c : (Bop K)ᵐᵒᵖ, c • s.sec ∈ cells L x β ψ → c • F ∈ cells L x' β ψ) →
        f.image (spaces T ⊓ Finset.univ.sup fun a => (T a).K (x a) (pair β ψ a)) ≤ Finset.univ.sup fun a => (U a).K (x' a) (pair β ψ a) := by
  let Φ : L.End := ⟨⟨fun u => op (s.code u) • F, by simp [add_smul]⟩, by simp [mul_smul]⟩
  replace e : Φ s.sec = F := e
  have i {B} (l : B ≤ L.sections (bundle w)) := s.sub_map s' (Φ := Φ) (e ▸ m) l
  rw [e] at i
  have j : (Bop.val (s'.code F)).image (spaces T) = s'.sub (.span _ {F}) := by
    rw [← a.space, ← s.sub_sections, ← i le_rfl, ← s.span_sec, Submodule.map_span, Set.image_singleton, e]
  refine ⟨Bop.val (s'.code F), j ▸ b.space ▸ s'.sub_le _, ?_, fun x x' k => ?_⟩
  · have := s'.excess_sub_eq_realModuleDim (.span _ {F}) (cells L (fun _ => y) β ψ)
    rw [inf_eq_right.2 ((Submodule.span_singleton_le_iff_mem ..).2 m)] at this
    rw [j, ← this, b.kernel, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, ← b.space, inf_eq_left.2 (s'.sub_le _), kernels]
  rw [← a.kernel, ← s.sub_sections_inf, ← i inf_le_left]
  exact (s'.sub_mono (Submodule.map_le_iff_le_comap.2 fun u m => k _ ((s.code_smul_sec m.1).symm ▸ m.2))).trans ((b.kernel ..).trans_le inf_le_right)

theorem Small.exists_map (a : IsProduct w s T) (b : IsProduct w' s' U) (o : rect S.W S.W ⊆ L.window) (p : 0 < t) {E : L.End}
    (f : Fills L.toCuts (rect S.W S.W) (S.box L t t) (E s.sec)) (h : IsSimple α) (l : α ≤ ψ) (small : tsupport ψ ⊆ S.V) (top : ∀ u, ψ u ≤ t)
    {F : ℝ → L.Fun} (term : ∀ τ ∈ Set.Icc 0 t, S.IsTerm (bundle w') t (F τ)) (same : ∀ τ ∈ Set.Icc 0 t, S.box L t τ (F τ) = S.box L t τ (E s.sec))
    {N} (n : N ∈ 𝓝 (1 : G)) : ∀ᶠ β : Profile 𝔾 in thin 𝔾, ∃ V ⊆ N, MeasurableSet V ∧ ∃ f : K.Map Unit Unit, f.image (spaces T) ≤ spaces U ∧
      (U none).unit * β.area * ((U leaf).unit * ∫ u, α u ^ 2) ≤ exc (f.image (spaces T)) (kernels U (pair β ψ) (point S.y)) ∧
      ∀ x x', (∀ c : (Bop K)ᵐᵒᵖ, c • s.sec ∈ cells L x β ψ → ∀ τ ∈ Set.Icc 0 t, L.only (rect V (step S.W α τ)) (c • F τ) ∈ cells L x' β ψ) →
        f.image (spaces T ⊓ Finset.univ.sup fun a => (T a).K (x a) (pair β ψ a)) ≤ Finset.univ.sup fun a => (U a).K (x' a) (pair β ψ a) := by
  have i {τ} (m : τ ∈ h.finite.toFinset) : τ ∈ Set.Icc 0 t := let ⟨x, e⟩ := h.finite.mem_toFinset.1 m; e ▸ ⟨h.nonneg x, (l x).trans (top x)⟩
  have M (τ) := measurable_rect .univ (measurable_step S.measurable h τ)
  let H := op s.proj • ∑ τ ∈ h.finite.toFinset, L.only (rect .univ (step S.W α τ)) (F τ)
  have D : S.IsTerm (bundle w') t H := .smul (.sum fun τ m => (term τ (i m)).only (M τ)) _
  obtain ⟨B, k, f⟩ := eventually_smallSets.1 (D.fills p.le f)
  obtain ⟨V, v, sub, cpt⟩ := local_compact_nhds (inter_mem k (inter_mem n S.W_mem))
  have m := measurable_rect cpt.measurableSet S.measurable
  have d := decays_only D.1 m
  filter_upwards [thin_support (G := 𝔾) (V := onLeaf 1 '' V) (by simpa [onLeaf] using (isOpenEmbedding_onLeaf 1).image_mem_nhds.2 v),
    tendsto_peak_thin.eventually (ge_mem_nhds p)] with β tiny low
  obtain ⟨g, space, rank, kernel⟩ := exists_map_of_section a b (L.series_mem (L.only (rect V S.W) H))
    (by rw [← d.series_smul, ← map_smul, smul_smul, ← op_mul, s.proj_mul_proj]) (point S.y) β ψ
  refine ⟨V, fun _ m => (sub m).2.1, cpt.measurableSet, g, space, ?_, fun x x' k => kernel x x' fun c z => ?_⟩
  · rw [← rank]
    refine le_of_tendsto (((tendsto_below β).const_mul _).mul_const _) (eventually_mem_nhdsWithin.mono fun ε (e : 0 < ε) => ?_)
    refine le_of_eq_of_le ?_ (S.mul_prod_le_realModuleDim (Z := pair V S.W) (α := pair (below ε β) α) (t := t) (e := E s.sec - H)
      (by rw [pi_eq_rect]; exact f V (fun _ m => (sub m).1) cpt.measurableSet) (Option.rec cpt fun _ => S.compact)
      (fun g m => o ⟨(sub (m none trivial)).2.2, m leaf trivial⟩) (Option.rec (isSimple_below e β) fun _ => h) (Option.rec (below_le e β) fun _ => l)
      (Option.rec (fun u => (β.le_peak u).trans low) fun _ => top) (Option.rec (support_below.trans (subset_closure.trans tiny))
        fun _ u n => S.covered (small (subset_closure (((h.nonneg u).lt_of_ne' n).trans_le (l u)).ne'))) fun τ r => ?_)
    · have := b.unit
      simp only [Fintype.prod_option, Fintype.prod_unique, pair, Option.elim] at this ⊢
      linear_combination (∫ u, below ε β u ^ 2) * (∫ u, α u ^ 2) * this
    replace r := h.finite.mem_toFinset.2 r
    change L.only (rect .univ (step S.W α τ)) _ = 0
    simp only [H, map_sub, map_smul, map_sum, ← only_box, L.only_only (M _) (M _)]
    rw [Finset.sum_eq_single_of_mem τ r fun τ' _ n => ?_, same τ (i r), Set.inter_self]
    · simp only [← map_smul, s.proj_smul_sec, sub_self]
    · rw [Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 fun g x y => n (y.2.2.symm.trans x.2.2)), L.only_empty]; rfl
  rw [← d.series_smul, ← map_smul, smul_smul, Finset.smul_sum, map_sum]
  refine series_mem_boxKer (sum_mem fun τ r => ?_) _
  rw [← map_smul, L.only_only m (M τ), rect_inter, Set.inter_univ, Set.inter_eq_right.2 (show step S.W α τ ⊆ S.W from Set.inter_subset_left)]
  exact k _ (by rwa [mul_smul, s.proj_smul_sec]) τ (i r)

end SteinbergRankThree.Lam.Twists
