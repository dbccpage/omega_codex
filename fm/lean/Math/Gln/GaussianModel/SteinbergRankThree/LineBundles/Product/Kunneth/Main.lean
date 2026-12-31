import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.OperatorLifts
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Kunneth.LatticeGenerators

noncomputable section
namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Bundles Filter MeasureTheory MulOpposite
open scoped NNReal Pointwise
open Matrix Jets Cuts Label

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ : Type}
  [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂}
  {j₁ : Cocycle σ P₁ Γ₁} {j₂ : Cocycle σ P₂ Γ₂} {ρ₁ : σ → H₁ → P₁ → ℝ≥0} {ρ₂ : σ → H₂ → P₂ → ℝ≥0}
  {α : Type} {𝕜 : Coef} {S : Set Site} {r : L.Fun}

namespace IsProduct
variable (h : IsProduct e L L₁ L₂)

def mix (F : Finset α) (c : α → Bop K) (w : α → P₂) (r : L.Fun) : L₁.Fun := ∑ k ∈ F, L₁.left (c k) (h.slice (w k) r)

theorem mix_apply {c : α → Bop K} (o : IsOff L₁.allSites c) (F w r y) : h.mix F c w r y = ∑ k ∈ F, c k * r (e.leaf.pair y (w k)) := by
  simp [mix, (L₁.off (o _)).left_apply]

theorem _root_.SteinbergRankThree.Lam.Cuts.Test.on_coef {L : Cuts K P H} {ρ} (T : L.Test 𝕜 ρ) (z) : (T.coef z).On L.allSites :=
  ((on_ordOp ..).mono Set.subset_union_right).mul (L.cut_on_allSites _)

include h in
theorem off_coef (T : L₂.Test 𝕜 ρ₂) : IsOff L₁.allSites T.coef := fun z => (T.on_coef z).mono h.disjoint.subset_compl_left

variable [X : IsLamination P Γ H] [X₁ : IsLamination P₁ Γ₁ H₁] [X₂ : IsLamination P₂ Γ₂ H₂]

def code (G : L₁.Gens j₁ ρ₁) (r : L.Fun) (k : G.Idx) : L₂.Fun := h.symm.mix .univ (G.inv k) G.pt r

theorem code_apply {G : L₁.Gens j₁ ρ₁} (d : Disjoint G.sites L₂.allSites) (r k w) : h.code G r k w = ∑ m, G.inv k m * r (e.leaf.pair (G.pt m) w) :=
  h.symm.mix_apply (fun _ => (G.on_inv ..).mono d.subset_compl_right) ..

variable (e) in
theorem _root_.SteinbergRankThree.Lam.Factors.isNefApproximable_product (f₁ : IsNefApproximable j₁ ρ₁) (f₂ : IsNefApproximable j₂ ρ₂) : IsNefApproximable (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂) :=
  have := X.transversal.borel; have := X₁.transversal.borel; have := X₂.transversal.borel
  IsNefApproximable.mul (fun δ p => let ⟨_, n, k, c⟩ := f₁ δ p
      ⟨_, n.comp e.continuous_fst e.continuous_fst.measurable e.leaf.isFn_fst, k.comap _ _ e.base_fst_smul, c.comp e.base.fst e.leaf.fst⟩)
    fun δ p => let ⟨_, n, k, c⟩ := f₂ δ p
      ⟨_, n.comp e.continuous_snd e.continuous_snd.measurable e.leaf.isFn_snd, k.comap _ _ e.base_snd_smul, c.comp e.base.snd e.leaf.snd⟩

theorem exists_test (n₁ : ∀ R g, NefSeq 𝕜 (region P₁ R) (ρ₁ · g)) (n₂ : ∀ R g, NefSeq 𝕜 (region P₂ R) (ρ₂ · g)) (w : IsWeight (e.weight ρ₁ ρ₂))
    (T₁ : L₁.Test 𝕜 ρ₁) (T₂ : L₂.Test 𝕜 ρ₂) : ∃ T : L.Test 𝕜 (e.weight ρ₁ ρ₂), ∀ r, T.form r = T₁.form (h.mix T₂.points T₂.coef id r) := by
  have := X.transversal.borel; have := X₁.transversal.borel; have := X₂.transversal.borel
  let F := (T₁.points ×ˢ T₂.points).map e.leaf.equiv.symm.toEmbedding
  let q z := h.kron (T₁.mat (e.leaf.fst z)) (T₂.mat (e.leaf.snd z))
  have sum {M : Type} [AddCommMonoid M] (f : P → M) : ∑ z ∈ F, f z = ∑ y ∈ T₁.points, ∑ w ∈ T₂.points, f (e.leaf.pair y w) := by simp [F, Finset.sum_product]
  refine ⟨⟨_, (e.continuous_fst.measurable T₁.measurable).inter (e.continuous_snd.measurable T₂.measurable), F, q, fun z m => ?_, ?_⟩, fun r => ?_⟩
  · have m := Finset.mem_product.1 (Finset.mem_map_equiv.1 m)
    exact h.ordinary_kron (T₁.ordinary _ m.1) (T₂.ordinary _ m.2)
  · obtain E | ⟨z, m⟩ := F.eq_empty_or_nonempty
    · exact ⟨0, fun _ _ => ⟨0, by simp [E, Jets.test]⟩⟩
    obtain ⟨⟨R₁, a⟩, R₂, b⟩ := And.intro T₁.le T₂.le
    obtain ⟨R, ⟨l₁, l₂⟩, l⟩ := (((eventually_ge_atTop R₁).and (eventually_ge_atTop R₂)).and
      (F.eventually_all.2 fun z _ => (eventually_ge_atTop (level z)).mono fun _ => Lam.level_le.1)).exists
    refine ⟨R, fun g ⟨x, y⟩ => ?_⟩
    obtain ⟨⟨A, a⟩, B, b⟩ := And.intro (a _ ⟨x.1, (h.window.le y).1⟩) (b _ ⟨x.2, (h.window.le y).2⟩)
    obtain ⟨⟨C, c⟩, t, u⟩ := And.intro (e.leaf.exists_bound (n₁ R (e.base.fst g)) (n₂ R (e.base.snd g)) (l z m)) (w.le R g)
    use C * (A * B)
    filter_upwards [a, b, c, u] with i a b c u f m
    refine pi_nnnorm_le_iff.2 fun v => c (.proj v ∘ₗ L.test F q i) (∑ z ∈ F, ∑ x, ‖q z i v x‖₊ * (size t i * size (Fintype.card (Var P) * (R + 1)) i)) _
      (fun f m => ?_) (fun f₁ x f₂ y => ?_) f m
    · rw [LinearMap.comp_apply, L.test_eq m.1, LinearMap.proj_apply, Finset.sum_apply]
      exact nnnorm_sum_le_of_le _ fun z n => nnnorm_sum_le_of_le _ fun x _ => (nnnorm_mul ..).trans_le
        (mul_le_mul_right ((nnnorm_le_pi_nnnorm _ x).trans (L.jet_le (Sec_mono .rfl u m) (l z n))) _)
    · refine le_of_eq_of_le ?_ (mul_le_mul' (pi_nnnorm_le_iff.1 (a _ (Sec_mono (region_mono l₁) (fun _ _ => le_rfl) x)) ((h.idx i).fst v))
        (pi_nnnorm_le_iff.1 (b _ (Sec_mono (region_mono l₂) (fun _ _ => le_rfl) y)) ((h.idx i).snd v)))
      rw [← nnnorm_mul, LinearMap.comp_apply, L.test_eq (e.leaf.isFn_outer x.1 y.1), L₁.test_eq x.1, L₂.test_eq y.1]
      simp only [LinearMap.proj_apply, sum, Finset.sum_apply, Finset.sum_mul_sum, q, h.kron_outer _ _ x.1 y.1, Halves.fst_pair, Halves.snd_pair]
  · simp only [Test.form_apply, sum, h.mix_apply (h.off_coef T₂), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y m => Finset.sum_congr rfl fun w n => ?_
    simp only [Test.coef, q, Halves.fst_pair, Halves.snd_pair, h.ordOp_kron (T₁.ordinary y m) (T₂.ordinary w n), h.cut T₁.measurable T₂.measurable, mul_assoc]
    rw [(L₂.off ((L₁.cut_on_allSites _).mono h.disjoint.subset_compl_right) _).left_comm]; rfl

theorem mix_mem {c : α → Bop K} (o : IsOff L₁.allSites c) (m : ∀ w, h.slice w r ∈ L₁.sections j₁) (F w) : h.mix F c w r ∈ L₁.sections j₁ :=
  sum_mem fun k _ => left_mem (avoids_self (o k)) (m _)

theorem code_mem_lat (f₁ : IsNefApproximable j₁ ρ₁) (f₂ : IsNefApproximable j₂ ρ₂) {G : L₁.Gens j₁ ρ₁} (d : Disjoint G.sites L₂.allSites)
    (m : r ∈ L.lat (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂)) (k) : h.code G r k ∈ L₂.lat j₂ ρ₂ := by
  have := X.transversal.borel; have := X₁.transversal.borel; have := X₂.transversal.borel
  obtain ⟨m, u, l, b⟩ := m
  obtain ⟨m₁, m₂⟩ := h.mem_sections.1 m
  obtain ⟨⟨τ₁, n₁, -, c₁⟩, τ₂, n₂, -, c₂⟩ := And.intro (f₁ (-u / 6) (by linarith)) (f₂ (-u / 6) (by linarith))
  have b : L.Le r (bulk (4 * u / 6) * e.weight τ₁ τ₂) := Le.close b ((c₁.comp e.base.fst e.leaf.fst).mul (c₂.comp e.base.snd e.leaf.snd)) (by linarith)
  have w : IsWeight (e.weight τ₁ τ₂) :=
    (n₁.1.comp e.continuous_fst e.continuous_fst.measurable e.leaf.isFn_fst).mul (n₂.1.comp e.continuous_snd e.continuous_snd.measurable e.leaf.isFn_snd)
  obtain ⟨𝕜, b, n₁, n₂⟩ := (b.eventually.and (n₁.eventually_seq.and n₂.eventually_seq)).exists
  have m : h.code G r k ∈ L₂.sections j₂ := h.symm.mix_mem (fun _ => (G.on_inv ..).mono d.subset_compl_right) m₂ _ _
  refine ⟨m, u / 6, by linarith, Le.close (v := 2.5 * u / 6) ⟨(Label.mem_sections.1 m).1, 𝕜, Test.leOver fun T₂ => ?_⟩ c₂.symm (by linarith)⟩
  have m := h.mix_mem (h.off_coef T₂) m₁ T₂.points id
  let φ : L₁.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K := ∑ m, G.inv k m • L₁.jetAt (G.pt m)
  have E (s) : φ s = ∑ m, G.inv k m * s (G.pt m) := by simp [φ]
  refine le_of_eq_of_le (congrArg _ ?_) (norm_form_lt (φ := φ) (fun s m => by rw [E]; exact (G.norm_lt m k).le) (mem_lat_bulk.2 ⟨m, 3 * u / 6, by linarith,
    Le.close (v := 4 * u / 6) ⟨(Label.mem_sections.1 m).1, 𝕜, Test.leOver fun T₁ => ?_⟩ c₁.symm (by linarith)⟩)).le
  · simp only [E, Test.form_apply, h.code_apply d, h.mix_apply (h.off_coef T₂), Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ((T₂.on_coef _).commute (G.on_inv ..) d.symm).left_comm _)
  · obtain ⟨T, k⟩ := h.exists_test n₁ n₂ w T₁ T₂
    rw [← k]; exact T.norm_le w b

theorem le_slice (w₁ : IsWeight ρ₁) (w₂ : IsWeight ρ₂) (b : L.Le r (e.weight ρ₁ ρ₂)) (w) : ∃ t, L₁.Le (h.slice w r) (bulk t * ρ₁) := by
  classical
  have := X.transversal.borel; have := X₁.transversal.borel
  obtain ⟨⟨𝕜, m, a⟩, R', n⟩ := And.intro ((Coef.eventually_has w).and b.eventually).exists (exists_region w)
  choose t l using fun R => (w₂.eventually_le R L₂.bounded).exists
  refine ⟨t R' + Fintype.card (Var P₂) * (R' + 1), by rw [← (h.lifts_only .univ).slice b.1, Set.preimage_univ, b.1], 𝕜, fun R Z τ M u => spanned_of_fine M ?_⟩
  filter_upwards [fine_weight w₁ (R ⊔ R')] with Y E sub
  have := a (R ⊔ R') _ (fun i z => ρ₁ i Y.pt (e.leaf.fst z) * size (t (if e.leaf.snd z ∈ region P₂ R' then R' else R ⊔ R')) i)
    (e.continuous_fst.measurable Y.measurable) <| by
    filter_upwards [l R', l (R ⊔ R')] with i a b g ⟨x, y⟩ z r
    refine mul_le_mul' (E i _ x (e.leaf.mem_region.1 r).1).le ?_
    split; exacts [a _ (subset_closure (h.window.le y).2) _ ‹_›, b _ (subset_closure (h.window.le y).2) _ (e.leaf.mem_region.1 r).2]
  simp only [h.cut_fst Y.measurable, mul_assoc, h.cut_snd_mul b.1, slice_apply] at this ⊢
  refine ((h.lies_slice (In.lies this) m (u.mono ?_)).apply ()).mono (.of_forall fun _ => Set.image_preimage_subset ..)
  rintro i u _ ⟨f, k, rfl⟩
  refine ⟨fun _ => k.1, fun v => ⟨isFn_across m k.1 i v, fun y r => ?_⟩⟩
  obtain ⟨_, o⟩ := e.leaf.exists_isFn_right k.1 y
  refine (nnnorm_le_pi_nnnorm (L₂.jetMap i w fun w => f (e.leaf.pair y w)) v).trans (.trans ?_ (u Y.pt ⟨sub Y.mem, Y.subset Y.mem⟩ y r))
  rw [L₂.jetMap_eq o]
  refine (L₂.jet_le (B := ρ₁ i Y.pt y * size (t R') i) ⟨o, fun _ n => ?_⟩ n).trans_eq (by simp only [Pi.mul_apply, bulk, size_add]; ring)
  simpa [n] using k.2 _ (e.leaf.pair_mem (region_mono le_sup_left r) (region_mono le_sup_right n))

theorem slice_mem_T (w₁ : IsNearWeight ρ₁) (w₂ : IsNearWeight ρ₂) (m : r ∈ L.T (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂)) (w) : h.slice w r ∈ L₁.T j₁ ρ₁ := by
  have := X.transversal.borel; have := X₁.transversal.borel
  obtain ⟨⟨τ₁, w₁, c₁⟩, τ₂, w₂, c₂⟩ := And.intro (w₁ 1 one_pos) (w₂ 1 one_pos)
  obtain ⟨t, b⟩ := mem_span_le.1 m.2
  obtain ⟨_, b⟩ := h.le_slice w₁ (w₂.bulk (t + (1 + 1)))
    ((Le.close b ((c₁.comp e.base.fst e.leaf.fst).mul (c₂.comp e.base.snd e.leaf.snd)) le_rfl).trans fun _ _ _ => (mul_left_comm ..).le) w
  exact ⟨h.slice_mem m.1 w, mem_span_le.2 ⟨_, b.close c₁.symm le_rfl⟩⟩

theorem expand {G : L₁.Gens j₁ ρ₁} (d : Disjoint G.sites L₂.allSites) (m : ∀ w, h.slice w r ∈ L₁.T j₁ ρ₁) : ∑ k, h.symm.tens (G.sec k) (h.code G r k) = r :=
  Fun.ext fun z => by
    simpa [h.symm.tens_apply fun _ => (G.on_sec ..).mono d.subset_compl_right, h.code_apply d] using congr($(G.sum_eq (m (e.leaf.snd z))) (e.leaf.fst z))

theorem tens_dilate {t : L₂.Fun} (o : IsOff L₁.allSites t) (u s) : h.tens (op (dilate K u) • t) s = op (dilate K u) • h.tens t s := by
  have p : (dilate K u).On L₁.allSitesᶜ := by unfold dilate; sites
  rw [h.tens_smul o p, ← map_smul]; exact congrArg _ (Fun.ext fun _ => ((L₁.off p).left_apply ..).trans (commute_dilate ..))

theorem tens_mem_T {s} {t : L₂.Fun} (o : IsOff L₁.allSites t) (w₁ : IsNearWeight ρ₁) (w₂ : IsNearWeight ρ₂) (m : s ∈ L₁.T j₁ ρ₁) (n : t ∈ L₂.T j₂ ρ₂) :
    h.tens t s ∈ L.T (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂) := by
  obtain ⟨⟨u, m⟩, v, n⟩ := And.intro (mem_T_iff_dilate.1 m) (mem_T_iff_dilate.1 n)
  have := h.tens_mem_lat (t := op (dilate K v) • t) (fun w => (o w).mul (by rw [unop_op, dilate]; sites)) w₁ w₂ m n
  rw [h.tens_dilate o, map_smul, smul_smul, ← op_mul, ← dilate_add] at this
  exact mem_T_iff_dilate.2 ⟨_, this⟩

theorem mem_T (f : IsNefApproximable j₁ ρ₁) (w : IsNearWeight ρ₂) :
    r ∈ L.T (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂) ↔ (∀ w, h.slice w r ∈ L₁.T j₁ ρ₁) ∧ ∀ y, h.symm.slice y r ∈ L₂.T j₂ ρ₂ := by
  refine ⟨fun m => ⟨h.slice_mem_T f.near w m, h.symm.slice_mem_T (j₂ := j₁) w f.near (by rwa [e.symm_cocycle, e.symm_weight])⟩, fun ⟨a, b⟩ => ?_⟩
  obtain ⟨G, d⟩ := L₁.exists_gens f L₂.countable_allSites h.disjoint
  rw [← h.expand d a, ← e.symm_cocycle, ← e.symm_weight]
  refine sum_mem fun k _ => h.symm.tens_mem_T (fun _ => (G.on_sec ..).mono d.subset_compl_right) w f.near (sum_mem fun m _ => ?_) (G.sec_mem k)
  obtain ⟨⟨u, l⟩, v, b⟩ := And.intro (exists_norm_le_rpow (G.inv k m)) (mem_T_iff_dilate.1 (b (G.pt m)))
  have := dilate_neg_mem_lat.2 (left_mem_lat ⟨_, G.on_inv k m, d⟩ l b)
  rw [map_smul, smul_smul, ← op_mul, ← dilate_add] at this
  exact mem_T_iff_dilate.2 ⟨_, this⟩

theorem mem_T_of_slices (f : IsNefApproximable j₁ ρ₁) (w : IsNearWeight ρ₂) (u : L₂.T j₂ ρ₂ = L₂.sections j₂) (m : r ∈ L.sections (e.cocycle j₁ j₂))
    (k : ∀ w, h.slice w r ∈ L₁.T j₁ ρ₁) : r ∈ L.T (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂) := (h.mem_T f w).2 ⟨k, u ▸ (h.mem_sections.1 m).2⟩

theorem kunneth (f₁ : IsNefApproximable j₁ ρ₁) (f₂ : IsNefApproximable j₂ ρ₂) [Finite α] {t : α → L₂.Fun} (o : ∀ k, IsOff L₁.allSites (t k)) (g : openLat K t = L₂.lat j₂ ρ₂) :
    L.lat (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂) = ⨆ k, (L₁.lat j₁ ρ₁).map ((h.tens (t k)).restrictScalars _) := by
  classical
  have := Fintype.ofFinite α
  have mem (k) {u : ℝ} (l : u < 0) : op (dilate K u) • t k ∈ L₂.lat j₂ ρ₂ := g.le <| mem_openLat.2 ⟨Pi.single k (dilate K u), fun n => by
    rw [Pi.single_apply]; split <;> simp [Real.rpow_lt_one_of_one_lt_of_neg one_lt_ell_real l], by rw [Fintype.sum_eq_single k] <;> simp +contextual⟩
  refine le_antisymm (fun r m => ?_) (iSup_le fun k => Submodule.map_le_iff_le_comap.2 fun s ⟨m, u, l, b⟩ => ?_)
  · choose S c on using fun k => exists_sites (mem_T_iff_dilate.2 ⟨_, mem k neg_one_lt_zero⟩).1
    obtain ⟨G, d⟩ := L₁.exists_gens f₁ (L₂.countable_allSites.union ((Set.countable_iUnion c).mono Set.sdiff_subset))
      (h.disjoint.union_right disjoint_sdiff_self_right)
    rw [Set.disjoint_union_right] at d
    rw [← h.expand d.1 (h.slice_mem_T f₁.near f₂.near (mem_T_of_lat m))]
    refine sum_mem fun k _ => ?_
    obtain ⟨c, l, E⟩ := mem_openLat.1 (g.ge (h.code_mem_lat f₁ f₂ d.1 m k))
    rw [← E, map_sum]
    refine sum_mem fun n _ => Submodule.mem_iSup_of_mem n ⟨_, G.smul_mem k (l n), ?_⟩
    rw [LinearMap.restrictScalars_apply, map_smul, map_smul, h.tens_comm (o n) (fun _ => (G.on_sec ..).mono d.1.subset_compl_right)
      fun y w => (G.on_sec ..).commute (((on n w).mono (Set.subset_iUnion S n)).inter (o n w)) d.2]
  · have := h.tens_mem_lat (t := op (dilate K (u / 2)) • t k) (fun w => (o k w).mul (by rw [unop_op, dilate]; sites)) f₁.near f₂.near
      (dilate_neg_mem_lat (t := u / 2) |>.2 (mem_lat_bulk.2 ⟨m, u, by linarith, b⟩)) (mem k (by linarith))
    rwa [map_smul, h.tens_dilate (o k), dilate_neg_smul] at this

theorem map_slices (f₁ : IsNefApproximable j₁ ρ₁) (f₂ : IsNefApproximable j₂ ρ₂) (c : S.Countable) (l : L₁.allSites ⊆ S) (d : Disjoint L₂.allSites S) :
    (L.lat (e.cocycle j₁ j₂) (e.weight ρ₁ ρ₂)).map h.slices = tensorOff S ((L₂.lat j₂ ρ₂).map L₂.family) (L₁.lat j₁ ρ₁) := by
  obtain ⟨n, t, o, g⟩ := L₂.exists_openLat f₂ c d
  have p (k) : IsOff L₁.allSites (t k) := fun w => (o k w).mono (compl_le_compl l)
  rw [h.kunneth f₁ f₂ p g, ← g, map_family, (L₁.actsOff c l).tensor_openLat (L₁.stableOff_lat l) (L₁.isLat_lat f₁).latticeInterior_eq_self_of_isLat o, Submodule.map_iSup]
  exact iSup_congr fun k => by rw [← Submodule.map_comp]; exact congrArg (Submodule.map · _) (LinearMap.ext fun s => funext (h.slice_tens (p k) · s))

end IsProduct
end SteinbergRankThree.Lam
