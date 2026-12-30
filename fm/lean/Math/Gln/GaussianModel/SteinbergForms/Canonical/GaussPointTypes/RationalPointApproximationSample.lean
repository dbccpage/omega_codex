import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.ExpressionTests
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.GenericRanks
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointType
import Mathlib.Topology.PartitionOfUnity

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology MeasureTheory SteinbergForms.Canonical.Types
open scoped BigOperators

variable {E F k Ω : Lin} [Tensor E] [Tensor F] [Tensor k] [Tensor Ω] {ι α β κ Λ Q : Type} [Finite α] [Finite β] [Finite κ] [TopologicalSpace Q] {c : SitedFieldEmbedding E F}
  {ε δ θ : ℝ}

theorem Types.exists_pack (f : Expr (⊤ : Class k) (fun _ : Λ => Unit) κ) :
    ∃ R : k.Sub (f.α × Unit ⊕ κ), ∀ {L : Lin} [Tensor L] (e : SitedFieldEmbedding k L) A, f.eval (e.toHom.toPHom _) A = pack (e R) (.pi fun a => A (f.g a)) := by
  refine ⟨f.K.comap (.pull (Sum.map (fun a => (a.1, a.2)) id)), fun e A => ?_⟩
  ext y
  rw [Expr.eval, mem_pack, Lin.Sub.mem_relImage, ((Equiv.sigmaEquivProd f.α Unit).injective.surjective_comp_right).exists]
  simp [Lin.Sub.Rel, Hom.toPHom, Sum.elim_map, Function.comp_def]

theorem Types.exists_weight [CompactSpace Q] [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q] (μ : Measure Q) [IsProbabilityMeasure μ] [μ.Regular] {X : Type}
    [Nonempty X] {R : ∀ N, (Fin (N + 1) → X) → Set Q → Prop} (h : ∀ᵐ q ∂μ, ∃ N A, ∃ V ∈ 𝓝 q, R N A V) (e : 0 < ε) :
    ∃ (N : ℕ) (w : Weight (Fin N)) (A : Fin N → X) (𝒱 : Finset (Set Q)), w.IsMean ∧ (∀ V : 𝒱, ∃ N A, R N A V) ∧
    ∀ {P : Type} (m : Weight P) (pos : P → Q), (∀ φ : C(Q, ℝ), m (φ <| pos ·) = ∫ q, φ q ∂μ) →
      ∀ (f : X → ℝ) (g : P → ℝ) B d, 0 ≤ B → 0 ≤ d → (∀ x y, |f x - g y| ≤ B) →
        (∀ N A, ∀ V ∈ 𝒱, R N A V → ∀ᶠ y in m.ae ⊓ 𝓟 (pos ⁻¹' V), 𝔼 b, |f (A b) - g y| ≤ d) → |m g - w fun j => f (A j)| ≤ d + ε * B := by
  classical
  choose N A V v r using fun q : {q // ∃ N A, ∃ V ∈ 𝓝 q, R N A V} => q.2
  have full : μ (⋃ q, interior (V q)) = 1 := (mem_ae_iff_prob_eq_one (isOpen_iUnion fun _ => isOpen_interior).measurableSet).1
    (h.mono fun q h => Set.mem_iUnion.2 ⟨⟨q, h⟩, mem_interior_iff_mem_nhds.2 (v ⟨q, h⟩)⟩)
  obtain ⟨C, sub, compact, big⟩ := (isOpen_iUnion fun q => isOpen_interior (s := V q)).exists_lt_isCompact (μ := μ) (r := .ofReal (1 - ε)) (by simpa [full])
  obtain ⟨s, sub⟩ := compact.elim_finite_subcover _ (fun _ => isOpen_interior) sub
  obtain ⟨φ, supp⟩ := PartitionOfUnity.exists_isSubordinate compact.isClosed (fun q : s => interior (V q)) (fun _ => isOpen_interior)
    (sub.trans (Set.iUnion₂_subset fun q m => Set.subset_iUnion (fun q : s => interior (V q)) ⟨q, m⟩))
  have le (q) : ∑ i, φ i q ≤ 1 := finsum_eq_sum_of_fintype (φ · q) ▸ φ.sum_le_one q
  let u (x : Option (Σ i : s, Fin (N i + 1))) : C(Q, ℝ) := x.elim (1 - ∑ i, φ i) fun x => (N x.1 + 1 : ℝ)⁻¹ • φ x.1
  have u0 : ∀ x q, 0 ≤ u x q := Option.forall.2 ⟨by simpa [u] using le, fun _ _ => mul_nonneg (by positivity) (φ.nonneg ..)⟩
  have sum (f : _ → ℝ) (q) : ∑ x, u x q * f x = u none q * f none + ∑ i, φ i q * 𝔼 b, f (some ⟨i, b⟩) := by
    simp only [Fintype.sum_option, Fintype.sum_sigma, Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.mul_sum]
    congr! 3; simp [u]; ring
  have one (q) : ∑ x, u x q = 1 := by simpa [-Fintype.sum_option, u] using sum (fun _ => 1) q
  have int (f : C(Q, ℝ)) : Integrable f μ := f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have small : ∫ q, u none q ∂μ ≤ ε := by
    have m := compact.isClosed.measurableSet
    refine (integral_mono (g := Cᶜ.indicator 1) (int _) ((integrable_const 1).indicator m.compl) fun q => ?_).trans ?_
    · by_cases i : q ∈ C
      · have := φ.sum_eq_one i; rw [finsum_eq_sum_of_fintype] at this; simpa [u, i] using this.ge
      · simpa [u, i] using Finset.sum_nonneg (s := .univ) fun i _ => φ.nonneg i q
    · rw [integral_indicator_one m.compl, probReal_compl_eq_one_sub m, sub_le_comm]
      exact (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 big.le
  clear_value u
  let w : Weight (Option (Σ i : s, Fin (N i + 1))) := ⟨⟨⟨fun f => ∑ x, (∫ q, u x q ∂μ) * f x, by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, implies_true]⟩,
    fun _ _ => (Finset.sum_congr rfl fun _ _ => mul_left_comm ..).trans (Finset.mul_sum ..).symm⟩, fun _ _ p => Finset.sum_nonneg fun x _ => mul_nonneg (integral_nonneg (u0 x)) (p x)⟩
  have app (f) : w f = ∑ x, (∫ q, u x q ∂μ) * f x := rfl
  obtain ⟨a, ea⟩ : ∃ a : Option (Σ i : s, Fin (N i + 1)) → X, ∀ x, a (some x) = A _ x.2 := ⟨Option.rec (Classical.arbitrary X) _, fun _ => rfl⟩
  refine ⟨_, w.map (Fintype.equivFin _), (a <| (Fintype.equivFin _).symm ·), s.image V, ⟨?_⟩,
    fun ⟨_, m⟩ => let ⟨q, _, e⟩ := Finset.mem_image.1 m; ⟨N q, A q, by subst e; exact r q⟩, fun m pos law f g B d B0 d0 bound near => ?_⟩
  · simp only [Weight.mass, Weight.map_apply, app, mul_one, ← integral_finsetSum _ fun x _ => int (u x), one]; simp
  have bg : Bdd g := .of_mem (a := f (a none) - B) (b := f (a none) + B) fun y => by constructor <;> linarith [abs_le.1 (bound (a none) y)]
  have bu (x) : Bdd fun y => u x (pos y) := ⟨_, fun _ => (u x).norm_coe_le_norm _⟩
  have bs := Bdd.sum .univ fun x => (bu x).mul ((Bdd.const (f (a x))).sub bg)
  have mass : m.mass = 1 := by simpa using law 1
  have key : (w fun x => f (a x)) - m g = m fun y => ∑ x, u x (pos y) * (f (a x) - g y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul, Weight.map_sub, Weight.map_sum, Weight.mul_const, law, app]
  simp only [Weight.map_apply, Equiv.symm_apply_apply]
  grw [abs_sub_comm, key, m.abs_le bs, m.mono_ae ?_ bs.abs ((Bdd.const d).add ((bu none).mul (.const B)))]
  · simp only [Weight.map_add, Weight.const, mass, one_mul, Weight.mul_const, law]; gcongr
  filter_upwards [eventually_all.2 fun i : s => eventually_inf_principal.1 (near _ _ _ (s.mem_image_of_mem V i.2) (r i))] with y near
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simp only [abs_mul, abs_of_nonneg (u0 _ _), sum, ea]
  rw [add_comm]
  refine add_le_add ((Finset.sum_le_sum fun i _ => ?_).trans ((Finset.sum_mul ..).ge.trans (mul_le_of_le_one_left d0 (le (pos y)))))
    (mul_le_mul_of_nonneg_left (bound ..) (u0 ..))
  by_cases z : φ i (pos y) = 0
  exacts [by simp [z], mul_le_mul_of_nonneg_left (near i (interior_subset (s := V i) (supp i (subset_tsupport _ z)))) (φ.nonneg ..)]

variable [Complete E] [Complete F] {K : ι → Lin} [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] {P : ι → Type} (coord : Λ → F.Sub Unit) (𝒢 : ∀ p, Gauss (K p) Q (P p) c)

structure Sampled : Prop where
  zero (A : F.Sub Unit) : ZeroEntropy c.range A
  generates : c.range.adjoin coord = ⊤
  perm (g : Equiv.Perm Site) (l : Λ) : ∃ m, coord m = perm g (coord l)
  imitated (q : Q) : ∃ (Γ : Type) (cm : Γ → _) (𝒟 : _) (𝒞 : ∀ N, Filter (Fin N → Γ)), TendsGeneric c coord cm 𝒟 ∧
    (∀ N, (𝒞 N).NeBot ∧ ∀ b, Tendsto (· b) (𝒞 N) 𝒟) ∧ ∀ p, (𝒢 p).Imitated coord q cm 𝒞

def IsLocal (e : ∀ p, SitedFieldEmbedding k (K p)) (q : Q) (B : ∀ p, P p → (K p).Sub κ) : Prop := ∀ ε > 0, ∃ f : Expr (⊤ : Class k) (fun _ : Λ => Unit) κ,
  ∀ p, ∀ᶠ y in (𝒢 p).mean.ae ⊓ comap (𝒢 p).pos (𝓝 q), dist (f.eval ((e p).toHom.toPHom _) ((𝒢 p).val y <| coord ·)) (B p y) ≤ ε

variable {coord 𝒢} {e : ∀ p, SitedFieldEmbedding k (K p)} {q : Q} {A B : ∀ p, P p → (K p).Sub κ}

namespace IsLocal

theorem const (X : k.Sub κ) : IsLocal coord 𝒢 e q fun p _ => e p X := fun _ z =>
  (Expr.exists_const _ (X := X) trivial).imp fun _ h _ => .of_forall fun _ => by rw [h]; exact (dist_self _).trans_le z.le

theorem map (h : IsLocal coord 𝒢 e q A) (m : Mat κ α) : IsLocal coord 𝒢 e q fun p y => (A p y).map m := fun ε z =>
  let ⟨f, h⟩ := h ε z; (f.exists_map m).imp fun _ k p => (h p).mono fun _ h => by rw [k]; exact (dist_map_le ..).trans h

theorem comap (h : IsLocal coord 𝒢 e q A) (m : Mat α κ) : IsLocal coord 𝒢 e q fun p y => (A p y).comap m := fun ε z =>
  let ⟨f, h⟩ := h ε z; (f.exists_comap m).imp fun _ k p => (h p).mono fun _ h => by rw [k]; exact (dist_comap_le ..).trans h

theorem inf (a : IsLocal coord 𝒢 e q A) (b : IsLocal coord 𝒢 e q B) : IsLocal coord 𝒢 e q fun p y => A p y ⊓ B p y := fun _ z =>
  let ⟨f, a⟩ := a _ (half_pos z); let ⟨g, b⟩ := b _ (half_pos z)
  (f.exists_inf g).imp fun _ k p => ((a p).and (b p)).mono fun _ h => by rw [k]; exact (dist_inf_inf ..).trans (by linarith)

theorem congr (a : IsLocal coord 𝒢 e q A) (h : ∀ p, ∀ᶠ r in 𝓝 q, ∀ y, (𝒢 p).pos y = r → A p y = B p y) : IsLocal coord 𝒢 e q B := fun ε z =>
  (a ε z).imp fun _ k p => by filter_upwards [k p, mem_inf_of_right (eventually_comap.2 (h p))] with y k e; rwa [← e]

theorem perm (s : Sampled coord 𝒢) (h : IsLocal coord 𝒢 e q A) (g) : IsLocal coord 𝒢 e q fun p y => GaussianFoundations.perm g (A p y) := fun ε z => by
  obtain ⟨f, h⟩ := h ε z
  choose m eq using s.perm g
  refine ⟨⟨f.α, (m <| f.g ·), GaussianFoundations.perm g f.K, trivial⟩, fun p => (h p).mono fun y h => ?_⟩
  rw [← (GaussianFoundations.perm g).dist_eq] at h
  convert h using 2; simp [Expr.eval, eq, Hom.toPHom]

end IsLocal

namespace Sampled
variable [IsRich E] [Complete k] (s : Sampled coord 𝒢) {j : SitedFieldEmbedding E k}
include s

theorem exists_free (q : Q) (j : SitedFieldEmbedding E k) : ∃ (Ω : Lin) (_ : Tensor Ω) (_ : Complete Ω) (a : SitedFieldEmbedding k Ω) (b : _), IsFree j c a b := by
  obtain ⟨Γ, cm, 𝒟, 𝒞, t, h, -⟩ := s.imitated q
  have := (h 1).1
  have := ((h 1).2 0).neBot
  have le := Ultrafilter.of_le (𝒟 ×ˢ (atTop : Filter ℕ))
  have := Unbounded.of_tendsto (tendsto_snd.mono_left le)
  obtain ⟨x, e, -⟩ := t.emb _ (tendsto_fst.mono_left le)
  exact ⟨_, _, inferInstance, _, _, .upow j x e⟩

theorem exists_list [Finite ι] [Complete Ω] (comm : ∀ p, (e p).comp j = (𝒢 p).emb) {a : SitedFieldEmbedding k Ω} {b} (free : IsFree j c a b) (q) (l : α → Λ) (C : β → k.Sub _)
    (d : 0 < δ) (p : 0 < θ) : ∃ (N : ℕ) (A : Fin (N + 1) → _), (∀ n i, dist (exc (C i) (A n)) (exc (a (C i)) (b (.pi (coord <| l ·)))) < δ) ∧
      ∃ V ∈ 𝓝 q, ∀ p, ∀ t ≥ θ, Close t δ (e p <| A ·) ((𝒢 p).mean.ae ⊓ 𝓟 ((𝒢 p).pos ⁻¹' V)) ((𝒢 p).val · (.pi (coord <| l ·))) := by
  obtain ⟨Γ, cm, 𝒟, 𝒞, t, h, im⟩ := s.imitated q
  obtain ⟨N, im⟩ := ((tendsto_add_atTop_nat 1).eventually (eventually_all.2 (im · l δ d))).exists
  have := (h (N + 1)).1
  obtain ⟨γ, near, im⟩ := ((eventually_all.2 fun n => ((h _).2 n).eventually (eventually_all.2 fun i =>
    Metric.tendsto_nhds.1 (t.tendsto s.zero free l (C i)) δ d)).and (eventually_all.2 (im · θ p))).exists
  choose V v im using im
  refine ⟨N, _, near, _, iInter_mem.2 v, fun p t l Y => eventually_inf_principal.2 ((im p t l Y).mono fun y h m => ?_)⟩
  rw [← comm] at h; exact h (Set.mem_iInter.1 m p)

variable [CompactSpace Q]

theorem tendsto_excess₂ [Complete Ω] {p} {e : SitedFieldEmbedding k (K p)} (comm : e.comp j = (𝒢 p).emb) {a : SitedFieldEmbedding k Ω} {b} (free : IsFree j c a b) (l : α → Λ) (C) :
    Tendsto (fun y => exc (e C) ((𝒢 p).val y (.pi (coord <| l ·)))) (𝒢 p).mean.ae (𝓝 (exc (a C) (b (.pi (coord <| l ·))))) := by
  refine tendsto_order.2 ⟨fun r lt => ?_, fun _ h => .of_forall fun y => (point_le free (by simp [Gauss.val_const, ← comm]) s.zero _ _).trans_lt h⟩
  have one : Sampled coord fun _ : Unit => 𝒢 p := ⟨s.1, s.2, s.3, fun q => let ⟨Γ, cm, 𝒟, 𝒞, t, h, im⟩ := s.imitated q; ⟨Γ, cm, 𝒟, 𝒞, t, h, fun _ => im p⟩⟩
  refine Eventually.mono (isCompact_univ.induction_on (p := fun V => ∀ᶠ y in (𝒢 p).mean.ae, (𝒢 p).pos y ∈ V → r < exc (e C) ((𝒢 p).val y (.pi (coord <| l ·))))
    (by simp) (fun _ _ l h => h.mono fun _ h m => h (l m)) (fun _ _ h k => (h.and k).mono fun _ h m => m.elim h.1 h.2) fun q _ => ?_) fun _ h => h trivial
  have d := div_pos (sub_pos.2 lt) four_pos
  obtain ⟨N, A, near, V, v, close⟩ := one.exists_list (e := fun _ => e) (fun _ => comm) free q l (fun _ : Unit => C) d one_pos
  obtain ⟨θ, big, h⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun n => Metric.tendsto_nhds.1 (tendsto_excMod_atTop (e C) (e (A n))) _ d)).exists
  refine ⟨V, mem_nhdsWithin_of_mem_nhds v, eventually_inf_principal.1 (((close () θ big (sub (e C))).and (close () θ big ⊥)).mono fun y k => ?_)⟩
  obtain ⟨n, -, k⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty ((Finset.expect_add_distrib ..).trans_le (add_le_add k.1 k.2))
  simp only [mark_bot (K := K p) (α := α × Unit) _ (one_pos.trans_le big), show ∀ X, mark θ X (sub (e C)) = excMod θ X (e C) from fun _ => rfl] at k
  generalize (𝒢 p).val y (.pi (coord <| l ·)) = X at k ⊢
  replace k := (add_le_add (le_abs_self _) (neg_le_abs _)).trans k
  linarith [reducedExcess_le_excess (θ := θ) (e C) X, excMod_swap (θ := θ) (e C) X, excMod_swap (θ := θ) (e C) (e (A n)), abs_lt.1 (h n), abs_lt.1 (near n ()),
    show exc (e C) (e (A n)) = exc C (A n) by simp]

theorem exists_expr [Nonempty Q] (X : F.Sub κ) (z : 0 < ε) : ∃ (n : ℕ) (l : Fin n → Λ) (R : _), dist X (pack (c R) (.pi (coord <| l ·))) ≤ ε ∧
    ∀ p, ∀ᶠ y in (𝒢 p).mean.ae, dist (pack ((𝒢 p).emb R) ((𝒢 p).val y (.pi (coord <| l ·)))) ((𝒢 p).val y X) ≤ ε := by
  obtain ⟨n, g, u, _, m, d⟩ := SubField.exists_expr_pi (show c.range.adjoin coord X from s.generates ▸ trivial) (half_pos z)
  choose l perm using fun a => s.perm (g a) (u a)
  simp only [← perm] at d
  obtain ⟨R, rfl⟩ := c.range_apply.1 m
  rw [show (c R).relImage (.pi (coord <| l ·)) = pack (c R) (.pi (coord <| l ·)) by ext; simp [mem_pack, Lin.Sub.Rel]] at d
  refine ⟨n, l, R, by linarith, fun p => ?_⟩
  obtain ⟨Ω, _, _, a, b, free⟩ := s.exists_free (Classical.arbitrary Q) (𝒢 p).emb
  have t (C) := s.tendsto_excess₂ (e := .id _) rfl free l ((𝒢 p).emb C)
  simp only [← free.agree, Emb.excess_hom_eq] at t
  filter_upwards [((t (R.map .fst)).add (t ((R ⊓ .ker .snd).map .fst))).eventually_const_lt (sub_lt_self _ (half_pos z))] with y h
  have k := dist_pack_le (c R) (.pi (coord <| l ·)) ((𝒢 p).val y)
  rw [Gauss.val_const, dist_comm, ranks_eq, ranks_eq] at k
  rw [dist_comm] at d
  have same : rk ((𝒢 p).emb (R ⊓ .ker .snd)) = rk (c (R ⊓ .ker .snd)) := by simp only [Emb.rk_eq]
  exact (dist_triangle _ _ _).trans ((add_le_add k (((𝒢 p).val y).toSpec.dist_le _ X)).trans (by simp [Lin.Sub.ker] at h same ⊢; linarith))

theorem eventually_excess_le_excess_gaussValue [Nonempty Q] [Complete Ω] {p} (a : SitedFieldEmbedding (K p) Ω) (b : SitedFieldEmbedding F Ω) (h : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), b (c X) = a ((𝒢 p).emb X)) (A : F.Sub κ) (C)
    (z : 0 < ε) : ∀ᶠ y in (𝒢 p).mean.ae, exc (a C) (b A) ≤ exc C ((𝒢 p).val y A) + ε := by
  obtain ⟨Ω, _, _, a, b, free⟩ := s.exists_free (Classical.arbitrary Q) (𝒢 p).emb
  obtain ⟨n, l, R, d, near⟩ := s.exists_expr A (div_pos z three_pos)
  have t (R : (K p).Sub (_ ⊕ κ)) : Tendsto (fun y => rk (pack R ((𝒢 p).val y (.pi (coord <| l ·))))) (𝒢 p).mean.ae (𝓝 (rk (pack (a R) (b (.pi (coord <| l ·)))))) := by
    have t := s.tendsto_excess₂ (e := .id _) rfl free l
    have e : a R ⊓ .ker .snd = a (R ⊓ .ker .snd) := by simp
    simp only [(rk_pack_eq _ _).1, e, ← Hom.map_map, Emb.rk_eq]; exact ((t _).const_sub _).add (t _)
  have e {L : Lin} [Tensor L] (C : L.Sub κ) (R) (X : L.Sub (Fin n × Unit)) : exc C (pack R X) = rk C - rk (pack (R ⊓ C.comap .snd) X) := by
    rw [excess_eq_rank_sub_rank_inf₂, pack, pack, inf_right_comm, Lin.Sub.map_inf_comap, inf_comm]
  filter_upwards [near p, (t ((𝒢 p).emb R ⊓ C.comap .snd)).eventually_lt_const (lt_add_of_pos_right _ (div_pos z three_pos))] with y near t
  have u := (excess_triangle₄ (a C) (b (pack (c R) (.pi (coord <| l ·)))) (b A)).trans (add_le_add_right ((excess_le_dist₂ ..).trans_eq ((b.dist_eq ..).trans (dist_comm ..))) _)
  have v := (excess_triangle₄ C ((𝒢 p).val y A) _).trans (add_le_add_right ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le near)) _)
  rw [Hom.map_pack, free.agree, e, a.rk_eq] at u
  rw [e] at v
  rw [Hom.map_inf, Hom.map_comap] at t
  linarith [free.generic h s.zero A C]

theorem excess_le_gaussMean_excess [Nonempty Q] [Complete Ω] {p} [(𝒢 p).mean.IsMean] (a : SitedFieldEmbedding (K p) Ω) (b : SitedFieldEmbedding F Ω)
    (h : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), b (c X) = a ((𝒢 p).emb X)) (A : F.Sub κ) (C) : exc (a C) (b A) ≤ (𝒢 p).mean fun y => exc C ((𝒢 p).val y A) := by
  simpa using (𝒢 p).mean.le_of_forall_pos fun _ => s.eventually_excess_le_excess_gaussValue a b h A C

omit [CompactSpace Q] in
theorem extend [Complete Ω] {a : SitedFieldEmbedding k Ω} {b} (free : IsFree j c a b) (gen : a.range ⊔ b.range = ⊤) (zero : ∀ A, ZeroEntropy a.range A) {ℋ : ∀ p, Gauss (K p) Q (P p) a}
    (same : ∀ p, (ℋ p).mean = (𝒢 p).mean ∧ (ℋ p).pos = (𝒢 p).pos ∧ (𝒢 p).emb = (ℋ p).emb.comp j ∧ ∀ y l, (ℋ p).val y (b (coord l)) = (𝒢 p).val y (coord l)) :
    Sampled (b <| coord ·) ℋ where
  zero := zero
  generates := by
    have : ⊤ ≤ (a.range.adjoin (b <| coord ·)).preimage b := s.generates.ge.trans <| SubField.adjoin_le.2
      ⟨c.range_le.2 fun _ _ X => a.range.le_adjoin _ (a.range_apply.2 ⟨_, (free.agree X).symm⟩), a.range.adjoin_self (b <| coord ·)⟩
    exact top_unique (gen.ge.trans (sup_le (a.range.le_adjoin _) (b.range_le.2 fun _ _ X => this (X := X) trivial)))
  perm g l := (s.perm g l).imp fun _ e => by simp [e]
  imitated q := by
    obtain ⟨Γ, cm, 𝒟, 𝒞, t, h, im⟩ := s.imitated q
    refine ⟨Γ, fun γ l => j (cm γ l), 𝒟, 𝒞, ⟨fun l => by simpa using t.sites l, fun 𝒲 _ γ u => ?_⟩, h, fun p _ _ l => by simpa [same p] using im p l⟩
    obtain ⟨x, e, v⟩ := t.emb 𝒲 u
    have lim (l) : HasLim (K := fun _ => E) fun i => cm (γ i) l := let ⟨_, c, o⟩ := t.sites l; .of_on c fun _ => o _
    obtain ⟨σ, f, g⟩ := free.exists_emb s.zero (IsFree.upow j x e)
    exact ⟨σ.after (.id _) fun _ _ _ => gen ▸ trivial, f, fun l => (g _).trans (by simp [v])⟩

variable (comm : ∀ p, (e p).comp j = (𝒢 p).emb)
include comm

theorem isLocal (q) (X : F.Sub κ) : IsLocal coord 𝒢 e q fun p y => (𝒢 p).val y X := fun ε z => by
  have := Nonempty.intro q
  obtain ⟨n, l, R, -, h⟩ := s.exists_expr X z
  refine ⟨⟨Fin n, l, (j R).comap (.pull (Sum.map (fun a => ⟨a.1, a.2⟩) id)), trivial⟩, fun p => ((h p).filter_mono inf_le_left).mono fun y =>
    le_of_eq_of_le (congrArg (dist · _) ?_)⟩
  rw [← comm]
  ext x
  rw [Expr.eval, mem_pack, Lin.Sub.mem_relImage, ((Equiv.sigmaEquivProd (Fin n) Unit).injective.surjective_comp_right).exists]
  simp [Lin.Sub.Rel, Hom.toPHom, Sum.elim_map, Function.comp_def]

theorem close [Finite ι] (h : IsLocal coord 𝒢 e q B) (z : 0 < ε) (θ0 : 0 < θ) : ∃ (N : ℕ) (A : Fin (N + 1) → k.Sub κ), ∃ V ∈ 𝓝 q,
    ∀ p, Close θ ε (e p <| A ·) ((𝒢 p).mean.ae ⊓ 𝓟 ((𝒢 p).pos ⁻¹' V)) (B p) := by
  obtain ⟨η, rfl⟩ : ∃ η, ε = 42 * η + η := ⟨ε / 43, by ring⟩
  replace z : 0 < η := by linarith
  obtain ⟨f, h⟩ := h η z
  obtain ⟨R, eq⟩ := exists_pack f
  choose U u h using fun p => (((𝓝 q).basis_sets.comap (𝒢 p).pos).inf (𝒢 p).mean.ae.basis_sets).eventually_iff.1 (inf_comm (𝒢 p).mean.ae _ ▸ h p)
  obtain ⟨Ω, _, _, a, b, free⟩ := s.exists_free q j
  have list {δ} (d : 0 < δ) := s.exists_list comm free q f.g ![R.map .fst, (R ⊓ .ker .snd).map .fst] (lt_min (half_pos z) d) θ0
  have low (p y C) := point_le (a' := e p) (b' := (𝒢 p).val y) free (by simp [Gauss.val_const, ← comm]) s.zero (.pi (coord <| f.g ·)) C
  have rank {L : Lin} [Tensor L] (e : SitedFieldEmbedding k L) (X) : ranks (e R) X = rk R + rk (R ⊓ .ker .snd) - exc (e (R.map .fst)) X - exc (e ((R ⊓ .ker .snd).map .fst)) X := by
    rw [ranks_eq, ← e.rk_eq (_ ⊓ _)]; simp [-Emb.rk_eq, e.rk_eq R]
  simp only [Fin.forall_fin_two, lt_min_iff, Real.dist_eq, abs_lt, Matrix.cons_val_zero, Matrix.cons_val_one] at list
  obtain ⟨N, A, near, V, v, close⟩ := list z
  obtain ⟨D, big, err⟩ := ((eventually_ge_atTop θ).and (eventually_all.2 fun p => eventually_all.2 fun n => eventually_error (e p R) (e p (A n)) z)).exists
  obtain ⟨N', A', near', V', v', close'⟩ := list (div_pos (mul_pos z θ0) (θ0.trans_le big))
  refine ⟨N', (pack R <| A' ·), _, inter_mem (inter_mem v v') (iInter_mem.2 (u · |>.1)), fun p => ?_⟩
  simp only [Hom.map_pack]
  refine (Close.pack (r := ranks (a R) (b (.pi (coord <| f.g ·)))) (fun Y => ((close' p _ (by linarith) Y).filter_mono (by gcongr; grind)).mono
    fun _ h => h.trans (min_le_right ..)) θ0 big (fun n => ?_) (fun y => ?_) (Close.cut_le (fun Y => ((close p _ (by linarith) Y).filter_mono (by gcongr; grind)).mono
      fun _ h => h.trans (min_le_right ..)) (θ0.trans_le big) fun n => ⟨err p n, ?_⟩)).near θ0
        (eventually_inf_principal.2 (mem_of_superset (u p).2 fun y m i => ?_))
  · simp only [rank, Emb.excess_hom_eq]; linarith [near' n]
  · simp only [rank]; grw [low, low]
  · simp only [rank, Emb.excess_hom_eq]; linarith [near n]
  · simpa [eq] using h p ⟨Set.mem_iInter.1 i.2 p, m⟩

end Sampled

variable [Finite ι] [IsRich E] [ValuedField k] [CompactSpace Q] [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q] (μ : Measure Q)
  [IsProbabilityMeasure μ] [μ.Regular] {n : ℕ} {C : ι → Chart n} {𝒢 : ∀ p, Gauss (C p).K Q (C p).Pt c} {e : ∀ p, SitedFieldEmbedding k (C p).K} {j : SitedFieldEmbedding E k}

variable (c j) in
def Flips : Prop := ∃ k₀ : SubField E, k₀.Rich ∧ k₀.image j ≤ Data.const ∧ ⊤ ≤ old (k₀.image c)

theorem Sampled.flip {𝒢 : ∀ p, Gauss (K p) Q (P p) c} {e : ∀ p, SitedFieldEmbedding k (K p)} (s : Sampled coord 𝒢) (law : ∀ p (φ : C(Q, ℝ)), (𝒢 p).mean (φ <| (𝒢 p).pos ·) = ∫ q, φ q ∂μ)
    (comm : ∀ p, (e p).comp j = (𝒢 p).emb) (old : Flips c j) (h : ∀ᵐ q ∂μ, IsLocal coord 𝒢 e q B) {g : Equiv.Perm Site} {R : Set Site} (r : R.Countable)
    (fix : ∀ s ∈ R, g s = s) (z : 0 < ε) : ∃ Θ : k.Sub (Unit ⊕ Unit), On Rᶜ Θ ∧ ValuedField.Hall.Unimodular Θ ∧ IsPacking Θ ∧
      ∀ p, ((𝒢 p).mean fun y => dist (turn (e p Θ) (B p y)) (GaussianFoundations.perm g (B p y))) ≤ ε := by
  obtain ⟨δ, d, rfl⟩ : ∃ δ > 0, 4 * δ + δ * Nat.card κ = ε := ⟨ε / (4 + Nat.card κ), by positivity, by field_simp⟩
  obtain ⟨_, w, _, 𝒱, -, local', key⟩ := exists_weight μ (X := Unit) (R := fun _ _ V => ∃ f : Expr (⊤ : Class k) (fun _ : Λ => Unit) κ, ∀ p,
    ∀ᶠ y in (𝒢 p).mean.ae ⊓ 𝓟 ((𝒢 p).pos ⁻¹' V), dist (f.eval ((e p).toHom.toPHom _) ((𝒢 p).val y <| coord ·)) (B p y) ≤ δ) (h.mono fun q h => by
      obtain ⟨f, h⟩ := h δ d
      choose U u h using fun p => (((𝓝 q).basis_sets.comap (𝒢 p).pos).inf (𝒢 p).mean.ae.basis_sets).eventually_iff.1 (inf_comm (𝒢 p).mean.ae _ ▸ h p)
      exact ⟨0, default, _, iInter_mem.2 (u · |>.1), f, fun p => eventually_inf_principal.2 (mem_of_superset (u p).2 fun _ m i => h p ⟨Set.mem_iInter.1 i p, m⟩)⟩) d
  choose _ _ f near using local'
  choose X eq using fun V => exists_pack (f V)
  obtain ⟨k₀, rich, neutral, old⟩ := old
  obtain ⟨Ω, _, _, a, b, free⟩ := s.exists_free h.exists.choose j
  obtain ⟨_, ⟨Θ, m, rfl⟩, on, p, l⟩ := ((const_isRich (K := k)).image a).exists_swap_family (X := fun V => (a (X V)).prod (b (.pi (coord <| (f V).g ·))))
    (fun V => Class.prod _ ((const_isRich.exchangeable_image_iff a).2 (const_compatibility _))
      (auxiliaryOperator_mono (by rintro _ _ _ ⟨_, ⟨X, m, rfl⟩, rfl⟩; exact ⟨j X, neutral ⟨X, m, rfl⟩, (free.agree X).symm⟩) (((rich.image c).exchangeable_image_iff b).2 (old trivial)))) g r fix d
  replace p : IsPacking Θ := by
    have u := p.packs.map_fst
    obtain ⟨-, v, w, x⟩ := p
    refine ⟨⟨packBase Θ, ?_⟩, ?_, ?_, ?_⟩ <;> rw [← a.eq_iff]
    exacts [by simpa using u, by simpa using v, by simpa using w, by simpa using x]
  refine ⟨Θ, a.on_iff.1 on, ValuedField.Hall.unimodular_const m, p, fun i => ?_⟩
  have q := p.hom (e i).toHom
  refine le_trans (by simpa using le_abs_self _) (key _ _ (law i) (fun _ => 0) (fun y => dist (turn (e i Θ) (B i y)) (GaussianFoundations.perm g (B i y))) _ _ (by simp) (by positivity)
    (fun _ _ => by simpa using dist_le_card ..) fun _ _ V v _ => (near ⟨V, v⟩ i).mono fun y near => ?_)
  specialize l ⟨V, v⟩
  rw [eq, ← Lax.map_pi] at near
  generalize Lin.Sub.pi (coord <| (f ⟨V, v⟩).g ·) = Y at near l
  rw [← turnEmb_apply (p.hom a.toHom), Lax.map_prod, Lax.map_prod, dist_prod, turnEmb_apply, turnEmb_apply, ← a.map_perm, ← map_turn, a.dist_eq, ← b.map_perm] at l
  grw [← point_turn (a' := e i) (b' := (𝒢 i).val y) free (by simp [Gauss.val_const, ← comm]) s.zero p, ← (e i).dist_eq] at l
  have mid : dist (turnEmb q (pack (e i (X ⟨V, v⟩)) ((𝒢 i).val y Y))) (GaussianFoundations.perm g (pack (e i (X ⟨V, v⟩)) ((𝒢 i).val y Y))) ≤ δ := by
    grw [Hom.map_pack, Hom.map_pack, pack, pack, dist_map_le, dist_inf_inf, dist_comap_le, turnEmb_apply, turnEmb_apply]
    simpa using l.le
  rw [Fintype.expect_const, zero_sub, abs_neg, abs_dist, ← turnEmb_apply q]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_left (add_le_add_right mid _) _).trans ?_)
  rw [Emb.dist_eq, Emb.dist_eq, dist_comm]; linarith

def Sampled.common (s : Sampled coord 𝒢) (mean : ∀ p, (C p).mean = (𝒢 p).mean) (law : ∀ p (φ : C(Q, ℝ)), (𝒢 p).mean (φ <| (𝒢 p).pos ·) = ∫ q, φ q ∂μ)
    (comm : ∀ p, (e p).comp j = (𝒢 p).emb) (scales : ∀ p, IsScalingEmbedding (e p) 1)
    (old : Flips c j) : Common C where
  F := k
  emb := e
  scales := scales
  flip h _ r d fix _ z := by
    simpa only [mean] using (s.flip μ law comm old h.1 r (fun _ m => fix _ (Set.disjoint_right.1 d m)) z).imp fun Θ => And.intro (show (⊤ : SubField k) Θ from trivial)
  Mem B := (∀ᵐ q ∂μ, IsLocal coord 𝒢 e q B) ∧ ∃ S : Set Site, S.Countable ∧ ∀ p y, On S (B p y)
  const_mem X _ := ⟨.of_forall fun _ => .const X, (exists_on X).imp fun _ h => ⟨h.1, fun p _ => (e p).on h.2⟩⟩
  inf := fun ⟨a, _, c, o⟩ ⟨b, _, d, u⟩ => ⟨(a.and b).mono fun _ h => h.1.inf h.2, _, c.union d,
    fun p y => Class.inf _ (On.mono (o p y) Set.subset_union_left) (On.mono (u p y) Set.subset_union_right)⟩
  map f a := ⟨a.1.mono fun _ h => h.map f, a.2.imp fun _ h => ⟨h.1, fun p y => Class.map _ (h.2 p y)⟩⟩
  comap f a := ⟨a.1.mono fun _ h => h.comap f, a.2.imp fun _ h => ⟨h.1, fun p y => Class.comap _ (h.2 p y)⟩⟩
  perm g := fun ⟨a, _, c, o⟩ => ⟨a.mono fun _ h => h.perm s g, _, c.image g, fun p y => On.image (o p y) g⟩
  exists_on a := a.2
  sample {a _ B} h t ε z := by
    obtain ⟨u, u0, le⟩ := ((eventually_gt_atTop 0).and (eventually_ge_atTop t)).exists
    obtain ⟨δ, d, l₁, l₂⟩ := ((ContinuousAt.eventually_lt (x₀ := 0) (f := fun δ : ℝ => δ + δ * Nat.card a) (by fun_prop) (continuousAt_const (y := ε)) (by simpa)).and
      (ContinuousAt.eventually_lt (f := fun δ : ℝ => 4 * u * δ + δ * ((u - -u) * Nat.card a)) (by fun_prop) (continuousAt_const (y := ε)) (by simpa))).exists_gt
    obtain ⟨N, w, A, _, m, -, key⟩ := exists_weight μ (h.1.mono fun _ h => s.close comm h d (mul_pos two_pos u0)) d
    refine ⟨_, w, A, ⟨m, fun _ => trivial, Cover.Rational.turns_const_of_isOriginal w A, exists_on_family A⟩, fun p r => ?_, fun p M Z m lo hi => ?_⟩ <;> rw [mean]
    · have rk_sub (x y : ℝ) : |(|x - r| - |y - r|)| ≤ |x - y| := (abs_abs_sub_abs_le ..).trans (by simp)
      linarith [abs_le.1 (key _ _ (law p) (|rk · - r|) (fun y => |rk (B p y) - r|) (Nat.card a) δ (by simp) d.le
        (fun _ _ => (rk_sub ..).trans (abs_sub_le_of_nonneg_of_le (rk_nonneg _) (rk_le_card _) (rk_nonneg _) (rk_le_card _)))
        fun _ _ _ _ h => (h p ⊥).mono fun _ => (Finset.expect_le_expect fun _ _ => by simp [mark_bot _ (mul_pos two_pos u0), rk_sub]).trans)]
    replace m := m.trans (ball_le_ball (neg_le_neg le))
    replace lo := (ball_le_ball le).trans lo
    have bound (X) : len M (Z ⊔ sub X) ≤ (u - -u) * Nat.card a := (len_mono m (le_sup_of_le_left lo)).trans_eq (len_ball_ball (by linarith))
    exact (key _ _ (law p) (fun X => len M (Z ⊔ sub (e p X))) _ _ _ (mul_nonneg (by linarith) (by simp)) (by positivity)
      (fun _ _ => abs_sub_le_of_nonneg_of_le (len_nonneg ..) (bound _) (len_nonneg ..) (bound _))
      fun _ _ _ _ h => (h p).len u0 m lo (hi.trans (ball_le_ball (neg_le_neg le)))).trans l₂.le

end SteinbergForms.Canonical
