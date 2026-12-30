import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.PointLaw
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.FieldPairs
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.FlatPoints
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.HilbertSchmidt
import Gln.GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main

noncomputable section
namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality.Mod
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace symmDiff

variable {K N L M R : Ground} {j : K.Hom N} {d : K.Hom L} (A : Mod j d) {g : L.Hom M}

theorem image_support (g : L.Hom M) (ρ : M.Hom R) : below ρ.emb '' (A.law (ρ.comp g)).support = (A.law g).support := BlindNearClassOrthogonality.image_support ..

theorem below_mem {t} (h : t ∈ (A.law g).support) : below g.emb t ∈ (A.law L.id).support := (A.image_support L.id g).le ⟨t, h, rfl⟩

theorem exists_pair {t} (h : t ∈ (A.law g).support) : ∃ p : Pair j (g.comp d), p.type = t ∧ p.Generated ∧ HasNoNewConstants p.right.emb := by
  obtain ⟨⟨Ω, m⟩, σ, rfl, rel⟩ := isPoint h
  have o : m.range ⊔ σ.range ≤ old m.range := sup_le le_baseConstantPart <| σ.range_le.2 fun _ _ X => exchangeable_of_dist_turn_perm_lt fun k ε e => by
    obtain ⟨Θ, p, s⟩ := A.swap X k
    refine ⟨_, m.range_self (g.emb Θ), ?_⟩
    rw [eq_of_le_of_rk_le ((rel _ X).2 Θ _ p s) (by simp [← turnEmb_apply ((p.hom g.emb.toHom).hom m.toHom)])]; simpa
  obtain ⟨B, r, i, rfl, e⟩ := exists_ground m le_sup_left o
  obtain ⟨l, c, rfl⟩ := exists_hom j (r.comp (g.comp d)) i σ (SitedFieldEmbedding.ext fun _ _ X => (rel _ _).1 _ (fEmb_congr A.comm X)) (e ▸ le_sup_right)
  refine ⟨⟨B, l, r, c⟩, (typeOver_image ..).symm, ?_, .hasNoNewConstants_of_range_le (σ := i) IsRich.out (e ▸ o)⟩
  refine Function.LeftInverse.injective (fun F => F.preimage_image i) (le_antisymm ((SubField.gc i).monotone_l le_top) (e.le.trans (sup_le ?_ ?_))) <;>
    refine (SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨_, ?_, rfl⟩
  exacts [SubField.sup_left (r.emb.range_self X), SubField.sup_right (l.emb.range_self X)]

theorem flatExt {p : Pair j d} (h : p.type ∈ (A.law L.id).support) (gen : p.Generated) : FlatExt p.right.emb :=
  Flat.generated (σ := .id _) (B := .ofEmb p.left.emb.toEmb)
    (.of_mem fun _ c o => support_flat IsRich.out (FlatExt.refl _).flatExt_scalar_comp c (by simpa using o) (isModule A.emb _) h)
    fun _ _ => by rw [Family.field_ofEmb]; exact gen.ge trivial

variable [Products] {i : L.Hom R} (V : N.S.Prim) (W : R.S.Prim)

theorem exists_near {δ : ℝ} (e : 0 < δ) : ∃ m, ∀ {M : Ground} (g : L.Hom M) (n) (ρ : Fin n → R.Hom M), m < n → (∀ a, (ρ a).comp i = g) → ∃ a b, a ≠ b ∧
    ∫ t, |product j (i.comp d) V W (below (ρ a).emb t) - product j (i.comp d) V W (below (ρ b).emb t)| ∂A.law g ≤ δ := by
  obtain ⟨k, l⟩ := exists_nat_gt (‖V‖ ^ 2 * ((‖W‖ + ‖W‖) ^ 2 + 2) / δ ^ 2)
  have k0 : (0 : ℝ) < k := l.trans_le' (by positivity)
  refine (exists_differences ‖W‖ k).imp fun m h M g n ρ mn c => ?_
  obtain ⟨a, b, ne, h⟩ := h _ n (fun a => (ρ a).prim W) mn (by simp)
  let F (a t) := product j (i.comp d) V W (below (ρ a).emb t)
  have int (a) : Integrable (F a) (A.law g) := .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall fun _ => abs_product_le ..)
  replace int (x) := ((int (a x)).sub (int (b x))).abs
  have bound : (fun t => ∑ x, |F (a x) t - F (b x) t|) ≤ᵐ[A.law g] fun _ => k * δ := ae_le_of_support (by fun_prop) (by fun_prop) fun t m => by
    obtain ⟨p, rfl, -⟩ := A.exists_pair m
    let s (x) := SignType.sign (F (a x) p.type - F (b x) p.type)
    have f (a) : F a p.type = _ := product_below V W (ρ a) p (c a ▸ rfl)
    trans p.inner V (∑ x, (s x : ℝ) • ((ρ (a x)).prim W - (ρ (b x)).prim W))
    · simp only [← sign_mul_self (_ - _ : ℝ), s, f, Pair.inner, map_sum, map_smul, map_sub, inner_sum, inner_smul_right, inner_sub_right, le_rfl]
    refine (le_of_abs_le (p.abs_inner_le ..)).trans (le_of_sq_le_sq ?_ (by positivity))
    grw [mul_pow, h s]; rw [div_lt_iff₀ (by positivity)] at l; nlinarith
  have := integral_mono_ae (integrable_finsetSum _ fun x _ => int x) (integrable_const _) bound
  obtain ⟨x, -, l⟩ := Finset.exists_le_of_sum_le (g := fun _ => δ) ⟨⟨0, mod_cast k0⟩, by simp⟩ ((integral_finsetSum .univ fun x _ => int x).ge.trans (this.trans (by simp)))
  exact ⟨_, _, ne x, l⟩

variable (cl : SeparablyClosed L.k)
include cl

theorem inner_conj (flat : FlatExt i.emb) (same : HasNoNewConstants i.emb) {ρ ρ' : R.Hom M} (c : ρ.comp i = g) (c' : ρ'.comp i = g) {p : Pair j (g.comp d)} (h : p.type ∈ (A.law g).support) :
    p.inner V (ρ.prim W) = p.inner V (ρ'.prim W) := by
  wlog l : p.inner V (ρ.prim W) < p.inner V (ρ'.prim W) generalizing ρ ρ'
  · exact (not_lt.1 l).eq_or_lt.elim .symm fun l => (this c' c l).symm
  obtain ⟨r, l⟩ := exists_between l
  let F := product j (i.comp d) V W
  have mF : Measurable F := by fun_prop
  let E {M : Ground} (ρ : R.Hom M) := {t | F (below ρ.emb t) < r}
  let U := toFin (MatrixExtension.down (label A.emb i.emb (F ⁻¹' Iio r)))
  have key {M : Ground} {g : L.Hom M} {ρ ρ' : R.Hom M} (c : ρ.comp i = g) (c' : ρ'.comp i = g) : dist (ρ.emb U) (ρ'.emb U) = 2 * (A.law g).real (E ρ \ E ρ') := by
    have m (ρ : R.Hom M) : MeasurableSet (E ρ) := measurable_below _ (mF measurableSet_Iio)
    have e {ρ : R.Hom M} (c : ρ.comp i = g) : ρ.emb U = toFin (MatrixExtension.down (label A.emb g.emb (E ρ))) := by
      subst c
      simpa [U, MatrixExtension.map_apply, mF measurableSet_Iio] using! congrArg (fun u : Label _ _ => toFin (MatrixExtension.down (u (F ⁻¹' Iio r)))) (label_image A.emb i.emb ρ.emb)
    rw [dist_eq_two_mul_excess, ρ.emb.rk_eq, ρ'.emb.rk_eq, e c, e c', toFin, toFin, excess_reindex, Emb.excess_hom_eq, exc, ← Label.union _ (m ρ) (m ρ'),
      Label.rk_eq _ ((m ρ).union (m ρ')), Label.rk_eq _ (m ρ'), measureReal_sdiff' (m ρ'), add_sub_cancel_right]
  let D (π : TypeOverField L.k (SumIndex (ElementIndices R.k) (ElementIndices R.k))) := π.gap (.var (.inr (.inl U))) (.var (.inr (.inr U)))
  have inv : IsCompactInvariant (typeOver i.emb (.all R.k)) D := by
    refine ⟨by fun_prop, by simp [onPair, D, typeOver], by simp [onPair, D, typeOver, dist_comm], by simp [onPair, D, typeOver, dist_triangle], fun ε e => ?_⟩
    obtain ⟨δ, d0, near⟩ := exists_event_near ((A.law i).map F) r (ε := ε / 4) (by positivity)
    refine (A.exists_near (i := i) V W d0).imp fun m h Ω n B t far => not_lt.1 fun l => ?_
    obtain ⟨Ω, k⟩ := Ω
    choose σ s b using fun a => exists_fEmb_over (t a).symm
    obtain ⟨M, g, u, rfl, o⟩ := exists_ground k le_baseConstantPart le_rfl
    choose ρ c e using fun a => exists_hom i g u (σ a) (s a) (by simpa only [o, s] using same.range_le_of_hasNoNewConstants (σ a))
    obtain ⟨x, y, ne, l⟩ := h g n ρ l c
    have int (a) : Integrable (fun t => F (below (ρ a).emb t)) (A.law g) := .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall fun _ => abs_product_le ..)
    have := near _ (A.law g) _ _ (by fun_prop) (by rw [← c x, law, law, ← law_map _ i.emb (ρ x).emb, Measure.map_map mF (by fun_prop)]; rfl) ((int x).sub (int y)) l
    replace far := far ne
    simp only [onPair, D, typeOver, Family.gap_type, Term.eval, Family.join_inr, Family.join_inl, ← b, ← e, SitedFieldEmbedding.comp_apply, u.dist_eq, key (c x) (c y), E] at far
    linarith
  have z := Imaginaries.eq_zero theorem89Closed IsRich.out cl (flat.family _) inv ⟨⟨M.k, g.emb⟩, (Family.all _).image ρ.emb, (Family.all _).image ρ'.emb,
    c ▸ typeOver_image .., c' ▸ typeOver_image .., rfl⟩
  replace z : A.law g (E ρ \ E ρ') = 0 := by simpa [D, typeOver, key c c', measureReal_eq_zero_iff] using z
  rw [← product_below V W ρ p (f := i.comp d) (c ▸ rfl), ← product_below V W ρ' p (f := i.comp d) (c' ▸ rfl)] at l
  refine absurd z ((Measure.mem_support_iff_forall _).1 h _ ?_).ne'
  have cont (ρ : R.Hom M) : ContinuousAt (fun t => F (below ρ.emb t)) p.type := by fun_prop
  filter_upwards [(cont ρ).eventually_lt_const l.1, (cont ρ').eventually_const_lt l.2] with t a b using ⟨a, b.not_gt⟩

theorem product_eq (W : M.S.Prim) {s t} (hs : s ∈ (A.law g).support) (ht : t ∈ (A.law g).support) (e : below g.emb s = below g.emb t) :
    product j (g.comp d) V W s = product j (g.comp d) V W t := by
  wlog l : product j (g.comp d) V W t < product j (g.comp d) V W s generalizing s t
  · exact (not_lt.1 l).eq_or_lt.elim id fun l => (this ht hs e.symm l).symm
  rw [← sub_pos] at l; generalize gap : (_ - _ : ℝ) = η at l
  obtain ⟨c, c0, small⟩ := exists_pos_mul_lt l ((‖V‖ + ‖V‖) ^ 2)
  obtain ⟨n, big⟩ := exists_lt_nsmul (mul_pos c0 l) (‖W‖ ^ 2)
  exfalso
  induction n generalizing M with
  | zero => simp [(sq_nonneg _).not_gt] at big
  | succ n ih =>
  obtain ⟨o, ho, gen, same⟩ := A.exists_pair (A.below_mem hs)
  obtain ⟨p, rfl, -⟩ := A.exists_pair hs
  obtain ⟨u, hu, rfl⟩ := (A.image_support g p.right).ge ht
  obtain ⟨q, rfl, -⟩ := A.exists_pair hu
  let ρ := q.right.comp p.right
  obtain ⟨α, a, a'⟩ := gen.exists_hom (q := ⟨q.Ω, q.right.comp p.left, ρ.comp g, congrArg q.right.comp p.comm⟩)
    (ho.trans ((restrict_typeOver ..).trans (typeOver_image q.right.emb ..).symm))
  obtain ⟨β, b, b'⟩ := gen.exists_hom (q := ⟨q.Ω, q.left, ρ.comp g, q.comm⟩) (ho.trans (by rw [e]; simp only [Pair.type, restrict_typeOver]; rfl))
  let Y : q.Ω.S.Prim := α.prim (o.left.prim V) - β.prim (o.left.prim V)
  have lift {t} (m : t ∈ (A.law g).support) : ∃ u ∈ (A.law (ρ.comp g)).support, below (ρ.comp g).emb u = below g.emb t ∧
      product j ((ρ.comp g).comp d) V (ρ.prim W - c • Y) u = product j (g.comp d) V W t := by
    obtain ⟨u, h, rfl⟩ := (A.image_support g ρ).ge m
    obtain ⟨r, rfl, -⟩ := A.exists_pair h
    refine ⟨_, h, by simp only [Pair.type, restrict_typeOver]; rfl, ?_⟩
    have z : r.inner V Y = 0 := by
      rw [Pair.inner, map_sub, inner_sub_right]; exact sub_eq_zero.2 (A.inner_conj V _ cl (A.flatExt (ho ▸ A.below_mem hs) gen) same a b h)
    rw [product_below V W ρ r rfl, product_type]; simp_all only [Pair.inner, map_sub, map_smul, inner_sub_right, inner_smul_right, mul_zero, sub_zero]
  obtain ⟨s', hs', bs, ps⟩ := lift hs; obtain ⟨t', ht', bt, pt⟩ := lift ht
  refine ih (ρ.prim W - c • Y) hs' ht' (by rw [bs, bt, e]) (by rw [ps, pt, gap]) ?_
  have i : ⟪ρ.prim W, Y⟫ = η := by
    rw [← gap, product_below V W p.right q rfl, real_inner_comm, inner_sub_left, ← α.prim_comp, ← β.prim_comp, a', b']; simp [Pair.inner, ρ]
  have y : ‖Y‖ ≤ ‖V‖ + ‖V‖ := norm_sub_le_of_le (by simp) (by simp)
  grw [norm_sub_sq_real, inner_smul_right, i, norm_smul_of_nonneg c0.le, y, ρ.prim.norm_map]
  rw [succ_nsmul] at big; linarith [mul_lt_mul_of_pos_left small c0]

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality.Mod
