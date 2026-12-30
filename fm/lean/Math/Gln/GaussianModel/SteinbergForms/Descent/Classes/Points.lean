import Gln.GaussianModel.SteinbergForms.Descent.Classes.PointDistribution
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.FlatExtensions

noncomputable section
namespace SteinbergForms.Descent.Points
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Filter Topology MeasureTheory Set
open RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality (label below measurable_below exists_support support_flat ae_le_of_support exists_event_near)

variable {K N L M R : Lin} [Tensor K] [Tensor N] [Tensor L] [Tensor M] [Tensor R] {i : SitedFieldEmbedding K N} {d : SitedFieldEmbedding K L} {f : SitedFieldEmbedding K M} {g : SitedFieldEmbedding L M}

variable (i f) in
structure Amalgam where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [rich : IsRich Ω]
  left : SitedFieldEmbedding N Ω
  right : SitedFieldEmbedding M Ω
  comm : left.comp i = right.comp f

attribute [instance] Amalgam.tensor Amalgam.complete Amalgam.rich

abbrev jointType (ρ : SitedFieldEmbedding R M) (σ : SitedFieldEmbedding N M) : TypeOverField R (ElementIndices N) := typeOver ρ (.ofEmb σ.toEmb)

@[simp] theorem below_jointType (u : SitedFieldEmbedding L R) (ρ : SitedFieldEmbedding R M) (σ : SitedFieldEmbedding N M) : below u (jointType ρ σ) = jointType (ρ.comp u) σ := restrict_typeOver ..

abbrev Amalgam.type (p : Amalgam i f) : TypeOverField M (ElementIndices N) := jointType p.right p.left

def meet (X : N.Sub Unit) (Z : M.Sub Unit) (t : TypeOverField M (ElementIndices N)) : ℝ := t ⟨_, .inf (.var (.inr (toFin X))) (.var (.inl (toFin Z)))⟩

@[simp] theorem meet_jointType (X Z) (ρ : SitedFieldEmbedding R M) (σ : SitedFieldEmbedding N M) : meet X Z (jointType ρ σ) = rk (σ X ⊓ ρ Z) := by simp [meet, typeOver, Family.type, ← toFin_inf]
@[fun_prop] theorem continuous_meet (X : N.Sub Unit) (Z : M.Sub Unit) : Continuous (meet X Z) := continuous_apply _
@[fun_prop] theorem measurable_meet (X : N.Sub Unit) (Z : M.Sub Unit) : Measurable (meet X Z) := measurable_pi_apply _

variable (i d) in
structure Mod where
  emb : SitedFieldEmbedding N (MatrixExtension L)
  comm : emb.comp i = (MatrixExtension.scalar L).comp d
  swap {ι : Type} [Finite ι] (X : N.Sub ι) (g) : ∃ Θ, IsPacking Θ ∧ turn (MatrixExtension.scalar L Θ) (emb X) = emb (perm g X)

theorem exists_mod [Complete K] [IsRich K] (flat : FlatExt i) {U : Set Site} (c : U.Countable) (r : U.Infinite) : ∃ (I : Type) (𝒰 : Ultrafilter I)
    (_ : Unbounded (𝒰 : Filter I)) (e : Imitation i (udiag 𝒰 K) U) (A : Mod i (udiag 𝒰 K)), ∀ X : N.Sub Unit, On Uᶜ X → A.emb X = MatrixExtension.toMatrixOnSites U (e X) := by
  obtain ⟨I, 𝒰, u, ⟨e⟩⟩ := Remote.exists_imitation flat c r
  obtain ⟨A, comm, h⟩ := e.exists_fEmb
  exact ⟨I, 𝒰, u, e, ⟨A, comm, fun X g => by simpa only [A.map_perm] using RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality.exists_swap (A X) g⟩, fun _ => h⟩

namespace Mod
variable [Complete N] [Complete M] (A : Mod i d)

abbrev law (g : SitedFieldEmbedding L M) : Measure (TypeOverField M (ElementIndices N)) := (label A.emb g).law

theorem exists_amalgam [IsRich M] {t} (h : IsPoint A.emb g t) : ∃ p : Amalgam i (g.comp d), p.type = t ∧ p.right.range ⊔ p.left.range = ⊤ := by
  obtain ⟨⟨Ω, m⟩, σ, rfl, rel⟩ := h
  have o : m.range ⊔ σ.range ≤ old m.range := sup_le le_baseConstantPart <| σ.range_le.2 fun _ _ X => exchangeable_of_dist_turn_perm_lt fun k ε e => by
    obtain ⟨Θ, p, s⟩ := A.swap X k
    refine ⟨_, m.range_self (g Θ), ?_⟩
    rw [eq_of_le_of_rk_le ((rel _ X).2 Θ _ p s) (by simp [← turnEmb_apply ((p.hom g.toHom).hom m.toHom)])]; simpa
  have := (m.rich_range.hasPackingsAndSwaps_of_le_of_le le_sup_left o).isRich_lin
  obtain ⟨E, _, _, _, u, h⟩ : ∃ (E : Lin) (_ : Tensor E) (_ : Complete E) (_ : IsRich E) (u : SitedFieldEmbedding E Ω), u.range = m.range ⊔ σ.range :=
    ⟨_, _, _, this, SubField.incl _, SubField.range_incl _⟩
  obtain ⟨l, a⟩ := u.exists_lift σ fun _ _ X => h ▸ SubField.sup_right (σ.range_self X)
  obtain ⟨r, b⟩ := u.exists_lift m fun _ _ X => h ▸ SubField.sup_left (m.range_self X)
  obtain rfl : u.comp r = m := SitedFieldEmbedding.ext fun _ _ => b
  obtain rfl : u.comp l = σ := SitedFieldEmbedding.ext fun _ _ => a
  refine ⟨⟨E, l, r, SitedFieldEmbedding.ext fun _ _ X => u.eq_iff.1 ((rel _ _).1 _ (fEmb_congr A.comm X))⟩, (typeOver_image ..).symm,
    Function.LeftInverse.injective (fun F => F.preimage_image u) ?_⟩
  simpa only [(SubField.gc u).l_sup, SitedFieldEmbedding.range, SubField.image_image] using h.symm

variable [Complete L] [IsRich L]

theorem exists_flat [IsRich M] {t} (h : t ∈ (A.law g).support) : ∃ p : Amalgam i (g.comp d), p.type = t ∧ FlatExt p.right ∧ p.right.range ⊔ p.left.range = ⊤ := by
  obtain ⟨p, rfl, gen⟩ := A.exists_amalgam (isPoint h)
  exact ⟨p, rfl, Flat.generated (σ := .id _) (B := .ofEmb p.left.toEmb)
    (.of_mem fun _ c o => support_flat IsRich.out (FlatExt.refl _).flatExt_scalar_comp c (by simpa using o) (isModule A.emb _) h)
    fun _ _ => by rw [Family.field_ofEmb]; exact gen.ge trivial, gen⟩

theorem support_nonempty (g : SitedFieldEmbedding L M) : (A.law g).support.Nonempty := (exists_support (μ := A.law g) isClosed_univ (by simp)).imp fun _ h => h.1

section
variable [Complete R] [IsRich R] {u : SitedFieldEmbedding L R} {α : Type} [Fintype α] {Φ : TypeOverField R (ElementIndices N) → ℝ} {Ψ : α → TypeOverField R (ElementIndices N) → ℝ} {H : α → TypeOverField N (ElementIndices N) → ℝ}
  (kunneth : ∀ p : Amalgam i (u.comp d), FlatExt p.right → ∀ σ : SitedFieldEmbedding N p.Ω, σ.comp i = p.right.comp (u.comp d) →
    Φ p.type = ∑ b, H b (jointType σ p.left) * Ψ b (jointType p.right σ))
include kunneth

theorem exists_relation {s t} (hs : s ∈ (A.law g).support) (ht : t ∈ (A.law g).support) :
    ∃ w, ∀ ρ : SitedFieldEmbedding R M, ρ.comp u = g → Φ (below ρ s) = ∑ b, H b w * Ψ b (below ρ t) := by
  obtain ⟨⟨M₁, m⟩, σ, rfl, -⟩ := isPoint ht
  obtain ⟨s, hs', rfl⟩ := (image_support A.emb g m).ge hs
  obtain ⟨⟨M₂, n⟩, τ, rfl, -⟩ := isPoint hs'
  refine ⟨jointType (n.comp σ) τ, ?_⟩
  rintro ρ rfl
  obtain ⟨p, e, flat, gen⟩ := A.exists_flat ((image_support A.emb u ρ).le ⟨_, ht, rfl⟩)
  obtain ⟨π, a, b⟩ := exists_partialFieldEmb_over (e.trans (below_jointType ..))
  obtain ⟨π, a, rfl⟩ : ∃ π : SitedFieldEmbedding p.Ω M₁, π.comp p.right = m.comp ρ ∧ π.comp p.left = σ :=
    ⟨π.after (.id _) fun _ _ _ => by rw [Family.field_ofEmb]; exact gen.ge trivial, SitedFieldEmbedding.ext fun _ _ => a, fEmb_ext_fin b⟩
  obtain ⟨q, k, flat', -⟩ := A.exists_flat ((image_support A.emb (p.right.comp u) π).le
    ⟨_, show _ ∈ (A.law ((π.comp p.right).comp u)).support by rw [a]; exact hs', rfl⟩)
  have x := congrArg (below p.right) k; have y := congrArg (below p.left) k
  simp only [below_jointType] at x y e ⊢
  refine (congrArg Φ (x.trans congr(jointType (n.comp $a) τ))).symm.trans
    ((kunneth ⟨q.Ω, q.left, q.right.comp p.right, q.comm⟩ (flat.trans flat') (q.right.comp p.left) (congrArg q.right.comp p.comm)).trans ?_)
  exact congr(∑ b, H b ($y) * Ψ b $((typeOver_image q.right p.right (.ofEmb p.left.toEmb)).trans e))

theorem conj_eq (cl : SeparablyClosed L) (flat : FlatExt u) (cΦ : Continuous Φ) (mΦ : Measurable Φ) (bΦ : ∃ C, ∀ t, |Φ t| ≤ C) (bΨ : ∀ b, ∃ C, ∀ t, |Ψ b t| ≤ C)
    (bH : ∀ b, ∃ C, ∀ t, |H b t| ≤ C) {ρ ρ' : SitedFieldEmbedding R M} (c : ρ.comp u = g) (c' : ρ'.comp u = g) {t} (h : t ∈ (A.law g).support) :
    Φ (below ρ t) = Φ (below ρ' t) := by
  wlog l : Φ (below ρ t) < Φ (below ρ' t) generalizing ρ ρ'
  · exact (not_lt.1 l).eq_or_lt.elim .symm fun l => (this c' c l).symm
  obtain ⟨r, l⟩ := exists_between l
  classical
  choose B bΨ using bΨ; choose C bH using bH
  let E {M : Lin} [Tensor M] (ρ : SitedFieldEmbedding R M) := {t | Φ (below ρ t) < r}
  let U := toFin (MatrixExtension.down (label A.emb u (Φ ⁻¹' Iio r)))
  have key {M : Lin} [Tensor M] [Complete M] {g : SitedFieldEmbedding L M} {ρ ρ' : SitedFieldEmbedding R M} (c : ρ.comp u = g) (c' : ρ'.comp u = g) :
      dist (ρ U) (ρ' U) = 2 * (A.law g).real (E ρ \ E ρ') := by
    have m (ρ : SitedFieldEmbedding R M) : MeasurableSet (E ρ) := measurable_below _ (mΦ measurableSet_Iio)
    have e {ρ : SitedFieldEmbedding R M} (c : ρ.comp u = g) : ρ U = toFin (MatrixExtension.down (label A.emb g (E ρ))) := by
      subst c
      simpa [U, MatrixExtension.map_apply, mΦ measurableSet_Iio] using! congrArg (fun u : Label _ _ => toFin (MatrixExtension.down (u (Φ ⁻¹' Iio r)))) (label_image A.emb u ρ)
    rw [dist_eq_two_mul_excess, ρ.rk_eq, ρ'.rk_eq, e c, e c', toFin, toFin, excess_reindex, Emb.excess_hom_eq, exc, ← Label.union _ (m ρ) (m ρ'),
      Label.rk_eq _ ((m ρ).union (m ρ')), Label.rk_eq _ (m ρ'), measureReal_sdiff' (m ρ'), add_sub_cancel_right]
  let D (π : TypeOverField L (SumIndex (ElementIndices R) (ElementIndices R))) := π.gap (.var (.inr (.inl U))) (.var (.inr (.inr U)))
  have inv : IsCompactInvariant (typeOver u (.all R)) D := by
    refine ⟨by fun_prop, by simp [onPair, D, typeOver], by simp [onPair, D, typeOver, dist_comm], by simp [onPair, D, typeOver, dist_triangle], fun ε e => ?_⟩
    obtain ⟨δ, d0, near⟩ := exists_event_near ((A.law u).map Φ) r (ε := ε / 4) (by positivity)
    obtain ⟨η, p, small⟩ := exists_pos_mul_lt d0 (∑ b, C b)
    let cells := Fintype.piFinset fun b => Finset.Icc ⌊-B b / η⌋ ⌊B b / η⌋
    refine ⟨cells.card, fun Ω n Z t far => not_lt.1 fun l => ?_⟩
    obtain ⟨Ω, g⟩ := Ω
    choose ρ c b using fun a => exists_fEmb_over (t a).symm
    dsimp only at c
    obtain ⟨s, hs⟩ := A.support_nonempty g
    obtain ⟨x, -, y, -, ne, same⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := .univ) (t := cells) (f := fun a b => ⌊Ψ b (below (ρ a) s) / η⌋)
      (by simpa using l) fun a _ => Fintype.mem_piFinset.2 fun b => Finset.mem_Icc.2 (by
        have := abs_le.1 (bΨ b (below (ρ a) s)); dsimp only; constructor <;> gcongr <;> tauto)
    have int (a) : Integrable (fun t => Φ (below (ρ a) t)) (A.law g) :=
      .of_bound (Measurable.aestronglyMeasurable (by fun_prop)) _ (.of_forall fun _ => bΦ.choose_spec _)
    have bound : (fun t => |Φ (below (ρ x) t) - Φ (below (ρ y) t)|) ≤ᵐ[A.law g] fun _ => δ := ae_le_of_support (by fun_prop) (by fun_prop) fun t m => by
      obtain ⟨w, e⟩ := A.exists_relation kunneth m hs
      grw [e _ (c x), e _ (c y), ← Finset.sum_sub_distrib, Finset.abs_sum_le_sum_abs, ← small, Finset.sum_mul]
      refine Finset.sum_le_sum fun b _ => ?_
      have := (Int.abs_sub_lt_one_of_floor_eq_floor (congrFun same b)).le
      rw [← sub_div, abs_div, abs_of_pos p, div_le_one p] at this
      grw [← mul_sub, abs_mul, this, bH]
    have := near _ (A.law g) _ _ (by fun_prop) (by rw [← c x, law, law, ← law_map _ u (ρ x), Measure.map_map mΦ (by fun_prop)]; rfl) ((int x).sub (int y))
      ((integral_mono_ae ((int x).sub (int y)).abs (integrable_const _) bound).trans (by simp))
    replace far := far ne
    simp only [onPair, D, typeOver, Family.gap_type, Term.eval, Family.join_inr, Family.join_inl, ← b, key (c x) (c y), E] at far
    linarith
  have z := Imaginaries.eq_zero theorem89Closed IsRich.out cl (flat.family _) inv ⟨⟨M, g⟩, (Family.all _).image ρ, (Family.all _).image ρ',
    c ▸ typeOver_image .., c' ▸ typeOver_image .., rfl⟩
  replace z : A.law g (E ρ \ E ρ') = 0 := by simpa [D, typeOver, key c c', measureReal_eq_zero_iff] using z
  refine absurd z ((Measure.mem_support_iff_forall _).1 h _ ?_).ne'
  have cont (ρ : SitedFieldEmbedding R M) : ContinuousAt (fun t => Φ (below ρ t)) t := by fun_prop
  filter_upwards [(cont ρ).eventually_lt_const l.1, (cont ρ').eventually_const_lt l.2] with t a b using ⟨a, b.not_gt⟩

end

def Mean (φ : Amalgam i (g.comp d) → ℝ) (x : ℝ) : Prop :=
  ∃ Φ, Continuous Φ ∧ Measurable Φ ∧ Integrable Φ (A.law g) ∧ (∀ p, φ p = Φ p.type) ∧ x = ∫ t, Φ t ∂A.law g

variable [IsRich M]

theorem ae_of_forall {q : TypeOverField M (ElementIndices N) → Prop} (m : MeasurableSet {t | q t}) (h : ∀ p : Amalgam i (g.comp d), q p.type) : ∀ᵐ t ∂A.law g, q t :=
  let ⟨_, _, p, k⟩ := exists_compact A.emb g; k _ m fun t c => (A.exists_amalgam (p t c)).elim fun p e => e.1 ▸ h p

theorem mean_const (x : ℝ) : A.Mean (g := g) (fun _ => x) x := ⟨fun _ => x, by fun_prop, by fun_prop, by simp⟩

theorem exists_mean (g : SitedFieldEmbedding L M) (X : N.Sub Unit) (Z) : ∃ x ≥ rk (MatrixExtension.map g (A.emb X) ⊓ MatrixExtension.scalar M Z), A.Mean (g := g) (fun p => rk (p.left X ⊓ p.right Z)) x := by
  let n := Nat.card Unit
  let a : Term (SumIndex (ElementIndices M) (ElementIndices N)) (n + n) := ((Term.var (.inr (toFin X))).comap (.pull (Fin.castAdd n))).inf ((Term.var (.inl (toFin Z))).comap (.pull (Fin.natAdd n)))
  let s : Mat (Fin (n + n)) (Fin n) := .pull (Fin.castAdd n) + .pull (Fin.natAdd n)
  have sup {E : Lin} [Ranked E] (X Z : E.Sub (Fin n)) : rk ((X.comap (.pull (Fin.castAdd n)) ⊓ Z.comap (.pull (Fin.natAdd n))).map s) = rk X + rk Z - rk (X ⊓ Z) := by
    rw [← rk_sup_add_inf X, add_sub_cancel_right]; congr 1; ext v; simp only [Lin.Sub.mem_map, Lin.Sub.mem_sup]
    exact ⟨fun ⟨w, m, e⟩ => ⟨_, m.1, _, m.2, by simpa [s] using e⟩, fun ⟨x, a, y, b, e⟩ => ⟨Fin.append x y, by simpa [s, -Fin.natAdd_eq_addNat, a, b] using e⟩⟩
  have m := isModule A.emb g
  obtain ⟨int, l⟩ := (proposition52 _ _ _ _ _ m).2.2.2 _ _ a s (.sum (.member _) (.member _))
  rw [show Family.measure _ ⊥ ⊤ = A.law g from Measure.ext fun W w => by
    rw [Spectrum.measure_apply m (Spectrum.tight_iff.1 (by simpa using Spectrum.spectral.tight (Spectrum.isModule m) Spectrum.member_self ∅))
      (Spectrum.tight_iff.1 (by simpa using Spectrum.spectral.tight (Spectrum.isModule m) Spectrum.member_self univ)) bot_le w]
    simp [Label.rk_eq _ w, label]; rfl] at int l
  have e : meet X Z =ᵐ[A.law g] fun t => rk X + rk Z - t ⟨n, a.map s⟩ := A.ae_of_forall (measurableSet_eq_fun (by fun_prop) (by fun_prop)) fun p => by
    rw [meet_jointType]; simp only [Amalgam.type, typeOver, Family.type, a, Term.eval, sup]; simp [n, -Nat.card_eq_fintype_card, ← toFin_inf]
  refine ⟨_, ?_, meet X Z, by fun_prop, by fun_prop, ((integrable_const _).sub int).congr e.symm, by simp, rfl⟩
  grw [integral_congr_ae e, integral_sub (integrable_const _) int, l]; simp only [a, Term.eval, sup]; simp [n, -Nat.card_eq_fintype_card, ← toFin_inf]

namespace Mean
variable {A} {φ ψ : Amalgam i (g.comp d) → ℝ} {x y c : ℝ}

omit [Complete N] [Complete L] [IsRich L] [IsRich M] in
theorem add : A.Mean φ x → A.Mean ψ y → A.Mean (fun p => φ p + ψ p) (x + y)
  | ⟨Φ, a, b, c, d, e⟩, ⟨Ψ, a', b', c', d', e'⟩ => ⟨Φ + Ψ, a.add a', b.add b', c.add c', by simp [*], by simp [integral_add c c', e, e']⟩

omit [Complete N] [Complete L] [IsRich L] [IsRich M] in
theorem mul (k : ℝ) : A.Mean φ x → A.Mean (fun p => k * φ p) (k * x)
  | ⟨Φ, a, b, c, d, e⟩ => ⟨(k * Φ ·), by fun_prop, by fun_prop, c.const_mul k, by simp [d], by rw [integral_const_mul, e]⟩

theorem unique : A.Mean φ x → A.Mean ψ y → (∀ p, φ p = ψ p) → x = y := by
  rintro ⟨Φ, -, a, -, b, rfl⟩ ⟨Ψ, -, c, -, d, rfl⟩ h
  exact integral_congr_ae (A.ae_of_forall (measurableSet_eq_fun a c) fun p => by rw [← b, ← d, h])

theorem abs_le_of_flat {ε} : A.Mean φ x → (∀ p, FlatExt p.right → |c - φ p| ≤ ε) → |c - x| ≤ ε := by
  rintro ⟨Φ, a, -, int, b, rfl⟩ h
  simpa [integral_sub (integrable_const c) int] using norm_integral_le_of_norm_le_const (μ := A.law g) (f := (c - Φ ·)) (C := ε)
    (ae_le_of_support (by fun_prop) continuous_const fun t m => by obtain ⟨p, rfl, f, -⟩ := A.exists_flat m; exact b p ▸ h p f)

theorem sum {α : Type} (s : Finset α) {φ : α → Amalgam i (g.comp d) → ℝ} {x : α → ℝ} (h : ∀ a, A.Mean (φ a) (x a)) : A.Mean (∑ a ∈ s, φ a ·) (∑ a ∈ s, x a) := by
  induction s using Finset.cons_induction with
  | empty => exact A.mean_const 0
  | cons a s _ ih => simpa only [Finset.sum_cons] using (h a).add ih

theorem tendsto {ψ : ℕ → Amalgam i (g.comp d) → ℝ} {y : ℕ → ℝ} (h : A.Mean φ x) (k : ∀ n, A.Mean (ψ n) (y n)) (b : ∀ n p, |ψ n p| ≤ c)
    (t : ∀ p, Tendsto (ψ · p) atTop (𝓝 (φ p))) : Tendsto y atTop (𝓝 x) := by
  obtain ⟨Φ, -, a, -, e, rfl⟩ := h
  choose Ψ _ m int v s using k
  rw [funext s]
  exact tendsto_integral_of_dominated_convergence (fun _ => c) (fun n => (int n).1) (integrable_const _)
    (fun n => A.ae_of_forall (measurableSet_le (m n).norm measurable_const) fun p => v n p ▸ b n p)
    (A.ae_of_forall (measurableSet_tendsto_fun m a) fun p => by simpa only [v, e] using t p)

end Mean
end Mod

theorem flatExt_ultrapower [Complete N] {I : Type} (h : FlatExt i) (𝒰 : Ultrafilter I) : FlatExt (i.upow 𝒰) := .of_mem fun S c V B o => by
  classical
  obtain ⟨U, u, inf⟩ := exists_infinite_sites
  choose b hb ob eb using fun n a => exists_ultralimit_on (o n a)
  choose r hr er using fun n (X : ElementIndices (FieldUltrapower 𝒰 K) n) => exists_ultralimit_eq X
  let name (m : I) : TypeOverField K V → TypeOverField (FieldUltrapower 𝒰 K) V := TermValueList.rename fun n => Sum.map (r n · m) id
  have lim {N : Lin} [Tensor N] {x : I → Family (ElementIndices (FieldUltrapower 𝒰 K)) N} {y : I → Family V N} (p : ∀ n a, HasLim (x · n a)) (q : ∀ n a, HasLim (y · n a)) :
      Tendsto (fun m => ((x m).join (y m)).type) 𝒰 (𝓝 (Family.join (fun n a => ulim 𝒰 (x · n a)) fun n a => ulim 𝒰 (y · n a)).type) := by
    convert (FieldUltraproduct.ultra 𝒰 fun _ => N).tendsto_type (B := fun m => (x m).join (y m)) (fun n => Sum.rec (p n · |>.out) (q n · |>.out)) using 3
    funext n a; cases a <;> rfl
  have e {N : Lin} [Sited N] (x : Family (ElementIndices K) N) (y : Family V N) (m) : name m (x.join y).type = (Family.join (fun n a => x n (r n a m)) y).type := by
    simp only [name, Family.rename_type]; congr; funext n a; cases a <;> rfl
  have t : Tendsto (fun m => name m (typeOver i (b · · m))) 𝒰 (𝓝 (typeOver (i.upow 𝒰) B)) := by
    simpa only [typeOver, e, ← SitedFieldEmbedding.uprod_ultralimit fun _ => i, er, eb] using! lim (x := fun m n a => i (r n a m)) (y := fun m => (b · · m)) (fun _ _ => inferInstance) hb
  have near (p : Finset _ × ℕ) (m) : ∃ C : Family V K, (∀ n a, On (MatrixExtension.hid '' U ∪ MatrixExtension.vis '' S) (C n a)) ∧
      ∀ k ∈ p.1, dist (name m (MatrixExtension.type (typeOver (.id K) C)) k) (name m (typeOver i (b · · m)) k) < 1 / (p.2 + 1) := by
    obtain ⟨_, ⟨C, o, rfl⟩, l⟩ := ((mem_closure_iff_frequently.1 (flatTypes_subset ((h.family (b · · m)).mem (fun _ _ => c) (ob · · m)) inf)).and_eventually
      ((eventually_all_finset p.1).2 fun k _ => Metric.tendsto_nhds.1 (((continuous_apply k).comp (TermValueList.continuous_rename fun n => Sum.map (r n · m) id)).tendsto _)
        (1 / (p.2 + 1)) (by positivity))).exists
    exact ⟨C, o, l⟩
  choose C oC near using near
  have : ∀ p n a, HasLim (C p · n a) := fun p n a => .of_on ((u.image _).union (c.image _)) (oC p · n a)
  refine isClosed_flatTypes.mem_of_tendsto (b := (atTop : Filter (Finset (Σ n, Term (SumIndex (ElementIndices (FieldUltrapower 𝒰 K)) V) n) × ℕ))) (f := fun p => MatrixExtension.type (typeOver (.id _) fun n a => ulim 𝒰 (C p · n a)))
    (tendsto_pi_nhds.2 fun k => Metric.tendsto_nhds.2 fun ε q => ?_) (.of_forall fun p => ?_)
  · obtain ⟨n, l⟩ := exists_nat_one_div_lt q
    filter_upwards [eventually_ge_atTop ({k}, n)] with p ⟨x, y⟩
    have s := lim (x := fun m n a => MatrixExtension.shift MatrixExtension.vis (r n a m)) (y := C p) (fun n a => by
      obtain ⟨T, c, o⟩ := HasLim.exists_on (r n a); exact .of_on (c.image _) fun m => MatrixExtension.on_shift _ (o m)) (this p)
    have shift (n a) : ulim 𝒰 (fun m => MatrixExtension.shift MatrixExtension.vis (r n a m)) = MatrixExtension.shift MatrixExtension.vis a := by
      obtain ⟨T, c, o⟩ := HasLim.exists_on (r n a)
      obtain ⟨g, e⟩ := Site.exists_extend c MatrixExtension.vis.injective.injOn
      simp [(MatrixExtension.isShift _).eq (o _) e, (MatrixExtension.isShift _).eq (er n a ▸ on_ultralimit (.of_forall o)) e, er]
    have ty {K : Lin} [Sited K] (C : Family V K) {W : ℕ → Type} (f : ∀ n, W n → ElementIndices K n) (k) : (MatrixExtension.type (typeOver (.id K) C)).rename (fun n => Sum.map (f n) id) k =
        (Family.join (fun n a => MatrixExtension.shift MatrixExtension.vis (f n a)) C).type ⟨_, k.2.shift MatrixExtension.vis⟩ := by
      rw [MatrixExtension.type_typeOver, typeOver, Family.rename_type, Family.type, Family.type, ← MatrixExtension.up.rk_eq (Term.eval _ (k.2.shift _)), ← MatrixExtension.eval_shift MatrixExtension.up_perm]
      congr; funext n a; cases a <;> rfl
    refine lt_of_le_of_lt (le_of_tendsto' (Tendsto.dist ?_ (tendsto_pi_nhds.1 t k)) fun m => (near p m k (x (by simp))).le) (lt_of_le_of_lt (by gcongr) l)
    have := ty (fun n a => ulim 𝒰 (C p · n a)) (fun _ => id) k
    simp only [Sum.map_id_id, MatrixExtension.type_typeOver] at this; rw [typeOver, Family.rename_type] at this
    rw [MatrixExtension.type_typeOver, show typeOver ((MatrixExtension.scalar _).comp (.id _)) (fun n a => MatrixExtension.up (ulim 𝒰 (C p · n a))) k = _ from this]
    simpa only [name, ty, shift] using! tendsto_pi_nhds.1 s _
  rw [MatrixExtension.type_typeOver]
  exact mem_flatTypes fun n a => On.mono (MatrixExtension.on_up (on_ultralimit (.of_forall (oC p · n a)))) fun _ => by simp

end SteinbergForms.Descent.Points
