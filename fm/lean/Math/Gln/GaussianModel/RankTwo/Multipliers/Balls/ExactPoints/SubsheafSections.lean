import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.MeanIncrements
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.Specialisations
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules

noncomputable section
namespace RankTwoForms.Exact
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf Set

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {ι κ I : Type} [Finite ι] [Finite κ] {R U : Set Site} {ξ : S.SystemClass₂} {J J' Y : (Fun k).Sub ι}
  {N A M B : (Fun k).Sub Unit} {θ : ℝ}

theorem poles_mul (kn : S.V.const N) (km : S.V.const M) (sa : S.V.Subsheaf A) (sb : S.V.Subsheaf B) (n : On R N) (a : On R A) (m : On Rᶜ M) (b : On Rᶜ B) :
    S.poles (N ⊓ M ⊓ (A ⊔ B)) = exc M B • S.poles (N ⊓ A) + exc N A • S.poles (M ⊓ B) := by
  rw [poles_kernel (Class.inf _ kn km) (Class.sup _ sa.1 sb.1), poles_kernel kn sa.1, poles_kernel km sb.1, excess_inf_sup_of_on_compl₂ n a m b, ← sys_mul n a m b]
  obtain p | p := (exc_nonneg N A).eq_or_lt'
  · simp [p]
  obtain q | q := (exc_nonneg M B).eq_or_lt'
  · simp [q]
  rw [cls_mul (fixed_sys.2 ⟨kn, sa.1, p, Class.inf _ (subsheaf_const kn) sa⟩) (fixed_sys.2 ⟨km, sb.1, q, Class.inf _ (subsheaf_const km) sb⟩)]
  module

variable (S) in
theorem exists_packing [Nonempty ι] (r : R.Countable) (J Y : (Fun k).Sub ι) : ∃ Φ : (Fun k).Sub (ι ⊕ Unit), IsPacking Φ ∧ S.V.const Φ ∧ On Rᶜ Φ ∧ Indep J Φ ∧ Indep Y Φ := by
  obtain ⟨Φ, p, c⟩ := S.V.packings ι
  obtain ⟨U, u, j, y⟩ := Site.exists_large ((eventually_on J).and (eventually_on Y))
  obtain ⟨g, o⟩ := exists_on_compl (r.union u) Φ
  exact ⟨_, p.perm g, S.V.const.perm_mem g c, by sites, by sites, by sites⟩

theorem poles_pow (kn : S.V.const N) (sa : S.V.Subsheaf A) (y : S.V.Subsheaf Y) (r : R.Countable) (n : On R N) (a : On R A) (o : On Rᶜ Y) :
    S.poles (N.pow ι ⊓ (A.pow ι ⊔ Y)) = (Nat.card ι - rk Y) • S.poles (N ⊓ A) + exc N A • S.poles Y := by
  cases isEmpty_or_nonempty ι
  · have e (X : (Fun k).Sub ι) : X = ⊥ := eq_bot_iff.2 fun x _ => by simp [Subsingleton.elim x 0]
    rw [e (_ ⊓ _), e Y]; simp
  obtain ⟨Φ, p, c, f, -, i⟩ := exists_packing S r Y Y
  have e := poles_mul (B := pack Φ Y) kn (Class.top _) sa (Class.pack _ (subsheaf_const c) y) n a (by sites) (by sites)
  rw [inf_top_eq, top_inf_eq] at e
  rw [poles_pack p c (Class.inf _ (Class.pow _ (subsheaf_const kn)) (Class.sup _ (Class.pow _ sa) y)) (by sites), p.packs.pack_inf,
    p.packs.pack_sup (Indep.base (by sites)) i.base, p.packs.pack_pow (by sites), p.packs.pack_pow (by sites), Lin.Sub.pow_unit, Lin.Sub.pow_unit, e,
    poles_pack p c y i, excess_of_ge₂ le_top, p.rk_pack i]
  have : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  match_scalars <;> (try simp) <;> field_simp

variable (S R) in
structure Term where
  (source kernel : (Fun k).Sub Unit)
  (price unit shift : ℝ)
  mem : S.V.const source
  on_source : On R source
  on_kernel : On R kernel
  nonneg : 0 ≤ price
  pos : 0 < unit

namespace Term
variable (t : Term S R)

def growth (θ : ℝ) (J Y : (Fun k).Sub ι) : ℝ := (rawHull S.V.const (θ * t.price) (J ⊓ t.source.pow ι) (Y ⊔ t.kernel.pow ι) - exc J Y * t.shift) / t.unit

def sections (Y : (Fun k).Sub ι) : (Fun k).Sub ι := minimiser S.V.const (2 * t.price) (t.source.pow ι) (Y ⊔ t.kernel.pow ι)

theorem two_nonneg : 0 ≤ 2 * t.price := mul_nonneg two_pos.le t.nonneg

theorem on_sections (y : On U Y) : On (U ∪ R) (t.sections Y) := on_minimiser t.two_nonneg (by sites [t.on_source]) (by sites [t.on_kernel])

theorem sections_perm {g} (h : ∀ s ∈ R, (g : Equiv.Perm Site) s = s) : t.sections (perm g Y) = perm g (t.sections Y) := by
  simp [sections, perm_minimiser (S.V.const.pow t.mem) t.two_nonneg, On.fixed t.on_source h, On.fixed t.on_kernel h]

theorem sections_le {Z : (Fun k).Sub κ} {f : Mat ι κ} (l : Y ≤ Z.comap f) : t.sections Y ≤ (t.sections Z).comap f :=
  minimiser_le_comap (Class.pow _ t.mem) (Class.pow _ t.mem) t.two_nonneg (pow_le_comap _ f)
    (sup_le (l.trans (comap_mono _ le_sup_left)) ((pow_le_comap _ f).trans (comap_mono _ le_sup_right)))

end Term

structure IsCurve (ξ : S.SystemClass₂) (l : Filter I) (t : I → Term S R) : Prop where
  countable : R.Countable
  out {N A : (Fun k).Sub Unit} {θ : ℝ} : S.V.const N → S.V.Subsheaf A → On Rᶜ N → On Rᶜ A → θ ∈ Icc 1 2 →
    Tendsto (fun j => (t j).growth θ N A) l (𝓝 (dot ξ (S.poles (N ⊓ A))))

theorem exists_isCurve (n : Nef ξ) (u : U.Countable) : ∃ (R : _) (I : Type) (l : Filter I) (t : I → Term S R), Disjoint U R ∧ l.NeBot ∧ IsCurve ξ l t := by
  classical
  obtain ⟨R, r, d, room⟩ := exists_room u
  have (j : Finset (Sys (Fun k)) × ℕ) : ∃ t : Term S R, ∀ Z ∈ j.1, S.Fixed Z → ∀ θ ∈ Icc 1 2,
      |((sys t.source t.kernel * Z).raw S.V.const (θ * t.price) / Z.rank - t.shift) / t.unit - dot ξ (S.cls Z)| ≤ 1 / (j.2 + 1) := by
    obtain ⟨P, p, Λ, l, t, t0, c, h⟩ := exists_curve n j.1 (Nat.one_div_pos_of_nat (n := j.2))
    obtain ⟨N, A, T, c', d, n, a, rfl⟩ := P.exists_off u
    obtain ⟨g, -, s⟩ := room T c' d
    exact ⟨⟨perm g N, perm g A, Λ, t, c, by simpa using p, On.mono (On.image n g) s, On.mono (On.image a g) s, l, t0⟩, by rwa [sys_perm]⟩
  choose t h using this
  refine ⟨R, _, atTop ×ˢ atTop, t, d, inferInstance, r, fun {N A θ} kn sa n a i => ?_⟩
  have e (j) : (t j).growth θ N A = ((sys (t j).source (t j).kernel * sys N A).raw S.V.const (θ * (t j).price) - exc N A * (t j).shift) / (t j).unit := by
    simp [Term.growth, sys_mul (t j).on_source (t j).on_kernel n a, inf_comm, sup_comm]
  simp only [e, poles_kernel kn sa.1, dot_smul_right]
  obtain p | p := (exc_nonneg N A).eq_or_lt'
  · refine tendsto_const_nhds.congr fun j => ?_
    rw [← Sys.rank_mul_hull (Sys.source_mem_mul (by simpa using (t j).mem) (by simpa)) (mul_nonneg (zero_le_one.trans i.1) (t j).nonneg)]
    simp [p]
  have := squeeze_zero' (.of_forall fun _ => abs_nonneg _) (((eventually_ge_atTop {sys N A}).prod_inl atTop).mono fun j m =>
    h j _ (m (Finset.mem_singleton_self _)) (fixed_sys.2 ⟨kn, sa.1, p, Class.inf _ (subsheaf_const kn) sa⟩) θ i) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)
  exact ((tendsto_iff_norm_sub_tendsto_zero (E := ℝ).2 this).const_mul _).congr fun j => by rw [Sys.rank_sys]; field_simp

namespace IsCurve
variable {l : Filter I} {t : I → Term S R} (h : IsCurve ξ l t) (kj : S.V.const J) (sy : S.V.Subsheaf Y) (oj : On Rᶜ J) (oy : On Rᶜ Y)
include h kj sy oj oy

theorem tendsto_growth (i : θ ∈ Icc 1 2) : Tendsto (fun j => (t j).growth θ J Y) l (𝓝 (dot ξ (S.poles (J ⊓ Y)))) := by
  have z (j) := mul_nonneg (zero_le_one.trans i.1) (t j).nonneg
  cases isEmpty_or_nonempty ι
  · have e (X : (Fun k).Sub ι) : X = ⊥ := eq_bot_iff.2 fun x _ => by simp [Subsingleton.elim x 0]
    simpa [e J, Term.growth, unnormalisedHull_eq_zero S.V.const.bot (z _) bot_le, excess_eq_zero₂.2 bot_le] using tendsto_const_nhds
  obtain ⟨Φ, p, c, f, a, b⟩ := exists_packing S h.countable J Y
  rw [poles_pack p c (Class.inf _ (subsheaf_const kj) sy) (by sites), p.packs.pack_inf, dot_smul_right]
  refine ((h.out (Class.pack _ c kj) (Class.pack _ (subsheaf_const c) sy) (by sites) (by sites) i).const_mul _).congr fun j => ?_
  have := (t j).on_source; have := (t j).on_kernel
  have e := Pairs.hull_pack (N := J ⊓ (t j).source.pow ι) (A := Y ⊔ (t j).kernel.pow ι) (z j) p.packs c
  rw [p.packs.pack_inf, p.packs.pack_sup b.base (Indep.base (by sites)), p.packs.pack_pow (by sites), p.packs.pack_pow (by sites),
    Pairs.hull_inf_pow (Q := packBase Φ) S.rich (z j) (Indep.base (by sites)) (Indep.base (by sites)) (Class.packBase _ c), p.rk_base] at e
  have : (0 : ℝ) < Nat.card ι := mod_cast Nat.card_pos
  rw [Term.growth, Term.growth, e, p.excess_pack_eq_div_card a b]; field_simp

theorem tendsto_sections : Tendsto (fun j => (exc (J ⊓ (t j).source.pow ι) ((t j).sections Y) - exc J Y * (t j).shift) / (t j).unit) l
    (𝓝 (dot ξ (S.poles (J ⊓ Y)))) := by
  have a := h.tendsto_growth kj sy oj oy (θ := 2) (by simp)
  have b (θ) := h.tendsto_growth (θ := θ) (Class.top _) sy (Class.top _) oy
  have c := a.sub (((b 2 (by simp)).sub (b 1 (by simp))).const_mul 2)
  rw [sub_self, mul_zero, sub_zero] at c
  refine c.squeeze a (fun j => ?_) fun j => ?_ <;> simp only [Term.growth, ← sub_div, mul_div_assoc', div_le_div_iff_of_pos_right (t j).pos, top_inf_eq, one_mul]
  · have : _ ≤ exc _ ((t j).sections Y) + _ := rawHull_le_excess_minimiser (X := J ⊓ (t j).source.pow ι) (S.V.const.pow (t j).mem) (t j).nonneg
    linarith
  · exact sub_le_sub_right ((isMinimiser (S.V.const.pow (t j).mem) (t j).two_nonneg _).excess_le_rawHull (Class.inf _ kj (Class.pow _ (t j).mem)) inf_le_right) _

theorem tendsto_excess₂ (kj' : S.V.const J') (oj' : On Rᶜ J') (lo : J ≤ J') (hi : J' ≤ J ⊔ Y) :
    Tendsto (fun j => exc (J' ⊓ (t j).source.pow ι) ((t j).sections Y ⊔ J ⊓ (t j).source.pow ι) / (t j).unit) l
      (𝓝 (dot ξ (S.poles (J' ⊓ Y)) - dot ξ (S.poles (J ⊓ Y)))) := by
  refine ((h.tendsto_sections kj' sy oj' oy).sub (h.tendsto_sections kj sy oj oy)).congr fun j => ?_
  have : exc J' Y = exc J Y := by rw [exc, exc, show J' ⊔ Y = J ⊔ Y by order]
  rw [Hulls.exc_sup_eq_sub_of_le (inf_le_inf_right _ lo), this]; ring

end IsCurve
end RankTwoForms.Exact
