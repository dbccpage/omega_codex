import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.UniformAuxiliarySystem
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.UniformLimitsOfTests
import Gln.GaussianModel.RankTwo.Algebraicity.Gauss.LargerPairings

noncomputable section
namespace RankTwoForms.Algebraicity₂.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset

variable {L F A A' : Ground} {κ : Type} [Finite κ] {Λ ε η : ℝ} {a : Fin 2 → ℝ} {X : Sys (Fun F.k)} {f : F.Hom A} {f' : F.Hom A'}

theorem exists_hull_test (N : F.k.Sub Unit) (o : 1 ≤ Λ) (e : 0 < ε) (m : ℕ) [NeZero m] : ∃ (β : Type) (_ : Fintype β) (j : β → Fin m) (Z : _) (c : ℝ),
    0 ≤ c ∧ c * Fintype.card β ≤ Λ ∧ Z ≤ N.right β ∧ (∀ S, On S N → On S Z) ∧ ∀ {A : Ground} (f : F.Hom A) {Y v}, Fun.Samples ε Y v → (∀ a, dist (rk (v a)) (rk Y) < ε) →
      |c * exc (f.emb Z) (.pi fun i => v (j i)) - rawHull (Fun.const _).range Λ (Fun.const _ (f.emb N)) Y| ≤ (2 + 3 * Λ) * ε := by
  obtain ⟨β, _, j, Z, c, c0, hi, le, on, h⟩ := exists_test (Fin m) N o e
  refine ⟨β, _, j, Z, c, c0, hi, le, on, fun {A} f Y v s r => ?_⟩
  have lo := h f.emb (δ := 0) (A := ⊤) (v := fun _ => ⊤) (by simp [Spans])
  have k := h f.emb (δ := 2 * ε) (A := Y) (v := v) (by
    have e : Fun.map (.id _) Y = Y := by obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; simp
    have := Fun.Samples.spans (R := Y) (v := v) s (.id A.k) ⊤ (1 : Mat Unit Unit)
    simp only [e, Lax.map_top, top_inf_eq, Lin.Sub.map_one] at this
    exact this)
  rw [monotoneHull, unnormalisedHull_eq_zero (SitedFieldEmbedding.range_self ..) (by linarith) le_top, show (Lin.Sub.pi fun _ => ⊤) = ⊤ by ext; simp] at lo
  simp only [sup_top_eq, rk_top, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_unit, mul_one, Nat.cast_one] at lo
  have p := sum_le_card_nsmul univ (fun i => rk (v (j i))) (rk Y + ε) fun i _ => by linarith [(abs_sub_lt_iff.1 (r (j i))).1]
  have q := card_nsmul_le_sum univ (fun i => rk (v (j i))) (rk Y - ε) fun i _ => by linarith [(abs_sub_lt_iff.1 (r (j i))).2]
  rw [card_univ, nsmul_eq_mul] at p q
  rw [abs_le] at lo k ⊢
  rw [exc, rk_pi]; unfold monotoneHull at k
  constructor
  · linear_combination k.1 + c * p + ε * hi + mul_nonneg (rk_nonneg Y) (sub_nonneg.2 hi) + e.le
  · linear_combination k.2 + c * q + ε * hi + mul_nonneg (sub_nonneg.2 (rk_le_one Y)) (sub_nonneg.2 hi) + lo.1

theorem load_lift (f : F.Hom A) {N : F.k.Sub Unit} {B Y} {P : Set Site} (n : On P N) (b : On P B) (y : On Pᶜ Y) (l : 0 ≤ Λ) :
    load (lift f (sys (Fun.const _ N) B)) Λ Y = rawHull (Fun.const _).range Λ (Fun.const _ (f.emb N)) (Fun.map f.emb B ⊔ Y) / exc (Fun.const _ N) B := by
  rw [← (Fun.map f.emb).excess_hom_eq, lift_sys, show Fun.map f.emb (Fun.const _ N) = Fun.const _ (f.emb N) by simp, load_sys (f.emb.on n) ((Fun.map f.emb).on b) y l]

theorem Rises.load_le {y y'} (h : Rises η f f' y y') (p : 0 ≤ η) (x : X.Over F.S.V.const F.S.V.field) (o : 1 ≤ Λ) :
    load (lift f' X) Λ (ulim _ y') ≤ load (lift f X) Λ (ulim _ y) + Λ * η := by
  obtain ⟨S, c, s, big, le⟩ := h.le
  obtain ⟨U, u, on⟩ := GaussianFoundations.exists_on (ulim (hyperfilter ℕ) y)
  obtain ⟨U', u', on'⟩ := GaussianFoundations.exists_on (ulim (hyperfilter ℕ) y')
  obtain ⟨N, B, P, -, d, n, b, field, pos, rfl⟩ := exists_copy x (c.union (u.union u'))
  have l : 0 ≤ Λ := by linarith
  rw [load_lift f n b (by sites) l, load_lift f' n b (by sites) l, div_add' _ _ _ pos.ne']
  gcongr
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt e (4 + 6 * Λ + Λ * η)
  obtain ⟨a, _, oa, rfl⟩ := exists_ultralimit_on b
  have k {A : Ground} (f : F.Hom A) {y : ℕ → A.k.Sub Unit} (h : A.S.V.field (ulim _ y)) : ∀ᶠ m in atTop, ∀ᶠ z : Fin m → ℕ in Fun.tuples m,
      letI Y := Fun.map f.emb (ulim _ a) ⊔ ulim _ y
      (Fun.Samples δ Y fun i => f.emb (a (z i)) ⊔ y (z i)) ∧ ∀ i, dist (rk (f.emb (a (z i)) ⊔ y (z i))) (rk Y) < δ := by
    have e : Fun.map f.emb (ulim _ a) ⊔ ulim _ y = ulim _ fun n => f.emb (a n) ⊔ y n := by simp
    rw [e]
    exact (F.S.eventually_samples (f := f.emb) (e ▸ Class.sup _ (Surf.fieldOver_map field) (f.change.field_eq ▸ h)) d0).mono fun m h =>
      h.and (Fun.eventually_forall (Metric.tendsto_nhds.1 (tendsto_rk_ultralimit _ fun n => f.emb (a n) ⊔ y n) δ d0))
  obtain ⟨m, m0, i, j⟩ := ((eventually_ne_atTop 0).and ((k f h.subsheaf.1).and (k f' h.field))).exists
  obtain ⟨z, i, i', good⟩ := (i.and (j.and (Fun.eventually_forall
    (((tendsto_exc_ultralimit (hyperfilter ℕ) (fun _ => N) a).eventually_le_const (lt_add_of_pos_right _ d0)).and big)))).exists
  have : NeZero m := ⟨m0⟩
  obtain ⟨β, _, j, Z, c, c0, hi, sub, oZ, test⟩ := exists_hull_test N o d0 m
  have b := le β (fun i => z (j i)) N (fun i => a (z (j i))) Z sub (fun _ => (good _).2) (by sites) (fun i => by have := oa (z (j i)); sites) (oZ _ (by sites))
  have r := sum_le_card_nsmul univ (fun i => exc N (a (z (j i)))) (exc (Fun.const _ N) (ulim _ a) + δ) fun i _ => (good _).1
  rw [card_univ, nsmul_eq_mul] at r
  linear_combination (abs_le.1 (test f i.1 i.2)).2 + (abs_le.1 (test f' i'.1 i'.2)).1 + c * b + c * η * r + η * (exc (Fun.const _ N) (ulim _ a) + δ) * hi + small.le

theorem exists_near_formula (f : F.Hom A) {Y : (Fun A.k).Sub κ} (y : A.S.V.field Y) (e : 0 < ε) :
    ∃ (n : ℕ) (b : A.k.Sub (Fin n)) (R g : _), F.S.V.field R ∧ dist Y (Spot.formula ⟨A, f, b⟩ R g) ≤ ε := by
  rw [f.change.field_eq] at y
  simp only [Spot.formula]
  exact exists_formula y e

theorem Spot.field_formula {ι : Type} [Finite ι] (p : Spot F κ) {R} (r : F.S.V.field R) (g : Mat κ ι) : p.A.S.V.field (p.formula R g) :=
  p.f.change.field_eq ▸ Class.map _ (Class.inf _ (Surf.fieldOver_const _ _) (Surf.fieldOver_map r))

theorem Rises.stable_le {y y'} (h : Rises η f f' y y') (p : 0 ≤ η) (x : X.Over F.S.V.const F.S.V.field) (pos : ∀ i, 0 < a i) (l : 0 < Λ) :
    stable f' X a Λ (ulim _ y') ≤ stable f X a Λ (ulim _ y) + Λ * η := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 + 4 * Λ)
  obtain ⟨_, b, R, g, r, near⟩ := exists_near_formula f h.subsheaf.1 d
  obtain ⟨_, b', R', g', r', near'⟩ := exists_near_formula f' h.field d
  obtain ⟨T, κ, t, k, o, pad⟩ := exists_uniform_pad x (Class.prod _ r r') (g.comp .fst + g'.comp .snd) pos l d
  have sum {A : Ground} (f : F.Hom A) (b b') : (Fun.const _ (Lin.Sub.prod b b') ⊓ Fun.map f.emb (R.prod R')).map (g.comp .fst + g'.comp .snd) =
      Spot.formula ⟨A, f, b⟩ R g ⊔ Spot.formula ⟨A, f, b'⟩ R' g' := by
    ext; simp only [Spot.formula, Lax.map_prod, Lin.Sub.mem_map, Lin.Sub.mem_inf, Lin.Sub.mem_prod, Lin.Sub.mem_sup, Mat.add_app, Mat.comp_app, Mat.pull_app, exists_exists_and_eq_and]
    exact ⟨fun ⟨_, ⟨b, r⟩, e⟩ => ⟨_, ⟨b.1, r.1⟩, _, ⟨b.2, r.2⟩, e⟩, fun ⟨x, p, y, q, e⟩ => ⟨Sum.elim x y, ⟨⟨p.1, q.1⟩, p.2, q.2⟩, e⟩⟩
  have bot {A : Ground} (f : F.Hom A) {n} (R g) : Spot.formula (κ := Fin n) (ι := Unit) ⟨A, f, ⊥⟩ R g = ⊥ := by simp [Spot.formula]
  have u := (abs_sub_le_iff.1 (pad f (b.prod ⊥))).1
  have u' := (abs_sub_le_iff.1 (pad f' (.prod ⊥ b'))).2
  simp only [sum, bot, sup_bot_eq, bot_sup_eq] at u u'
  have a := (abs_sub_le_iff.1 (abs_load_sub_le (over_lift f t) (mul_pos l k).le (ulim _ y) (Spot.formula ⟨A, f, b⟩ R g))).1
  have a' := (abs_sub_le_iff.1 (abs_load_sub_le (over_lift f' t) (mul_pos l k).le (ulim _ y') (Spot.formula ⟨A', f', b'⟩ R' g'))).2
  have s := stable_le_add f x pos l.le (Spot.field_formula ⟨A, f, b⟩ r g) h.subsheaf.1
  rw [dist_comm] at s
  linear_combination (norm := exact le_of_eq (by field)) u + u' + κ⁻¹ * (a + a' + h.load_le p t o) + s + 2 * Λ * (near + near') + small.le +
    stable_le_add f' x pos l.le h.field (Spot.field_formula ⟨A', f', b'⟩ r' g')

theorem exists_testable (d : L.Hom F) {R : (Fun L.k).Sub κ} {U : Set Site} (x : X.Over F.S.V.const F.S.V.field) (r : L.S.V.field R) (g) (u : U.Countable)
    (pos : ∀ i, 0 < a i) (l : 0 < Λ) (e : 0 < ε) : ∃ (φ : _) (P : Set Site), Testable d φ ∧ P.Countable ∧ Disjoint U P ∧
      ∀ p : Spot F κ, On Pᶜ p.b → |φ p - stable p.f X a Λ ((p.restrict d).formula R g)| ≤ ε := by
  obtain ⟨T, c, t, k, o, h⟩ := exists_uniform_pad x (d.change.field_eq ▸ Surf.fieldOver_map r) g pos l e
  obtain ⟨S, s, on⟩ := GaussianFoundations.exists_on R
  obtain ⟨N, B, P, count, off, n, b, field, rank, rfl⟩ := exists_copy t (u.union s)
  refine ⟨_, P, (((testable_monotoneHull d N field r g o).add (testable_rk d r g (-(Λ * c * (1 - rk B))))).add (.const (-(Λ * c * rk B)))).mul
    (c := (exc (Fun.const _ N) B * c)⁻¹) (by positivity), count, by sites, fun p q => (h p.f p.b).trans_eq' ?_⟩
  have y : On Pᶜ ((p.restrict d).formula R g) := Class.map _ (Class.inf _ ((Fun.const _).on q) ((Fun.map _).on (by sites)))
  have i : Indep (Fun.map p.f.emb B) ((p.restrict d).formula R g) := by have := (Fun.map p.f.emb).on b; sites
  rw [show (Fun.const _ p.b ⊓ Fun.map p.f.emb (Fun.map d.emb R)).map g = (p.restrict d).formula R g by obtain ⟨R, _, rfl⟩ := exists_ultralimit_eq R; simp [Spot.formula],
    load_lift p.f n b y (by positivity), monotoneHull, i.rk_sup, Emb.rk_eq]
  congr 2; field

end RankTwoForms.Algebraicity₂.Gauss
