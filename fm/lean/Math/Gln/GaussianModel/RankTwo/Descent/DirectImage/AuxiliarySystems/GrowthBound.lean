import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.TameSystems.Basic
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.Main

namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Lin.Sub Hulls Filter Topology

theorem tiltHt_le_of_span {L : Lin} [World L] {M M' K : L.Sub Unit} {Λ : ℝ} (m : Neutral M) (k : Neutral K) (l : 0 ≤ Λ) (A) :
    tiltHt Λ (M ⊓ A) ≤ tiltHt Λ (M' ⊓ A) + Λ * (exc M (M' ⊔ K) + 2 * exc K A) := by
  have d (X Y : L.Sub Unit) : dist X (X ⊓ Y) = exc X Y := by rw [dist_eq_excess_add_excess, excess_inf_right_of_le₂ le_rfl, excess_eq_zero₂.2 inf_le_left, add_zero]
  have a := tiltHt_le_add l (M ⊓ A) (M ⊓ A ⊓ (M' ⊔ K ⊓ A))
  have b := (excess_mono₃ (inf_le_left (a := M) (b := A)) le_rfl).trans (excess_triangle₄ M (M' ⊔ K) (M' ⊔ K ⊓ A))
  have c := (le_add_of_nonneg_right (exc_nonneg ..)).trans (excess_submodular₄ M' M' K (K ⊓ A))
  rw [excess_inf_right_of_le₂ le_rfl, excess_eq_zero₂.2 (le_refl M')] at c
  rw [d, inf_assoc, ← inf_sup_assoc_of_le _ inf_le_right, inf_comm M (_ ⊔ _), inf_comm A] at a
  linear_combination a + Λ * (b + c) + tiltHt_inf_neutral l m (M' ⊓ A ⊔ K ⊓ A) + tiltHt_sup_le l (M' ⊓ A) (K ⊓ A) + tiltHt_le_dist l k (K ⊓ A) + Λ * d K A

theorem exists_bounded_term {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {T Q : Sys Ω} {μ c ε : ℝ} (r : k.Rich) (t : T.Over k F) (q : Q.Over k F)
    (m0 : 0 < μ) (c0 : 0 < c) (e : 0 < ε) (flat : 3 / 4 * μ ≤ T.hull k μ) (few : (T * Q).hull k (c / ε * μ) ≤ c * μ) :
    ∃ P Z : Sys Ω, (P.IsSub k T ∧ 1 / 2 * T.rank ≤ P.rank) ∧ Z.IsSub k Q ∧ (1 - 4 * ε) * Q.rank ≤ Z.rank ∧ Z.size ≤ 4 * c * Q.rank ∧ Sys.Incl k (4 * ε) Z Q ∧
      ∀ h : Height k F, ∀ Λ ≥ 0, h.tilt (P * Q) Λ ≤ h.tilt (P * Z) Λ + 6 * ε * Λ := by
  obtain ⟨M, A, rfl⟩ := T.exists_rep
  obtain ⟨R, cr, m, a⟩ := Sys.exists_sites M A
  obtain ⟨N, B, T, ct, d, n, b, rfl⟩ := Q.exists_off cr
  obtain ⟨km, fa, t⟩ := Sys.over_sys.1 t
  obtain ⟨kn, fb, q⟩ := Sys.over_sys.1 q
  have l : 0 ≤ c / ε * μ := by positivity
  obtain ⟨K, min, o⟩ : ∃ K, IsMinimiser k (c / ε * μ) (M ⊓ N) (A ⊔ B) K ∧ On (R ∪ T) K :=
    ⟨_, isMinimiser (k.inf km kn) l (A ⊔ B), on_minimiser l (by sites) (by sites)⟩
  rw [sys_mul_of_disjoint d m a n b, Sys.hull_sys, excess_inf_sup_of_on_compl₂ m a (by sites) (by sites), div_le_iff₀ (by positivity), min.eq] at few
  rw [Sys.hull_sys, le_div_iff₀ t] at flat
  obtain ⟨P, U, kp, ku, lp, lu, ru, u, p, cost, span⟩ := exists_spanning (u := 4 * c * exc N B) (δ := ε * (exc M A * exc N B)) r ct cr d km kn min.mem m n
    o (by positivity) (by positivity)
  replace p := p R m o
  have share : exc K (A ⊔ B) ≤ ε * (exc M A * exc N B) := le_of_mul_le_mul_left (a := c / ε * μ)
    (((le_add_of_nonneg_left (exc_nonneg ..)).trans few).trans_eq (by field)) (by positivity)
  have half : 1 / 2 * exc M A ≤ exc P A := le_of_mul_le_mul_left (a := 4 * c * exc N B * μ)
    (by linear_combination 4 * c * exc N B * flat.trans (rawHull_le m0.le kp) + cost + few + exc_nonneg (P ⊓ N) K + mul_nonneg l (exc_nonneg K (A ⊔ B))) (by positivity)
  have p0 : 0 < exc P A := by linarith
  have e₁ := excess_inf_sup_of_on_compl₂ (N' := N) (A' := B) p a (by sites) (by sites)
  have e₂ := excess_inf_sup_of_on_compl₂ (A' := B) p a u (by sites)
  have rank : (1 - 4 * ε) * exc N B ≤ exc U B := le_of_mul_le_mul_left (by
    linear_combination excess_triangle₄ (P ⊓ N) (P ⊓ U ⊔ K) (A ⊔ B) + span + excess_sup_eq_add₅ (P ⊓ U) (A ⊔ B) K + share +
      excess_mono₃ (le_refl (P ⊓ U)) (le_sup_left (a := A ⊔ B) (b := K)) - e₁ + e₂ + 4 * ε * exc N B * half) p0
  refine ⟨sys P A, sys U B, ⟨Sys.isSub_sys kp lp A, by simpa only [Sys.rank_sys]⟩, Sys.isSub_sys ku lu B, by simpa, by simp [ru],
    Sys.incl_sys lu (by rw [dist_self]; positivity) (by linarith), fun h Λ l => ?_⟩
  have fp := h.le kp; have fn := h.le kn; have fu := h.le ku; have fk := h.le min.mem
  have key := tiltHt_le_of_span (M' := h.emb (P ⊓ U)) (h.neutral (k.inf kp kn)) (h.neutral min.mem) l (h.emb (A ⊔ B))
  rw [← h.excess_mul_tilt_eq_tiltHt (k.inf kp kn) (F.sup fa fb) l, ← h.excess_mul_tilt_eq_tiltHt (k.inf kp ku) (F.sup fa fb) l, ← PHom.map_sup _ (F.inf fp fu) fk,
    PartialRankEmbedding.exc_apply_apply _ (F.inf fp fn) (F.sup (F.inf fp fu) fk), PartialRankEmbedding.exc_apply_apply _ fk (F.sup fa fb), e₁, e₂] at key
  rw [sys_mul_of_disjoint d p a n b, sys_mul p a u (by sites)]
  have := h.tilt_nonneg (sys (P ⊓ U) (A ⊔ B)) l
  exact le_of_mul_le_mul_left (by
    linear_combination key + Λ * (span + 2 * share) + 6 * ε * Λ * exc N B * half +
      exc P A * h.tilt (sys (P ⊓ U) (A ⊔ B)) Λ * excess_mono₃ lu (le_refl B)) (mul_pos p0 q)

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {T Q Z : ∀ n, Sys (Ω n)} {κ : I → ℝ} {c d : ℝ}

theorem exists_bounded {a} (t : 𝓕.IsPad T κ a) (q : 𝓕.Over Q) (few : ∀ Λ ≥ 0, 𝓕.hullIn (T * Q) κ Λ ≤ c) :
    ∃ Z C, 𝓕.Over Z ∧ (∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ C * (Z n).rank) ∧ 𝓕.Incl Z Q ∧ (𝓕.Rational Z → 𝓕.Rational Q ∧ ∀ i, 𝓕.deg Q i ≤ 𝓕.deg Z i) := by
  have v0 := Finset.prod_pos (s := .univ) fun i _ => t.pos i
  have full := t.full
  have r := t.box.even.rational
  generalize ∏ i, a i = v at v0 full
  obtain ⟨C, C0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.atTop_mul_const v0).eventually_gt_atTop c)).exists
  have flat := Stable.eventually_le_hull (c := 3 / 4 * v) r.over t.unit_pos v0.le (by linarith)
  have term (ε) (e : 0 < ε) := (r.over.and <| q.and <| flat.and <|
    Stable.eventually_hull_le (Λ := C / ε * v) (r.over.mul q) t.unit_pos (by positivity) ((few _ (by positivity)).trans_lt lt)).mono fun n h =>
      exists_bounded_term (𝓕.term n).rich h.1 h.2.1 (mul_pos v0 (t.unit_pos n)) C0 e (by simpa only [mul_assoc] using h.2.2.1) (by simpa [mul_assoc] using h.2.2.2)
  obtain ⟨ε, -, lim, h⟩ := exists_slow_pos term
  obtain ⟨P, h⟩ := skolem.1 h
  obtain ⟨Z, h⟩ := skolem.1 h
  have p := (r.of_share one_half_pos (h.mono fun _ h => h.1)).1
  have half : ∀ᶠ n in 𝓕.𝒰, (Z n).IsSub (𝓕.const n) (Q n) ∧ 1 / 2 * (Q n).rank ≤ (Z n).rank := by
    filter_upwards [h, lim.eventually_le_const (u := 1 / 8) (by simp)] with n h l using ⟨h.2.1, by nlinarith [h.2.2.1, (Q n).rank_nonneg]⟩
  refine ⟨Z, 8 * C, q.sub one_half_pos half, ?_, fun δ e => ?_, fun z => ?_⟩
  · filter_upwards [h, half] with n h l using by linear_combination h.2.2.2.1 + 8 * C * l.2
  · filter_upwards [h, lim.eventually_le_const (div_pos e four_pos)] with n h l using h.2.2.2.2.1.mono (by linarith)
  obtain ⟨x, le⟩ := (p.over.mul q).rational (a := 𝓕.deg (P * Z)) fun i Λ => by
    refine (le_of_tendsto_of_tendsto ((p.over.mul q).tendsto_tilt i Λ.cast_nonneg) (((p.mul z).over.tendsto_tilt i Λ.cast_nonneg).add (lim.const_mul (6 * Λ : ℝ)))
      (h.mono fun n h => ?_)).trans (by simpa using (p.mul z).tilt_le i Λ)
    have u := 𝓕.unit_pos n
    exact (div_le_iff₀ u).2 ((h.2.2.2.2.2 _ _ (by positivity)).trans_eq (by simp only [Pi.mul_apply]; field))
  replace x := (mul_comm P Q ▸ x).of_mul q p.over
  exact ⟨x, fun i => by simpa [deg_mul p x, deg_mul p z] using le i⟩

theorem deg_le_of_growth (z : 𝓕.Over Z) (size : ∀ᶠ n in 𝓕.𝒰, (Z n).size ≤ c * (Z n).rank)
    (h : ∃ᶠ t in atTop, ∃ G, (𝓕.Box G fun _ => t) ∧ 𝓕.hull (G * Z) (2 * t ^ 2) ≤ (t + d) ^ 2) : 𝓕.Rational Z ∧ ∑ i, 𝓕.deg Z i ≤ 2 * d := by
  have vol : 𝓕.vol 𝓕.rulings = 1 := by simp [vol_eq_dot]
  have key (ε) (e : 0 < ε) := Growth.dot_le_growth (Λ := 2) (q := 2 * d + ε) rfl 𝓕.nef_rulings one_pos (by simp) z size (by simp [vol]) <| h.mp <| by
    filter_upwards [(tendsto_id.atTop_mul_const e).eventually_ge_atTop (d ^ 2)] with t (l : _ ≤ t * ε) ⟨G, g, h⟩
    exact ⟨G, one_mul G ▸ Growth.HasRoots.one.coversLines g fun W _ Λ w l => by simp [w.hull_eq l, w.cls_eq, vol_eq_dot, dot_ruling, degree_ruling, mul_comm],
      by simp [g.cls_eq, rulings], by rw [vol]; linarith⟩
  have r := (key 1 one_pos).1
  exact ⟨r, le_of_forall_pos_le_add fun ε e => by rw [Fin.sum_univ_two, ← dot_rulings_cls r, dot_apply]; exact (key ε e).2⟩

end RankTwoForms.Descent.Image
