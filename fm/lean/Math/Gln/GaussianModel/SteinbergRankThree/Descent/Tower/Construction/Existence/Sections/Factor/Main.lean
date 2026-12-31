import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Factor.NestedSections
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.Existence
import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Descent
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.EntropyBound
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.SectionDescent.Descent
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.NefDifference
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.ImposedConditions
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Factor.NestedSections
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Smoothing.Approximation

noncomputable section
namespace RankTwoForms.Hybrid.Factor₃
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Varieties
variable {K L : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {k : ℕ} {X P : ℕ → Sys (Fun K.k)}

theorem entropy_le {T : MovingFatPoint O B u} {y d Λ : ℝ} {p} (line : T.Line X) (r : (fam K u).Rational P) (big : (800 : ℝ) ≤ k) (lt : (y ^ 2)⁻¹ < B.radius) (y0 : k ^ 22 ≤ y)
    (weight : y⁻¹ ≤ B.radius * O.weight B) (sq : letI V := K.S.cls (O.prod B.members); Surf.dot V V ≤ k) (deg : O.degree B ≤ k) (d1 : 1 ≤ d)
    (var : O.variation ⟨B.members, (y ^ 2)⁻¹, p⟩ u P ≤ k ^ 9 / y) (thin : ∀ i, (fam K u).deg (T.jets X) i + (fam K u).deg P i ≤ d)
    (price : k ^ 7 * d ^ 2 ≤ Λ * O.weight ⟨B.members, (y ^ 2)⁻¹, p⟩) : ∀ᶠ n in 𝒩, ((T.jets X n * P n) ^ k).hull K.S.V.const Λ ≤ Λ / k := by
  have k1 : (1 : ℝ) ≤ k := by linarith
  have : 0 < y := y0.trans_lt' (by positivity)
  have le : B ≤ ⟨B.members, _, p⟩ := ⟨le_rfl, lt.le⟩
  have w := (T.small.mono le).weight_pos
  have j := line.rational_jets
  have l : 0 < Λ := pos_of_mul_pos_left (price.trans_lt' (by positivity)) w.le
  refine ((T.small.mono le).hull_le (ε := 1 / (14 * k)) (d := 3 * k * d) T.top ((j.mul r).pow k) ?_ (by positivity) fun i => ?_).mono fun n h => (h Λ l.le).trans ?_
  · have v := line.variation_jets le lt
    have := T.small.weight_pos; have := B.pos
    dsimp only at v
    grw [sq, ← weight] at v
    grw [Origin₃.variation_pow_le _ _ _ (j.mul r).over, Origin₃.variation_mul_le _ _ _ j.over r.over, v, var]
    field_simp
    linarith only [y0, Label.pow_gap (big.trans' (by norm_num)) 3 22, Label.pow_gap (big.trans' (by norm_num)) 11 22]
  · have := (Label.fst_le_norm _ i).trans (Surf.nef_cls (S := K.S) (O.prod B.members)).norm_le
    simp [Origin₃.degree] at deg
    grw [deg_pow (j.mul r), deg_mul j r, thin]
    dsimp only; nlinarith
  · generalize O.weight _ = x at w price ⊢
    field_simp
    linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by simp) big 2) (show 0 ≤ k ^ 5 * d ^ 2 by positivity), show 0 ≤ k ^ 5 * d ^ 2 by positivity]

theorem exists_nonempty (small : O.Small (rung B 0 1)) (jets : Label.HasJets₃ O B.members) {c : ℕ} (c0 : 0 < c) : ∃ e > 11, ∃ a ≥ e * 2, ∀ b ≥ a, ∃ C > 0, ∀ᶠ k : ℕ in atTop,
    ∀ {N L : Ground} (f : K.Hom N) (g : N.Hom L) {u G lam} {α : Type} [Finite α] (z : α → Centre N L) (l : α → ℕ) (R) (S : Set Site), Tendsto u 𝒩 atTop → Surf.Nef lam →
      (fam N u).NormLe G (c * k ^ b) → HasTerms ((fam N u).cls G) (fun _ => (k ^ b : ℝ) • lam) →
      (∀ {y : ℕ} (p : 0 < (y : ℝ)⁻¹), (y : ℝ)⁻¹ ≤ B.radius → y ∈ ({k ^ (11 * 2), k ^ (e * 2)} : Finset ℕ) → (O.map f).variation ⟨B.members, _, p⟩ u G ≤ c / √y) → (∀ a, (z a).toHom = g) →
      (∀ a, 0 < l a ∧ C * l a ≤ k ^ (8 + b)) → R < k → S.Infinite → Nonempty (Factor₃ (O.map f) z B l R u (g.cl lam) (k ^ (8 + b)) C k (k ^ 8) S) := by
  obtain ⟨C₂, jets⟩ := jets
  obtain ⟨C₃, mass⟩ := O.exists_le_weight B.members
  let E := Surf.dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members))
  have ge (x : ℝ) := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x
  refine ⟨22 * (C₃ + 1), by omega, 22 * (C₃ + 1) * 2 + 22 * C₂, by omega, fun b ab => ?_⟩
  obtain ⟨C, ⟨CE, Cc⟩, Cd, Cp⟩ := (((ge E).and (ge (2 * c))).and ((ge (O.degree B + 1)).and (eventually_ge_atTop (7 + (8 + b + 1) * 2 + 22 * (C₃ + 1) * 2 * C₃)))).exists
  refine ⟨C, by omega, ?_⟩
  filter_upwards [eventually_forall_ge_atTop.2 jets, ge 800, ge (9 * c), ge (O.degree B), ge E, ge B.radius⁻¹, ge (45 * rateConst * c ^ 2)]
    with k jets big kc deg kE radius rate N L f g u G lam α _ z l R S top nef norm terms var hom thick lt inf
  have k1 : (1 : ℝ) < k := by linarith
  have k0 : 0 < k := by omega
  have c1 : (1 : ℝ) ≤ c := mod_cast c0
  have β := B.pos
  have gap : (100 : ℝ) ≤ k := by linarith
  have r := norm.rational
  have ball {j : ℕ} (l : 0 < j) : (k ^ j : ℝ)⁻¹ ≤ B.radius := inv_le_of_inv_le₀ β (radius.trans (le_self_pow₀ k1.le l.ne'))
  have weight {x : ℝ} (p) (l : x ≤ B.radius) : x ^ C₃ ≤ (O.map f).weight ⟨B.members, x, p⟩ :=
    have s : O.Small ⟨B.members, x, p⟩ := small.mono ⟨le_rfl, by norm_num; linarith⟩
    (mass _ s rfl).trans_eq (s.proper.weight_map f).symm
  replace var (j) (l : j = 11 ∨ j = 22 * (C₃ + 1)) {x : ℝ} (p) (e : x = ((k ^ j : ℝ) ^ 2)⁻¹) : (O.map f).variation ⟨B.members, x, p⟩ u (G ^ k ^ 8) ≤ k ^ 8 * c / k ^ j := by
    subst e
    have := var (y := (k ^ j) ^ 2) (by positivity) (by push_cast; rw [← pow_mul]; exact ball (by omega)) (by rcases l with rfl | rfl <;> simp [← pow_mul])
    simp only [Nat.cast_pow] at this
    grw [Origin₃.variation_pow_le _ _ _ r.over, this, Real.sqrt_sq (by positivity), mul_div_assoc, Nat.cast_pow]
  have square : Surf.dot (N.S.cls ((O.map f).prod B.members)) (N.S.cls ((O.map f).prod B.members)) = E := by
    rw [O.prod_map, Balls.cls_map _ (O.fixed_prod _), Surf.IsChange.dot_cl]
  obtain ⟨F, box, fat⟩ := jets (k ^ 22) (Nat.le_self_pow (by simp) k) (by positivity) f (3 * c * k ^ 4 * k ^ b) top
    (Nat.le_mul_of_pos_left _ (by positivity) |>.trans' (by rw [← pow_mul]; exact Nat.pow_le_pow_right k0 (by omega)))
  have up_terms := hasTerms_up g r top terms
  let M : ℝ := k ^ (8 + b)
  have M0 : 0 < M := by positivity
  have counts : Counts u (c * M) (M ^ 2 / k / 5) (up g (F * G ^ k ^ 8)) (up g (G ^ k ^ 8)) := fun _ _ _ _ w t d p => by
    rw [map_mul, map_pow]
    refine (counts (e := (k ^ 2)⁻¹) (m := k ^ 8) top (normLe_up g norm) (box_up g box) (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ k1.le)) (by positivity)
      (le_of_eq (by push_cast; field_simp; ring)) (le_of_eq (by push_cast; field_simp; ring)) w t (d.trans_eq (by push_cast [M]; ring)) p).trans ?_
    push_cast [M, pow_add]; field_simp; linarith only [rate]
  have hull {Λ} (l : 0 ≤ Λ) : |(fam L u).hull (up g (F * G ^ k ^ 8)) Λ - min (M ^ 2 * Surf.dot (g.cl lam) (g.cl lam) / 2) Λ| ≤ M ^ 2 / k / 5 := by
    have one : (fam L u).cls (fun _ => (1 : Sys _) ^ 0) = 0 := cls_one
    have := counts (k := fun _ => 0) (c := 0) .one (by simp) (by rw [one, map_zero]; positivity) l
    have t := up_terms.smul (k ^ 8 : ℕ)
    rw [one, add_zero, show (fun _ : ℕ => (1 : Sys (Fun L.k)) ^ 0) = 1 from rfl, mul_one, map_pow, cls_pow (rational_up g r), vol_eq_dot, t.dot_eq top t] at this
    convert this using 4
    simp only [map_smul, Surf.dot_smul_left, Surf.dot_smul_right, M]; push_cast; ring
  have tame := box.even.normLe.mul (norm.pow (k ^ 8))
  have ρ0 : 0 < M ^ 2 / k / 5 := by positivity
  have imposes (a) (t : Fin (R + 1)) := eventually_colength_ball_le_weight (B := rung B R (t + 1))
    ((small.map f).mono ⟨le_rfl, by simp only [rung]; field_simp; norm_cast; omega⟩) (z a) top (thick a).1 ⟨_, tame⟩ (r.pow _) ((hom a).symm ▸ counts) (by
      have ⟨p, le⟩ := thick a
      rify at p le
      rw [O.degree_map]; change _ * O.degree B < _; nlinarith only [p, le, Cd, c1, M0]) ρ0
  obtain ⟨X, ⟨T, lines, d⟩, imposes, pad, swallows, width, few⟩ := (fat.and <| (eventually_all.2 fun a => eventually_all.2 (imposes a)).and <| (eventually_isPad_up g).and <|
    (eventually_swallows_sys_mul _ Rational.one.over).and <| (eventually_width_le_of_mem _ (ε := c * k ^ 4 * k ^ b) (by positivity)).and (tame.upperLe.late ρ0)).exists
  have thin : 9 * (c * k ^ 4 * k ^ b) ≤ M / k := by
    simp only [M, pow_add]; field_simp; linarith only [kc, Label.pow_gap gap 1 3]
  push_cast at d
  refine nonempty (T := T) (small.map f) rfl ?_ lines r box.even.rational hom (thick · |>.1) lt (mod_cast k1) (g.change.nef nef) inf (square.trans_le CE)
    ((normLe_up g norm).mono ?_) ?_ pad (by simpa using swallows) ((var 11 (by omega) _ (by push_cast; ring)).trans_lt (by field_simp; linarith only [kc, c1]))
    (fun a t => by simpa only [Imposes, mul_assoc X.sys, mul_div_cancel₀ _ (show (5 : ℝ) ≠ 0 by simp)] using imposes a t) (fun i => ⟨?_, by linarith only [d i, thin]⟩) ?_ (fun Λ l => ?_) ?_
  · grw [show (R + 1 : ℝ) ≤ k from mod_cast lt, ← ball (j := 21) (by simp)]; exact le_of_eq (by push_cast; ring)
  · push_cast [pow_add]; field_simp; exact Cc
  · convert up_terms using 2; rw [map_smul]; congr 1; push_cast [pow_add]; field_simp
  · rw [(X.box.mul box).even.deg_eq, Pi.add_apply]; push_cast
    linarith only [thin, width i (by simp), X.width_pos i]
  · have := (g.change.nef nef).dot_nonneg (g.change.nef nef)
    have := (abs_le.1 (hull (Λ := M ^ 2 * Surf.dot (g.cl lam) (g.cl lam) / 2) (by positivity))).1
    rw [min_self] at this; linarith only [this, ρ0]
  · have : (fam N u).dim (F * G ^ k ^ 8) ≤ M ^ 2 * Surf.dot (g.cl lam) (g.cl lam) / 2 + M ^ 2 / k / 5 := ciSup_le fun Λ => by
      grw [← hull_up g tame.1.over Λ.cast_nonneg, sub_le_iff_le_add'.1 (abs_le.1 (hull Λ.cast_nonneg)).2, min_le_left]
    rw [mul_assoc]; linarith only [this, few Λ l, ρ0]
  have line : T.Line (X.sys * F) := by simpa only [pow_zero, one_mul] using lines 0
  refine entropy_le (y := k ^ (22 * (C₃ + 1))) (d := k ^ (8 + b + 1)) (P := G ^ k ^ 8) (p := by positivity) line (r.pow _) big ?_ (pow_le_pow_right₀ k1.le (by omega)) ?_ (square.trans_le kE)
    ((O.degree_map _ f).trans_le deg) (one_le_pow₀ k1.le) ((var _ (.inr rfl) _ rfl).trans (by field_simp; linarith only [kc, c1])) (fun i => ?_) ?_
  · push_cast; rw [← pow_mul]; gcongr; omega
  · grw [← weight _ (by simpa using ball (j := 22) (by simp))]; exact le_of_eq (by push_cast; ring)
  · grw [deg_pow r, norm.upperLe.deg_le, d, pow_succ _ (8 + b)]
    have := thin.trans (div_le_self M0.le k1.le)
    have := mul_le_mul_of_nonneg_left (show (1 + c : ℝ) ≤ k by linarith) M0.le
    push_cast [M, pow_add] at *; linarith
  · grw [← weight _ (by rw [← pow_mul]; exact ball (by omega)), inv_pow, le_mul_inv_iff₀ (by positivity)]
    simp only [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ k1.le Cp

instance : Factors₃ where
  out {F} O D ε n n' e := by
    classical
    obtain ⟨B₀, small⟩ := O.eventually_small.exists
    obtain ⟨E, h⟩ := eventually_atTop.1 ((exists_smooth₃ O n n' e).and ((Label.eventually_hasJets₃ O).and (eventually_ge_atTop B₀.members)))
    filter_upwards [eventually_ge_atTop ⟨E, _, half_pos B₀.pos⟩] with B ⟨m, r⟩
    obtain ⟨⟨c, c0, smooth⟩, jets, le⟩ := h _ m
    replace small : O.Small (rung B 0 1) := small.mono ⟨le, by norm_num at r ⊢; linarith⟩
    obtain ⟨j, j0, a, a0, h⟩ := exists_nonempty small jets (c := 2 * c) (by omega)
    obtain ⟨C, C0, h⟩ := h (a * c) (Nat.le_mul_of_pos_right _ c0)
    refine ⟨8 + a * c, by omega, C, C0, ?_⟩
    filter_upwards [h, (tendsto_pow_atTop (n := a) (by omega)).eventually smooth, eventually_ge_atTop c] with k h smooth big
    have mem {j} (p : j ≠ 0) (l : j ≤ a) : k ^ j ∈ Finset.Icc c (k ^ a) := Finset.mem_Icc.2 ⟨big.trans (Nat.le_self_pow p k), Nat.pow_le_pow_right (by omega) l⟩
    obtain ⟨lam, nef, near, ⟨G⟩⟩ := smooth {k ^ (11 * 2), k ^ (j * 2)} (Finset.insert_subset (mem (by simp) (by omega)) (Finset.singleton_subset_iff.2 (mem (by omega) a0)))
      (k ^ (a * c)) (by simp [pow_mul])
    refine ⟨G.u, lam, k ^ 8, Nat.le_self_pow (by simp) k, G.pos, G.top, nef, near, fun f g α _ z l R S => h f g z l R S G.top (f.change.nef nef)
      ((normLe_up f G.norm).mono (by simp [mul_assoc])) (by simpa only [map_smul] using hasTerms_up f G.norm.1 G.top G.terms) fun {y} p r l => ?_⟩
    exact ((small.mono (B' := ⟨B.members, _, p⟩) ⟨le_rfl, by norm_num; linarith⟩).variation_map G.top f G.norm.1.over).trans_le
      ((G.variation p l).trans (by grw [Finset.card_le_two]; simp [mul_comm]))

end RankTwoForms.Hybrid.Factor₃
