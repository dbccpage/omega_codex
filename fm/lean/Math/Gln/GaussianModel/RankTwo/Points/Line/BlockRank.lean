import Gln.GaussianModel.RankTwo.Points.Line.Balanced
import Gln.GaussianModel.RankTwo.Points.Line.MemberDirections
import Gln.GaussianModel.RankTwo.GenericSurface.GenericLimit.FarLines
import Gln.GaussianModel.MaassForms.Variety.Degree.HighPowers

noncomputable section
namespace RankTwoForms.Points.Line
open GaussianFoundations Maass Lattices Planes Filter Topology Real Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

theorem spread_sup {α : Type} {T : α → Set Site} {X X' : α → L.Sub Unit} {η t D v : ℝ} (d : Pairwise fun a b => Disjoint (T a) (T b)) (o : ∀ a, On (T a) (X a))
    (o' : ∀ a, On (T a) (X' a)) (r : ∀ a, 1 - rk (X a) = 1 / 2) (b : ∀ a, Bdl (X' a)) (near : ∀ a, dist (X' a) (X a) = η) (margin : ∀ a, SlopesGe 0 ⊥ (X' a) t)
    (s : ∀ a, Degree.Spread (slopes (X' a) ⊤) D v) (S : Finset α) :
    SlopesGe 0 ⊥ (S.sup X') t ∧ dist (S.sup X') (S.sup X) ≤ ((1 + 2 * η) ^ #S - 1) * (1 / 2) ^ #S ∧ Degree.Spread (slopes (S.sup X') ⊤) (#S * D) (#S * v) := by
  refine ⟨by simpa using SlopesGe.finsetSup (s := S) (fun a _ => margin a) fun a _ => isSubbundlePair_bot (b a), ?_⟩
  induction S using Finset.cons_induction with
  | empty =>
    rw [sup_empty, slopes_eq (m := .dirac 0) (isSubbundlePair_top Bdl.bot) (MeasureTheory.integrable_dirac (by simp)) (by simp [h0_neutral])]
    exact ⟨by simp, MeasureTheory.integrable_dirac (by simp), MeasureTheory.integrable_dirac (by simp), by simp, by simp⟩
  | cons a S n h =>
    have u := on_compl_sup d o n
    have u' := on_compl_sup d o' n
    rw [sup_cons, sup_cons, card_cons, (adds_quot_quot (b a) (Bdl.finsetSup fun a _ => b a) (On.indep_compl (o' a) u')).slopes_eq]
    refine ⟨?_, by simpa [add_mul, add_comm] using (s a).conv h.2⟩
    have x := dist_sup_pow (On.indep_compl (o' a) u') (On.indep_compl (o a) u')
    have y := dist_sup_pow (On.indep_compl (o a) u').symm (On.indep_compl (o a) u).symm
    simp only [Lin.Sub.pow_unit, near, r, sup_comm _ (X a)] at x y
    have : 1 - rk (S.sup X') ≤ (1 + 2 * η) ^ #S * (1 / 2) ^ #S := by linarith [corank_sup d o r S, abs_le.1 ((abs_rk_sub_le ..).trans h.1)]
    have p : 0 ≤ η := near a ▸ dist_nonneg
    grw [dist_triangle _ (X a ⊔ S.sup X'), x, y, h.1, this]; apply le_of_eq; ring

theorem balanced_sup {X : L.Sub Unit} {T : Set Site} {k : ℕ} {p : Fin k → Equiv.Perm Site} {u b P : ℝ} (o : On T X) (half : rk X = 1 / 2)
    (d : Pairwise fun a b => Disjoint (p a '' T) (p b '' T)) (hk : 0 < k) (hu : 0 < u) (hb : 0 < b) (b1 : b ≤ 1) (hP : 0 ≤ P)
    (hi : tiltHt (b ^ 2 * k * u) X ≤ (1 / 2 + b ^ 3 / 18) * u) (lo : (1 / 2 - b ^ 3 / 18) * u ≤ tiltHt (b ^ 2 * k * u / 2) X) :
    Balanced (univ.sup fun a => perm (p a) X) ((1 / 2) ^ k) (k * u) ((8 + P) * b * (k * u)) (P * (k * u)) := by
  set Λ := b ^ 2 * k * u with eΛ
  have l : 0 < Λ := by positivity
  obtain ⟨X', x, o', min⟩ := exists_tiltHt' l.le X
  have s := isSubbundlePair_top x
  have err := dist_of_tiltHt l.le x min
  have mono := tiltHt_mono (half_pos l).le (half_le_self l.le) X
  obtain ⟨D, D0, le, mean, sp⟩ := Degree.exists_spread l.le ((slopesGe_iff_ae s).1 (slopesGe_top _)) ((slopesLe_iff_ae s).1 (slopesLe_of_tiltHt l.le min ⊤))
  rw [integral_slopes s, slopes_univ s, ht_top, rk_top, Nat.card_unique, Nat.cast_one] at mean
  have ⟨Dlo, Dhi⟩ : (1 - b) * u ≤ D ∧ D ≤ (1 + b) * u := by
    have ⟨a, c⟩ := abs_le.1 (half ▸ abs_rk_sub_le X' X)
    constructor <;> linarith [mul_le_mul_of_nonneg_left a D0, mul_le_mul_of_nonneg_left c D0, mul_le_mul_of_nonneg_right le (dist_nonneg (x := X') (y := X)),
      mul_le_mul_of_nonneg_right (pow_le_of_le_one hb.le b1 three_ne_zero) hu.le]
  have small : 2 * k * (2 * dist X' X) ≤ b := le_of_mul_le_mul_left (a := b ^ 2 * u) (by nth_rw 1 [eΛ] at err; linarith [show 0 < b ^ 3 * u by positivity]) (by positivity)
  obtain ⟨margin, near, sp⟩ := spread_sup d (fun a => On.image o (p a)) (fun a => On.image (o' _ o) (p a)) (by norm_num [half]) (fun _ => (subbundle_perm_iff _).2 x)
    (fun _ => Emb.dist_eq ..) (fun a => by simpa using (slopesGe_of_tiltHt l.le min).perm (isSubbundlePair_bot x) (p a)) (fun a => by simpa [← slopes_perm (p a) s] using sp) univ (t := -Λ) (D := D) (v := Λ * D)
  have rank := corank_sup d (fun a => On.image o (p a)) (q := 1 / 2) (by norm_num [half]) univ
  have s : IsSubbundlePair (univ.sup fun a => perm (p a) X') ⊤ := isSubbundlePair_top (Bdl.finsetSup fun _ _ => (subbundle_perm_iff _).2 x)
  rw [card_fin] at near sp rank
  grw [Degree.one_add_pow_le (by positivity) (small.trans b1), add_sub_cancel_left, small] at near
  have hr : (0 : ℝ) < (1 / 2) ^ k := by positivity
  generalize (1 / 2 : ℝ) ^ k = r, (univ.sup fun a => perm (p a) X) = A, (univ.sup fun a => perm (p a) X') = A' at margin near sp rank s hr
  have ⟨rlo, rhi⟩ : (1 - b) * r ≤ rk (⊤ : L.Sub Unit) - rk A' ∧ rk (⊤ : L.Sub Unit) - rk A' ≤ (1 + b) * r := by
    rw [rk_top, Nat.card_unique, Nat.cast_one]; constructor <;> linarith [abs_le.1 ((abs_rk_sub_le ..).trans near)]
  have unit : 0 ≤ (1 - b) * (b * k * u * r) := mul_nonneg (by linarith) (by positivity)
  constructor
  · have mean := sp.mean
    rw [MeasureTheory.integral_sub (integrable_slopes s) (MeasureTheory.integrable_const _), integral_slopes s, MeasureTheory.integral_const, slopes_univ s, ht_top, sub_zero, sub_eq_zero] at mean
    grw [tiltHt_le (by positivity) s.1, mean, smul_eq_mul, near, rhi, Dhi]; linarith [show 0 ≤ b * k * u * r by positivity]
  intro Z z
  have tail : h1 A' ⊤ (-(k * ((1 - b) * u))) ≤ 2 * b * k * u * ((1 + 1) * r) := by
    have := sp.integral_abs (s := 2 * b * k * u) (by positivity) (by grw [Dhi, show 1 + b ≤ 4 by linarith, eΛ]; linarith)
    grw [← Degree.h0_add_h1 s, slopes_univ s, rhi, ← h0_nonneg s, zero_add, show 1 + b ≤ 1 + 1 by linarith] at this
    exact (h1_anti s (by gcongr)).trans this
  have := Degree.le_ht (Class.top _) s (isSubbundlePair_top z) margin (k * ((1 - b) * u))
  have b0 := sub_nonneg.2 b1
  grw [tail, ← rlo, excess_triangle₄ Z A A', excess_triangle₄ A' A Z, excess_le_dist₂ A A', excess_le_dist₂ A' A, dist_comm A, near, near, eΛ] at this
  have := exc_nonneg Z A
  have := exc_nonneg A Z
  linarith [show 0 ≤ b * k * u * (exc Z A + (7 + P + (1 - b)) * exc A Z + (1 + P + b + b * (1 - b)) * r) by positivity]

theorem UnitDegree.uniform {Y : Rules W} (u : UnitDegree Y) {δ : ℝ} (p : 0 < δ) : ∀ᶠ Λ in atTop, ∀ K : Set G, IsCompact K → ∀ᶠ l in farLegs, ∀ B ∈ K,
    ∀ᶠ ζ : ℕ in atTop, |tiltHt (Λ * (l.1 * log ζ)) (Y.val (direction B l ζ)) - 1 / 2 * (l.1 * log ζ)| ≤ δ * (l.1 * log ζ) := by
  filter_upwards [u _ (half_pos p), eventually_gt_atTop 0] with Λ u o K c
  refine c.induction_on (by simp) (fun _ _ s h => h.mono fun _ h B m => h B (s m)) (fun _ _ h k => (h.and k).mono fun _ h B m => m.elim (h.1 B) (h.2 B)) fun B _ => ?_
  have : ∀ᶠ B' in 𝓝 B, Λ * √(Y.C * Lattices.move (B' * B⁻¹)) < δ / 2 :=
    (((continuous_move.comp (continuous_mul_const B⁻¹)).const_mul Y.C).sqrt.const_mul Λ).continuousAt.eventually_lt continuousAt_const (by simpa)
  refine ⟨_, nhdsWithin_le_nhds this, ?_⟩
  filter_upwards [u B, farLegs_ordered 1] with l u le B' (near : _ < _)
  filter_upwards [u, (tendsto_log.const_mul_atTop l.1.pos).eventually_gt_atTop 0] with ζ u pos
  rw [show Y.val (onLine B l ζ) = Y.val (direction B l ζ) from Y.val_eq (by simpa using! Near.upper_nat (B := B) (α := 0) (s := l.1) (w := l.2) (by simpa using le) ζ),
    div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, abs_le] at u
  grw [← show dist (Y.val (direction B l ζ)) (Y.val (direction B' l ζ)) ≤ √(Y.C * Lattices.move (B' * B⁻¹)) from
    le_sqrt_of_sq_le (Y.dist_near (by simpa [direction] using Near.of_move (P := direction B l ζ) (B' * B⁻¹)))] at near
  generalize Y.val (direction B l ζ) = X, Y.val (direction B' l ζ) = X' at u near
  have t := tiltHt_le_add (L := L) (κ := Unit) (mul_pos o pos).le
  rw [abs_le]; constructor <;> linarith [t X X', dist_comm X' X ▸ t X' X, mul_le_mul_of_nonneg_right near.le pos.le]

theorem _root_.RankTwoForms.Presurface.Realises.unitDegree {Ω : Lin} [Tensor Ω] {S : Presurface Ω} {Y : Coordinate W} (R : S.Realises Y) : UnitDegree Y.toRules := by
  intro ε p
  have one : S.member 1 = S.coord := S.act.one_apply _
  obtain ⟨e, h⟩ := GaussianFoundations.Expr.exists_gen R.toMembers.base.toClass (fun _ : Equiv.Perm Site × Letter => Unit) (1, none, 1)
  have f : S.Formula (perm 1 (S.member 1)) := Class.adjoin_self _ (allCopies S.member) (1, 1)
  filter_upwards [R.degree f ε p] with Λ d B
  simpa [Members.Realises.eval, Members.Realises.generic, h, allCopies, Members.letter, one, S.ht_coord, Rules.letter, Letter.problem, Member.problem] using! d e B

theorem UnitDegree.rank_power {Y : Rules W} (u : UnitDegree Y) (R : ℝ) {γ : ℝ} (g : 0 < γ) : ∀ᶠ k : ℕ in atTop, ∃ h > 0, ∀ K : Set G, IsCompact K →
    ∀ᶠ l in farLegs, ∀ B ∈ K, ∀ {Q : Width τ} [Q.Linear] (F : Frame W Q) (κ : Type) [Finite κ] (p : Fin k → Equiv.Perm Site) {α : Type} {S : Finset α} {c ε} {v d : ℝ},
      d * Q.scale = k * l.1 → (Pairwise fun a b => Disjoint (p a '' Y.sites) (p b '' Y.sites)) → (∀ a, Disjoint (p a '' Y.sites) F.sites) →
      Jets S c ε (h * l.2 / Q.scale) → (∀ j ∈ S, Y.ex (direction B l (c j)) ≤ limitEx Y (direction B l (c j)) + h) →
      ∑ j ∈ S, ε j ≤ R * d → γ * d ≤ v → v ≤ R * d → v ≤ Nat.card κ →
      |2 ^ k * rankOn F.toActs κ v ⊤ (fun z => univ.sup fun a => perm (p a) (Y.val (direction B l z))) S c ε - min (∑ j ∈ S, ε j) (v + d)| ≤ γ * d := by
  set ρ := |R| + 1 with eρ
  have hρ : 1 ≤ ρ := by simp [ρ]
  obtain ⟨ξ, p, o⟩ := exists_between (show 0 < min 1 (γ / (100 * ρ)) by positivity)
  obtain ⟨o, small⟩ := lt_min_iff.1 o
  rw [lt_div_iff₀ (by positivity)] at small
  obtain ⟨b, hb, b1⟩ := exists_between (show 0 < min 1 (ξ ^ 3 * ρ / (8 + 3 * ρ / ξ)) by positivity)
  obtain ⟨b1, tiny⟩ := lt_min_iff.1 b1
  rw [lt_div_iff₀' (by positivity)] at tiny
  have lim := tendsto_natCast_atTop_atTop.const_mul_atTop (pow_pos hb 2)
  have u := u.uniform (show 0 < b ^ 3 / 18 by positivity)
  filter_upwards [lim.eventually u, (lim.atTop_div_const two_pos).eventually u, eventually_gt_atTop 0] with k hi lo hk
  obtain ⟨h, root, hh, hξ⟩ : ∃ h, k * (8 * Y.C ^ 2) * √h < ξ ^ 2 ∧ h ∈ Set.Ioc 0 ξ :=
    (((Continuous.continuousAt (by fun_prop)).eventually_lt continuousAt_const (by simp; positivity)).filter_mono nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT p)).exists
  refine ⟨h, hh, fun K c => ?_⟩
  filter_upwards [hi K c, lo K c, farLegs_ordered 1] with l hi lo le B m Q _ F κ _ q α S c ε v d deg disj off J ex mass vlo vhi fit
  have s := l.1.pos; have w := l.2.pos
  replace le : (l.2 : ℝ) ≤ l.1 := by simpa using le
  have σ : 0 < Q.scale := (div_pos_iff_of_pos_left (mul_pos hh w)).1 J.pos
  have hd : 0 < d := pos_of_mul_pos_left (by rw [deg]; positivity) σ.le
  set A := fun z => univ.sup fun a => perm (q a) (Y.val (direction B l z))
  set r : ℝ := (1 / 2) ^ k
  have hr : 0 < r := by positivity
  have oA (z) : On F.sitesᶜ (A z) := Class.finsetSup _ fun a _ => On.compl (On.image (Y.on _) _) (off a).symm
  have rank (z) : rk (⊤ : L.Sub Unit) - rk (A z) = r := by
    simpa only [card_fin, rk_top, Nat.card_unique, Nat.cast_one] using corank_sup disj (fun a => On.image (Y.on (direction B l z)) (q a)) (q := 1 / 2) (by norm_num [Y.rk_val]) univ
  have target (z) : exc ⊤ (A z) = r := (excess_of_ge₂ le_top).trans (rank z)
  have one (P) : (1 : Member).problem P = P := by simp [Member.problem, Problem.on_self]
  have reg (z) (e : Y.ex (direction B l z) ≤ limitEx Y (direction B l z) + h) : Regular W A (h * l.2 / Q.scale * Q.scale) (ξ ^ 2 * r) z := by
    have := regular_product Y (B := B) (z := z) disj w (fun _ => fits_one le) hh fun _ => by rwa [one]
    simp only [product, Rules.member, one, Fintype.card_fin] at this
    exact this.mono (by positivity) (div_mul_cancel₀ _ σ.ne').le (by grw [root]; simp [r, div_eq_mul_inv])
  have bal : ∀ᶠ ζ : ℕ in atTop, Balanced (A ζ) r (d * (Q.scale * log ζ)) (ξ ^ 3 * (ρ * d) * (Q.scale * log ζ)) (3 * ρ / ξ * d * (Q.scale * log ζ)) := by
    filter_upwards [hi B m, lo B m, (tendsto_log.const_mul_atTop s).eventually_gt_atTop 0] with ζ hi lo pos
    rw [div_mul_eq_mul_div] at lo
    rw [← mul_assoc _ ρ, mul_assoc _ d, mul_assoc _ d, ← mul_assoc d, deg, mul_assoc (k : ℝ)]
    exact (balanced_sup (P := 3 * ρ / ξ) (Y.on _) (Y.rk_val _) disj hk pos hb b1.le (by positivity) (by linarith [abs_le.1 hi]) (by linarith [abs_le.1 lo])).mono
      hr.le (by grw [tiny]) (by positivity) le_rfl
  have thin : h * l.2 / Q.scale ≤ ξ * (ρ * d) := by
    grw [div_le_iff₀ σ, ← hρ, one_mul, mul_assoc, deg, hξ, le, ← show (1 : ℝ) ≤ k from mod_cast hk, one_mul]
  have size : R * d + d ≤ ρ * d := by rw [eρ]; nlinarith [le_abs_self R]
  obtain ⟨T, -, good⟩ := exists_ex_le Y (fits_one le) B hh
  have lower := le_rankOn F κ σ (Class.top _) oA (fun _ => le_top) J (by simpa only [rank] using tendsto_const_nhds) (fun j m => reg _ (ex j m))
    (T.finite_toSet.infinite_compl.mono fun z m => reg z (by simpa only [one] using good z m)) (H := ρ * d) (v := v)
    (bal.frequently.mono fun ζ b => b.mono hr.le le_rfl (by positivity) (by rw [← mul_assoc 3]; gcongr ?_ * _ * _; exact le_div_self (by positivity) p o.le))
    hd.le (by positivity) (by grw [pow_le_of_le_one p.le o.le three_ne_zero, ← vlo, ← small]; linarith [show 0 < ξ * ρ * d by positivity]) fit (by linarith) o.le thin le_rfl
  have upper := bezout F κ (M := ρ * d) (x := ξ * (ρ * d)) (v := v) (d := (d + ξ ^ 3 * (ρ * d)) * r) σ (Class.top _) oA J (by linarith) (fun j m => ⟨reg _ (ex j m), (target _).le⟩)
    (by positivity) hr.le ((mul_pos g hd).le.trans vlo) (by positivity) (Λ := 3 * ρ / ξ * d) (by field_simp; linarith) (bal.frequently.mono fun ζ b => b.le.trans_eq (by ring))
  grw [thin, pow_le_of_le_one p.le o.le three_ne_zero, show 3 * ρ / ξ * d * (ξ ^ 2 * r) = 3 * ξ * ρ * d * r by field_simp] at upper
  have most := rankOn_le_mass F (κ := κ) (v := v) (c := c) (Class.top _) oA J.nonneg
  simp only [target, ← sum_mul] at most
  have pos : 0 < ξ * ρ * d * r := by positivity
  grw [← small, show (2 : ℝ) ^ k = r⁻¹ by simp [r], abs_sub_le_iff, sub_le_comm, le_min_iff, sub_le_comm (b := r⁻¹ * _), le_inv_mul_iff₀ hr]
  simp only [sub_le_iff_le_add, inv_mul_le_iff₀ hr]
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

end RankTwoForms.Points.Line
