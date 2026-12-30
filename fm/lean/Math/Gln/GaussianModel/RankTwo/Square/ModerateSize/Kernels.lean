import Gln.GaussianModel.RankTwo.Square.ModerateSize.SizeBounds
import Gln.GaussianModel.RankTwo.Square.ModerateSize.PolynomialValues

noncomputable section
namespace RankTwoForms.Square.Sized
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Moderate Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] [Q.Taylor] [Q.Kernels]

theorem kernel : ∃ C : ℕ, ∀ (ι : Type) [Finite ι] {P} (F : Q.Factor) {ξ : Posn} {ℓ h G : ℝ}, Θ.field ≤ P → ℓ ∈ Ioc 0 1 → h ∈ Ioc 0 G → Nat.card ι + 2 ≤ G →
    F.width⁻¹ ≤ G → exp |ξ.1| ≤ G → Q.Sized P G⁻¹ (G ^ C) fun t => (F.K (strip (t + ξ) ℓ h)).pow ι := by
  obtain ⟨c, pc, hc⟩ := exists_ht_strip Q
  refine (exists_pow fun G => 4 * boxDim * G ^ 4 + 2 * (G * ((exp 1 * G + c * G ^ 2 * G) * G))).imp fun C hC ι _ P F ξ ℓ h G le ⟨l, l1⟩ ⟨p, ph⟩ n w g => ?_
  have two : 2 ≤ G := le_trans (by simp) n
  have card : Nat.card ι ≤ G := by linarith
  have most : 4 * boxDim * G ^ 4 ≤ G ^ C := le_trans (le_add_of_nonneg_right (by positivity)) (hC G two)
  have big : 2 * G ^ 4 ≤ G ^ C := le_trans (by gcongr; linarith [two_le_boxDim]) most
  have big' : 2 * (G * ((exp 1 * G + c * G ^ 2 * G) * G)) ≤ G ^ C := le_trans (le_add_of_nonneg_left (by positivity)) (hC G two)
  have a := ((IsFn.K_strip F ℓ p.le le).add_const ξ).pow (κ := ι)
  have k : Continuous fun t => F.K (strip (t + ξ) ℓ h) := by simpa [add_comm] using F.continuous_K_shift (φ := strip ξ ℓ h) (by profile)
  have := F.width_pos
  refine .of_ht a (by fun_prop) (one_le_pow₀ (by linarith)) (fun t => ?_) (fun {s t} _ d => ?_) fun {t} _ => ?_
  · obtain ⟨b, e⟩ := hc F (t + ξ) ℓ h l.le l1 p.le
    refine ⟨P.pow (le (F.K_mem _)), by in_class, le_add_of_nonneg_of_le (by positivity) ?_⟩
    grw [ht_pow b, e, ← big', Prod.fst_add, exp_add, le_abs_self ξ.1, g, w, card, ph]; linarith
  · grw [dist_pow, dist_eq_excess_add_excess, excess_strips_le F l.le l1 p.le, excess_strips_le F l.le l1 p.le, norm_sub_rev (t + ξ), add_sub_add_right_eq_sub, ← two_mul, d, ← most,
      div_eq_mul_inv, w, ph, card]
    field_simp; norm_num
  · refine le_of_tendsto (lim_drift a (by positivity) t) (Q.eventually_regular.mono fun x r => ?_)
    grw [Lax.map_pow, Lax.map_pow, dist_pow, add_right_comm, dist_red_K F r l.le p.le (by positivity), Prod.fst_add, neg_add, exp_add, neg_le_abs ξ.1, g, w, l1, ← big, card, exp_neg]
    field_simp; rfl

variable [Q.FarImages] [Q.Interpolation]

theorem lattice : ∃ C ≥ 2, ∀ {ι : Type} [Finite ι] {P} {A B : Posn → L.Sub ι} {ε H}, Θ.field ≤ P → Q.Sized P ε H A → Q.Sized P ε H B → Nat.card ι + 2 ≤ H →
    H⁻¹ ≤ ε → Q.Sized P ((C : ℕ) * ε) (H ^ C) (fun t => A t ⊓ B t) ∧ Q.Sized P (C * ε) (H ^ C) fun t => A t ⊔ B t := by
  obtain ⟨C, k⟩ := closed Q
  refine ⟨2 * C + 2, by simp, fun {ι _ P A B ε H} l a b n e => ?_⟩
  have two : 2 ≤ H := le_trans (by simp) n
  obtain ⟨i, j⟩ := k (κ := ι) l (a.prod b l) (by rw [Nat.card_sum]; push_cast; linarith)
    (le_add_of_nonneg_of_le a.nonneg (le_trans (by gcongr; linarith) e))
  have m {A : Posn → L.Sub ι} (a' : Q.Sized P (C * (ε + ε)) ((H + H) ^ C) A) := a'.mono (η := (2 * C + 2 : ℕ) * ε) (G := H ^ (2 * C + 2))
    (by push_cast; linarith [a.nonneg]) (by grw [show H + H ≤ H ^ 2 by nlinarith, ← pow_mul]; gcongr <;> linarith)
  refine ⟨?_, by simpa only [Lin.Sub.sup_eq_map] using m (i _)⟩
  convert m (j (.pair 1 1)) using 2; ext; simp

theorem values : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {P} {F : Q.Factor} {U : L.Sub ι} {ℓ h G : ℝ} (c : Cancel F.sites ⊥ (F.T (ℓ * h))), Θ.field ≤ P → c.In Neutral →
    P U → Bdl U → On c.newᶜ U → Fits F ℓ h → ℓ ≤ 1 → Nat.card ι + 2 ≤ G → ht U + F.width + ℓ⁻¹ + h⁻¹ ≤ G → Q.Sized P G⁻¹ (G ^ C) (values c U) := by
  obtain ⟨b, pb, hb⟩ := exists_ht_strip Q
  obtain ⟨C, kernel⟩ := kernel Q
  obtain ⟨D, d, lattice⟩ := lattice Q
  refine (exists_pow fun G => (((D ^ 2 * G ^ 4) ^ C + D ^ 2 * G ^ 4) ^ D) ^ D + 2 * G ^ 4 * (1 + (exp 1 * G ^ 2 + b * (G ^ 2) ^ 2 * G ^ 2))).imp
    fun E hE ι _ P F U ℓ h G c le n m u o f l1 card g => ?_
  have two : 2 ≤ G := le_trans (by simp) card
  replace hE := hE G two
  have ⟨l, p, fits⟩ := f; have w := F.width_pos
  have ⟨g1, g2, g3, g4⟩ : ht U ≤ G ∧ F.width ≤ G ∧ ℓ⁻¹ ≤ G ∧ h⁻¹ ≤ G := by and_intros <;> linarith [ht_nonneg u, inv_pos.2 l, inv_pos.2 p]
  have gh : h ≤ G ^ 2 := ((le_inv_mul_iff₀ l).2 fits).trans (by rw [sq]; gcongr)
  have gw : F.width⁻¹ ≤ G ^ 2 := by grw [← fits, mul_inv, g3, g4, sq]
  have scale {x : ℝ} (z : 0 ≤ x) : x / rk (F.T (ℓ * h)) ≤ G ^ 3 * x := by
    grw [f.rk_T, div_eq_inv_mul, inv_div, div_eq_mul_inv, mul_inv, g2, g3, g4]; linarith
  have d1 : (1 : ℝ) ≤ D := by norm_cast; omega
  have big : G ^ 2 ≤ D ^ 2 * G ^ 4 := by grw [← d1, one_pow, one_mul]; gcongr <;> linarith
  have big' : G ≤ D ^ 2 * G ^ 4 := by nlinarith
  have small : G ^ 3 * (D * (D * (D ^ 2 * G ^ 4)⁻¹)) = G⁻¹ := by field_simp
  generalize D ^ 2 * G ^ 4 = M at *
  have pM : 0 < M := by linarith
  have const {X : L.Sub ι} {ε H} (m : P X) (b : Bdl X) (h : ht X ≤ G) (e : 0 ≤ ε) (l : M ≤ H) : Q.Sized P ε H fun _ => X :=
    (const le m b h (by linarith)).mono e (by linarith)
  have h1 : M ≤ M ^ C + M := le_add_of_nonneg_left (by positivity)
  have h2 : M ≤ (M ^ C + M) ^ D := h1.trans (le_self_pow₀ (by linarith) (by omega))
  have K := kernel ι F (ξ := 0) (G := M) le ⟨l, l1⟩ ⟨p, by linarith⟩ (by linarith) (by linarith) (by simp; linarith)
  have S := (lattice le (const m u g1 (by positivity) h1) (K.mono le_rfl (by linarith)) (by linarith) (by gcongr)).2
  have T : Neutral ((F.T (ℓ * h)).pow ι) := Class.pow _ (F.neutral_T _)
  have Y := (lattice le S (const (le (Θ.neutral_mem T)) T.1 (by linarith [T.2]) (by positivity) h2) (by linarith) (by grw [← d1, one_mul, ← h2])).1.mono le_rfl
    (le_trans (le_add_of_nonneg_right (by positivity)) hE)
  simp only [add_zero] at S Y
  have In : c.In P.toClass := n.mono fun _ _ _ x => le (Θ.neutral_mem x)
  have off (t) : On c.newᶜ (U ⊔ (F.K (strip t ℓ h)).pow ι) := Class.sup _ o (Class.pow _ (c.off_new (F.on_K _)))
  have a : Q.IsFn P (Moderate.values c U) := (IsFn.const In.along).relPreimage (S.isFn.sup (.const (by in_class))).left
  refine .of_ht a (c.continuous_down.comp S.continuous) Y.one_le (fun t => ?_) (fun i j => ?_) fun {t} i => ?_
  · obtain ⟨k, e⟩ := hb F t ℓ h l.le l1 p.le
    refine ⟨In.down (Class.bot _) (Class.sup _ m (Class.pow _ (le (F.K_mem _)))), c.down_mem_class n (Class.bot _) (by in_class), ?_⟩
    have z : G ^ 4 * (1 + (exp 1 * G ^ 2 + b * (G ^ 2) ^ 2 * G ^ 2)) ≤ G ^ E / 2 := by linarith [pow_pos (pM.trans_le h2) D]
    have z' : G ^ 4 ≤ G ^ E / 2 := le_trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))) z
    have e : ht (F.K (strip t ℓ h)) ≤ (1 + (exp 1 * G ^ 2 + b * (G ^ 2) ^ 2 * G ^ 2)) * exp t.1 :=
      e.trans (by gcongr ?_ * _; exact le_add_of_nonneg_of_le zero_le_one (by gcongr))
    grw [Moderate.values, c.ht_down_le n (Class.bot _) (by in_class) (off t), rk_bot, sub_zero, scale (ht_nonneg (by in_class)), ht_sup_le u (by in_class),
      ht_pow k, e, g1, show Nat.card ι ≤ G by linarith]
    linear_combination z' + z * exp t.1
  · grw [Moderate.values, Moderate.values, c.dist_down (off _) (off _), pow_bot, sup_bot_eq, sup_bot_eq, rk_bot, sub_zero, scale dist_nonneg, Y.dist_le i j, small]
  · have e := inv_pos.2 Y.pos
    grw [← small, ← Y.drift_le i]
    refine le_of_tendsto_of_tendsto (lim_drift a e t) ((lim_drift Y.isFn e t).const_mul _) (Q.eventually_regular.mono fun x r => le_trans ?_ (scale dist_nonneg))
    have e := mul_pos e (exp_pos t.1)
    simp only [dist_eq_excess_add_excess, ← r.reductionRankModulo_eq e, Moderate.values, reductionRankModulo_down r c n e (off _) (off _), add_div, le_refl]

variable {Q} [HasCopies L]

theorem exists_near {P : SubField L} [ExactField P] {A : Posn → L.Sub ι} {ε} (a : Q.IsFn P A) (le : Θ.field ≤ P) (e : 0 < ε)
    : ∃ B H, Q.Sized P ε H B ∧ ∀ᶠ t in Posn.atTop, dist (A t) (B t) ≤ ε := by
  obtain ⟨C, k⟩ := values Q
  have dense (X : L.Sub ι) (m : P X) (η) (p : 0 < η) : ∃ h, Low P η h X := by
    obtain ⟨B, b, d⟩ := Degrees.dense.exists_dist_lt X (half_pos p)
    obtain ⟨c, q, l⟩ := exists_pos_lt_mul (half_pos p) (ht B)
    refine ⟨_, low_of_tilt q ?_ le_rfl⟩
    grw [ExactField.tilt_eq m, Low.tilt_le ⟨B, by simp, b, (dist_comm ..).trans_le d.le, le_rfl⟩, abs_of_pos q]; linarith
  have e' : 0 < ε / 7 := by positivity
  obtain ⟨F, ⟨U, m, r, u⟩, o, w⟩ := (((a.hasSections le).out _ e').and ((Q.wide_off a.sites).and (Q.wide_le 1))).exists
  obtain ⟨⟨ℓ, h⟩, ⟨u, v⟩, ⟨l, l1⟩, p, p1⟩ := ((tendsto_strip_thin.eventually (u.and (F.fills U e'))).and
    (prod_mem_prod (Ioc_mem_nhdsGT one_pos) (Ioc_mem_nhdsGT one_pos))).exists
  simp only [shift_strip, zero_add] at u v l l1 p p1
  have f : Fits F ℓ h := ⟨l, p, by nlinarith⟩
  obtain ⟨_, V, m, b, d, -⟩ := dense U m (ε / 7 * (ℓ * h) / F.width) (by positivity)
  obtain ⟨S, s, on⟩ := a.sites
  obtain ⟨c, n, new, off⟩ := f.exists_cancel s V
  obtain ⟨G, g1, g2, g3⟩ := ((eventually_ge_atTop (Nat.card ι + 2 : ℝ)).and ((eventually_ge_atTop (ht V + F.width + ℓ⁻¹ + h⁻¹)).and
    (tendsto_inv_atTop_zero.eventually_le_const e))).exists
  refine ⟨_, _, (k c le n m b off f l1 g1 g2).mono g3 le_rfl, Posn.atTop_le_cocompact ((r.and (u.and v)).mono fun t ⟨r, u, v⟩ => ?_)⟩
  have q : Profile (strip t ℓ h) := by profile
  have near {U V : L.Sub ι} (d : dist U V ≤ ε / 7 * (ℓ * h) / F.width) : F.jets (strip t ℓ h) U V ≤ ε / 7 := by
    grw [F.jets_le_excess q, mass_strip l.le, excess_le_dist₂, d]; field_simp; rfl
  show dist _ _ ≤ _
  rw [dist_comm, f.dist_values c off (compl_union .. ▸ On.inter (o t) (On.mono (on t) new.subset_compl_right))]
  linarith [F.jets_triangle q V U (A t), F.jets_triangle q U V ⊥, near d, near (dist_comm V U ▸ d)]

end RankTwoForms.Square.Sized
