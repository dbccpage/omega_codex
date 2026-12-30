import Gln.GaussianModel.RankTwo.Square.ModerateSize.JetMeans
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.Basic

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

attribute [local irreducible] drift taylor

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  {P : SubField L} {A B : Posn → L.Sub ι} {F : Q.Factor} {U N : L.Sub ι} {θ ε η h k ℓ H : ℝ} {s : Posn} {ψ : Posn → ℝ} {x : PrimePlace L}

theorem exc_ker_eq_rk_map {Ω : Lin} [Ranked Ω] (X : Ω.Sub ι) (f : Mat ι κ) : exc X (ker f) = rk (X.map f) := by linarith [excess_eq_rank_sub_rank_inf₂ X (ker f), rk_exact f X]

theorem exc_eq_exc_prod_ker_sub_rk {Ω : Lin} [Ranked Ω] (X Y : Ω.Sub ι) : exc X Y = exc (X.prod Y) (ker (.fst + .snd)) - rk Y := by
  rw [exc_ker_eq_rk_map, exc, Lin.Sub.sup_eq_map]

structure Sections (F : Q.Factor) (H : ℝ) (A : Posn → L.Sub ι) (U : L.Sub ι) : Prop where
  bdl : Bdl U
  off (t) : On F.sitesᶜ (A t)
  follows : F.Follows H⁻¹ U A
  rank : grk A - H⁻¹ ≤ rk U
  fills (ξ) {ℓ h} : 0 < ℓ → 0 < h → ℓ * h ≤ H → |F.jets (strip ξ ℓ h) U ⊥ - grk A| ≤ H⁻¹

variable (Q) in
theorem exists_width {S : Set Site} (c : S.Countable) (p : 0 < H) : ∃ F : Q.Factor, F.width ∈ Icc H (H + 1) ∧ Disjoint S F.sites :=
  (Q.exists_factor_eq c (Nat.ceil_pos.2 p)).imp fun _ ⟨e, d⟩ => ⟨e ▸ ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one p.le).le⟩, d⟩

variable (Q) in
theorem exists_sections [Q.Interpolation] : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {P} {A : Posn → L.Sub ι} {H} (F : Q.Factor), Θ.field ≤ P → Q.IsFn P A →
    BoundedAtBothEndsCost P H H A → Nat.card ι + 2 ≤ H → H ^ (C + 1) ≤ F.width → (∀ t, On F.sitesᶜ (A t)) → ∃ U, P U ∧ ht U ≤ H ^ (C + 1) ∧ Sections F H A U := by
  refine (Interpolation.out (Q := Q)).imp fun C k ι _ P A H F l a c n w o => ?_
  have p : 0 < H := lt_of_lt_of_le (by positivity) n
  have w : H ≤ H⁻¹ ^ C * F.width := by rwa [inv_pow, le_inv_mul_iff₀ (by positivity)]
  obtain ⟨U, m, b, h, r, u, f⟩ := k ι P A H H H⁻¹ F l a c p (by positivity) (inv_mul_le_one_of_le₀ n p.le) w o
  refine ⟨U, m, by rwa [inv_pow, inv_mul_le_iff₀ (by positivity)] at h, b, o, f, r, fun ξ ℓ h i j z => ?_⟩
  have := u 0 (strip ξ ℓ h) .zero (by profile) (by simpa [mass_strip i.le] using z.trans w)
  rw [Factor.jets, mass_strip i.le, div_sub' (by positivity), abs_div, div_le_iff₀ (by positivity), abs_of_pos (mul_pos i j), mul_comm (ℓ * h)]
  simpa [mass_strip i.le] using this

variable (Q) in
theorem exists_factor_sections [Q.Interpolation] : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {A : Posn → L.Sub ι} {H}, Q.IsFn ⊤ A → BoundedAtBothEndsCost ⊤ H H A →
    Nat.card ι + 2 ≤ H → ∃ (F : Q.Factor) (U : _), H ≤ F.width ∧ ht U + F.width ≤ H ^ C ∧ Sections F H A U := by
  obtain ⟨C, k⟩ := exists_sections Q
  refine (exists_pow fun H => H ^ (C + 1) + H ^ (C + 1) + 1).imp fun D d ι _ A H a c n => ?_
  have two : 2 ≤ H := le_trans (by simp) n
  obtain ⟨S, s, o⟩ := a.sites
  obtain ⟨F, w, f⟩ := exists_width Q s (show 0 < H ^ (C + 1) by positivity)
  obtain ⟨U, -, h, u⟩ := k F le_top a c n w.1 fun t => On.mono (o t) f.subset_compl_right
  exact ⟨F, U, (le_self_pow₀ (by linarith) (by simp)).trans w.1, by linarith [d H two, w.2], u⟩

variable [Q.Crossings] [Q.Taylor]

omit [Q.Taylor] in
theorem reductionRankModulo_pair (r : Q.Regular x) (t : 0 < θ) (X Y : L.Sub ι) : Q.reductionRankModulo x θ X Y = Q.reductionRankModulo x θ (X.prod Y) (ker (.fst + .snd)) - rk Y := by
  rw [r.reductionRankModulo_eq t, r.reductionRankModulo_eq t, exc_eq_exc_prod_ker_sub_rk, Spec.rk_eq, Lax.map_prod, Lin.Sub.ker, Lin.Sub.ker, Motives.redAt_comap _ (Class.bot _), Lax.map_bot]

theorem taylor_pair (a : Q.IsFn ⊤ A) (b : Q.IsFn ⊤ B) (t : 0 < θ) (ξ) :
    Q.taylor θ ξ A B = Q.taylor θ ξ (fun t => (A t).prod (B t)) (fun _ => ker (.fst + .snd)) - grk B :=
  tendsto_nhds_unique_of_eventuallyEq (lim_reductionRankModulo a b t ξ) ((lim_reductionRankModulo (a.prod b) (isFn_const _) t ξ).sub (tendsto_rk_grk b ξ))
    (Q.eventually_regular.mono fun _ r => reductionRankModulo_pair r t ..)

variable [Q.Kernels] [Q.FarImages]

theorem sharp_mean (f : F.Sharp θ η ψ (strip s ℓ h) U N x) (a : Q.IsFn P A) (c : Continuous A) (o : ∀ t, On F.sitesᶜ (A t)) (n : On F.sitesᶜ N)
    (u : F.Follows ε U A) (t : 0 < θ) (l : 0 < ℓ ∧ sideOf ℓ ≤ 2⁻¹) (p : h ∈ Ioc 0 k) (m : ℓ * h ≤ F.width) :
    F.jets ψ U N ≤ η + ε + mean s ℓ (Q.drift k A) + mean s ℓ (fun σ => Q.reductionRankModulo x θ (A σ) N) ∧
    mean s ℓ (fun σ => Q.reductionRankModulo x θ (A σ) N) ≤ F.jets ψ U N + η + ε + (grk A - F.jets ψ U ⊥) + 2 * mean s ℓ (Q.drift k A) := by
  have q := p.1.trans_le p.2
  have D := tendsto_avg l (continuous_drift a q c) s
  have T := tendsto_avg l (show Continuous fun σ => Q.reductionRankModulo x θ (A σ) N by fun_prop) s
  have key (δ) (d : 0 < δ) := ((tendsto_piece l.1).eventually (jets_le_drift a o u p.1 d)).and (eventually_gt_atTop 0)
  constructor <;> refine le_of_forall_pos_le_add fun δ d => ?_
  · refine ge_of_tendsto (((D.const_add _).add T).add_const δ) ((key δ d).mono fun M ⟨j, z⟩ => ?_)
    have := (f.le_avg t l p.1 m z n o).1.trans (avg_mono (g := fun σ => ε + δ + Q.drift k A σ + Q.reductionRankModulo x θ (A σ) N) fun σ _ => by
      grw [j, drift_mono a p.1 p.2])
    simp only [avg_add, avg_const z] at this; linarith
  · refine le_of_tendsto_of_tendsto T (((D.const_mul 2).const_add _).add_const δ) ((key δ d).mono fun M ⟨j, z⟩ => ?_)
    have := (f.le_avg t l p.1 m z n o).2.trans (avg_mono (g := fun σ => ε + δ + grk A + 2 * Q.drift k A σ - Q.reductionRankModulo x θ (A σ) N) fun σ _ => by
      linarith [j σ, drift_mono a p.1 p.2 σ, abs_le.1 (abs_grk_sub_rk_le_drift a q σ)])
    simp only [avg_sub, avg_add, avg_const z, avg_mul] at this; dsimp only; linarith

variable (Q) [Q.Interpolation]

theorem save_short : ∃ C D : ℕ, ∀ {ι κ : Type} [Finite ι] [Finite κ] {A : Posn → L.Sub ι} (f : Mat ι κ) {H G : ℝ} {ξ : Posn} {ℓ θ : ℝ}, Q.IsFn ⊤ A → BoundedAtBothEndsCost ⊤ H H A →
    Continuous A → Nat.card ι + 2 ≤ H → θ ∈ Icc H⁻¹ H → ℓ ∈ Ioc 0 (H ^ C)⁻¹ → H ≤ G → ℓ⁻¹ ≤ G → exp |ξ.1| ≤ G → Q.Save (G ^ D) fun x =>
      |mean ξ ℓ (fun σ => Q.reductionRankModulo x (θ * exp ξ.1) (A (σ + x.1.frob)) (ker f)) - mean ξ ℓ (Q.taylor (θ * exp ξ.1) · A fun _ => ker f)| ≤
        12 / H + 2 * mean ξ ℓ fun σ => Q.drift H⁻¹ A (σ + x.1.frob) := by
  obtain ⟨C₁, sections⟩ := exists_factor_sections Q
  obtain ⟨C₂, D₂, sharp⟩ := Q.save_sharp
  obtain ⟨C₃, huge⟩ := jets_mean Q
  obtain ⟨C, c2, c3, c0⟩ : ∃ C, C₂ ≤ C ∧ C₃ ≤ C ∧ boxDim ≤ C := ⟨C₂ + C₃ + boxDim, by omega⟩
  obtain ⟨D, hD⟩ := exists_pow fun G => (G ^ C₁ + G ^ C * G + 4 * G + 1) ^ D₂
  refine ⟨C, D, fun {ι κ _ _ A} f H G ξ ℓ θ a c k n t l g gl gξ => ?_⟩
  have two : 2 ≤ H := le_trans (by simp) n
  obtain ⟨F, U, w, hU, u⟩ := sections a c n
  have mono {k} (l : k ≤ C) : (H ^ C)⁻¹ ≤ (H ^ k)⁻¹ := by gcongr; linarith
  have pθ : 0 < θ := lt_of_lt_of_le (by positivity) t.1
  have side : sideOf ℓ ≤ 2⁻¹ := (sideOf_le_inv (by linarith) l.2 c0).trans (by gcongr)
  have short := (le_sideOf ℓ).trans side
  have thin : (H ^ C)⁻¹ * H⁻¹ ≤ H⁻¹ := by grw [mono C.zero_le]; simp
  have o : On F.sitesᶜ (ker f : L.Sub ι) := Class.comap _ (Class.bot _)
  have N : Neutral (ker f : L.Sub ι) := Class.comap _ (Class.bot _)
  have s : F.Strips (H ^ C)⁻¹ ℓ θ ((H ^ C)⁻¹ * H⁻¹) := ⟨l.1, pθ, by positivity, l.2, by grw [← t.1], by grw [short, thin]; linarith [t.1, t.2]⟩
  refine (sharp ι F U _ ξ ℓ θ _ H _ u.bdl N.1 o n (s.mono (mono c2)) ?_).mono (hD G (by linarith)) fun x _ f => ?_
  · have : H ^ C₁ + H ^ C * H ≤ G ^ C₁ + G ^ C * G := by gcongr; exact pow_nonneg (by linarith) _
    simp only [mul_inv, inv_inv]; linarith [N.2, t.2, inv_le_one_of_one_le₀ (show 1 ≤ F.width by linarith)]
  have i := sharp_mean f a k u.off o u.follows (by positivity) ⟨l.1, side⟩ ⟨s.thin_pos, thin⟩ (by nlinarith [s.fits, l.1])
  have j := huge ξ a u.off o u.follows n ⟨l.1, l.2.trans (mono c3)⟩ pθ (by nlinarith [t.2])
  have z := u.fills ξ l.1 pθ (by nlinarith [t.2])
  simp only [mean_shift, mem_Icc, abs_le, div_eq_mul_inv] at i j z ⊢
  constructor <;> linarith [mean_mono l.1 ξ (fun σ _ => drift_nonneg a (h := H⁻¹) (by positivity) (σ + x.1.frob)) continuous_const
    ((continuous_drift a (by positivity) k).comp (continuous_add_const _)), mean_const (ξ := ξ) (c := 0) l.1]

theorem save_mean : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} {H : ℝ} {ξ : Posn} {ℓ θ : ℝ}, Q.IsFn ⊤ A → Q.IsFn ⊤ B → BoundedAtBothEndsCost ⊤ H H A → BoundedAtBothEndsCost ⊤ H H B →
    Continuous A → Continuous B → Nat.card ι + 2 ≤ H → θ ∈ Icc H⁻¹ H → H⁻¹ ≤ ℓ ∧ sideOf ℓ ≤ 2⁻¹ → exp |ξ.1| ≤ H → Q.Save (H ^ C) fun x =>
      |mean ξ ℓ fun σ => Q.reductionRankModulo x θ (A (σ + x.1.frob)) (B (σ + x.1.frob)) - Q.taylor θ σ A B| ≤
        H⁻¹ + 3 * mean ξ ℓ fun σ => Q.drift H⁻¹ A (σ + x.1.frob) + Q.drift H⁻¹ B (σ + x.1.frob) := by
  obtain ⟨C, D, short⟩ := save_short Q
  refine (exists_pow fun H => ((12 * H ^ 2) ^ C + 1) ^ (datum.d + 1) * (12 * H ^ 2 + ((12 * H ^ 2) ^ C + 1) ^ (datum.d + 1) * H) ^ D).imp
    fun E hE ι _ A B H ξ ℓ θ a b ca cb ka kb card t l g => ?_
  have two : 2 ≤ H := le_trans (by simp) card
  replace hE := hE H two
  have l1 : ℓ ≤ 1 := by linarith [le_sideOf ℓ]
  have big : 12 * H ≤ 12 * H ^ 2 := by nlinarith
  set G := 12 * H ^ 2
  have pθ : 0 < θ := lt_of_lt_of_le (by positivity) t.1
  have pℓ : 0 < ℓ := lt_of_lt_of_le (by positivity) l.1
  obtain ⟨n, z, lo, hi⟩ : ∃ n : ℕ, 0 < n ∧ G ^ C ≤ n ∧ n ≤ G ^ C + 1 := ⟨_, Nat.ceil_pos.2 (by positivity), Nat.le_ceil _, (Nat.ceil_lt_add_one (by positivity)).le⟩
  have bound (σ) (m : σ ∈ nearBox ξ ℓ) : exp |σ.1| ≤ 12 * H := by
    grw [show |σ.1| ≤ 1 + |ξ.1| by grind [m.1, fst_le_of_nearBox m, sideOf_le_one l1], exp_add, g, exp_one_lt_three]; linarith
  have key (σ) (m : σ ∈ nearBox ξ ℓ) := short (.fst + .snd) (H := G) (G := G + (G ^ C + 1) ^ (datum.d + 1) * H) (ξ := σ) (ℓ := piece ℓ n) (θ := θ / exp σ.1) (a.prod b)
    ((ca.prod cb).mono (by linarith) (by linarith)) (by fun_prop) (by rw [Nat.card_sum]; push_cast; linarith)
    ⟨by grw [le_abs_self σ.1, bound σ m, ← t.1]; unfold G; field_simp; rfl, by grw [div_eq_mul_inv, ← exp_neg, neg_le_abs, bound σ m, t.2]; unfold G; linarith⟩
    ⟨by positivity, by grw [piece_le pℓ.le z, l1, ← lo, one_div]⟩ (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_of_le (by positivity) (by grw [inv_div, hi, ← l.1, div_inv_eq_mul])) (le_add_of_le_of_nonneg ((bound σ m).trans big) (by positivity))
  refine (Save.all (s := .univ) fun j _ => key _ (node_mem (n := n) j)).mono (le_trans (by grw [Finset.card_fin, Nat.cast_pow, hi]) hE) fun x r h => ?_
  simp only [div_mul_cancel₀ _ (exp_ne_zero _)] at h
  have e : 0 < H⁻¹ := by positivity
  have e' : 0 < G⁻¹ := by positivity
  have da := continuous_drift a e ka; have db := continuous_drift b e kb; have d := continuous_drift (a.prod b) e' (by fun_prop)
  have ct := continuous_taylor (a.prod b) (isFn_const (ker (.fst + .snd))) pθ
  set f := fun σ => Q.reductionRankModulo x θ ((A (σ + x.1.frob)).prod (B (σ + x.1.frob))) (ker (.fst + .snd)) with hf
  set g := (Q.taylor θ · (fun t => (A t).prod (B t)) fun _ => ker (.fst + .snd)) with hg
  set k := fun σ => Q.drift G⁻¹ (fun t => (A t).prod (B t)) (σ + x.1.frob)
  have i : |avg n ξ ℓ fun σ => mean σ (piece ℓ n) f - mean σ (piece ℓ n) g| ≤ avg n ξ ℓ fun σ => 12 / G + 2 * mean σ (piece ℓ n) k := by
    rw [avg, abs_div, abs_pow, Nat.abs_cast, avg]; gcongr; exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum h)
  rw [avg_sub, avg_add, avg_mul, avg_const z, avg_mean ⟨pℓ, l.2⟩ z (by fun_prop), avg_mean ⟨pℓ, l.2⟩ z ct, avg_mean ⟨pℓ, l.2⟩ z (by fun_prop)] at i
  set w := fun σ => Q.drift H⁻¹ A (σ + x.1.frob) + Q.drift H⁻¹ B (σ + x.1.frob)
  have j := mean_mono (f := k) (g := w) pℓ ξ fun σ _ => (drift_mono (a.prod b) e' (by gcongr; linarith) _).trans (drift_prod a e b _).le
  have v (c : ℝ) (o : |c| = 1) := mean_mono (f := fun σ => c * (grk B - rk (B (σ + x.1.frob)))) (g := w) pℓ ξ fun σ _ =>
    le_add_of_nonneg_of_le (drift_nonneg a e _) ((le_abs_self _).trans (by simpa [o] using abs_grk_sub_rk_le_drift b e _))
  simp only [mean_mul] at v
  simp only [reductionRankModulo_pair r pθ (A _), taylor_pair a b pθ, sub_sub_sub_comm _ (rk _), sub_eq_add_neg (_ - _), neg_sub]
  rw [mean_add (Continuous.fun_sub (by fun_prop) ct) (by fun_prop), mean_sub (by fun_prop) ct, abs_le]; rw [abs_le] at i
  have : 12 / G ≤ H⁻¹ := by grw [← big]; field_simp; rfl
  constructor <;> linarith [v 1 (by simp), v (-1) (by simp)]

end RankTwoForms.Square.Moderate
