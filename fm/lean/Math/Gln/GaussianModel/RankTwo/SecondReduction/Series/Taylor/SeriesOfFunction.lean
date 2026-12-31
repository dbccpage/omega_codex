import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.AnalyticFamilies
import Gln.GaussianModel.RankTwo.Square.Interpolation.HeightBoundsCost.Basic

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology MeasureTheory Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι : Type} [Finite ι] {Φ : HugePrime Q W} {S : Set Site} {φ ψ : Posn → ℝ} {ε w w' : ℝ} {F G : Q.Factor} {P : SubField L} {A : Posn → L.Sub ι} {U : L.Sub ι}

theorem into_of_follows {M} (a : Q.IsFn P A) (o : ∀ t, On F.sitesᶜ (A t)) (f : F.Follows ε U A) (e : 0 ≤ ε) (p : Profile ψ) (top : ∀ u, ψ u ≤ M) :
    Φ.Into F ψ (ε * M) (fun u => lat (Φ.far A u)) U := by
  filter_upwards [thinStripFilter_le_thin f, eventually_isProfileOfMassLeWidth F] with α h k u
  grw [Φ.outside_le_jets k a o (p.nonneg u) (Posn.atTop_le_cocompact h), top]

theorem into_Γ {X : L.Sub Unit} (a : Q.curve.Alg X) (o : On G.sitesᶜ X) (p : Profile ψ) (c : Continuous ψ) (e : 0 < ε) :
    Φ.Into G ψ ε (fun u => lat (Φ.far (fun t => Θ.tr t X) u)) (G.raw.Γ X) := by
  obtain ⟨M, top⟩ := c.bddAbove_range_of_hasCompactSupport p.compact
  obtain ⟨δ, d, small⟩ := Taylor.exists_small (· * M) (c := ε) (by simpa)
  exact (into_of_follows (.tr (P := ⊤) (Q.mem_of_alg a)) (fun t => Θ.on_tr t (Q.mem_of_alg a) o) (G.follows_Γ a o d) d.le p fun u => top ⟨u, rfl⟩).mono small.le

theorem into_D (d : Disjoint F.sites G.sites) (q : Profile φ) (p : Profile ψ) (c : Continuous ψ) (e : 0 < ε) : Φ.Into G ψ ε (fun u => lat (Φ.probe F φ u)) (F.D G φ) := by
  simpa only [F.tr_K q] using! into_Γ (Φ := Φ) (F.alg_K φ) (On.compl (F.on_K φ) d.symm) p c e

theorem isTaylor_Γ {X : L.Sub Unit} (a : Q.curve.Alg X) (o : On G.sitesᶜ X) (p : Profile ψ) (c : Continuous ψ) (l : w ≤ G.width) (e : 0 < ε)
    (h : rk X * mass ψ + h0 ⊥ X (w - mass ψ) ≤ h0 ⊥ X w + ε) : Φ.IsTaylor G ψ ε (fun u => lat (Φ.far (fun t => Θ.tr t X) u)) (G.raw.Γ X ⊓ G.T w) := by
  have f : Q.IsFn ⊤ fun t => Θ.tr t X := .tr (Q.mem_of_alg a)
  refine ⟨(into_Γ a o p c e).anti inf_le_left, ?_⟩
  have off : G.raw.Off X := ⟨Q.curve.square.alg_reg a, o⟩
  have r : G.width * rk (G.raw.Γ X ⊓ G.T w) = _ := G.raw.rk_Γ_T X l off
  have s : G.width * rk (G.raw.Γ X ⊓ G.K ψ ⊓ G.T w) = _ := G.raw.rk_Γ_K X p.raw l off
  rw [total_lat (Φ.rk_far f) p.nonneg, pow_unit, excess_eq_rank_sub_rank_inf₂, mul_sub, inf_right_comm, r, s, mass_comp_out,
    tendsto_nhds_unique f.tendsto_rk (tendsto_const_nhds.congr fun t => ((Θ.tr t).rk_eq (Q.mem_of_alg a)).symm)]
  linarith

theorem isTaylor_D_T (d : Disjoint F.sites G.sites) (t : Q.Tame φ) (p : Profile ψ) (c : Continuous ψ) (m : mass φ ≤ w) (l : w ≤ F.width)
    (m' : comass φ + mass ψ ≤ w') (l' : w' ≤ G.width) (e : Q.E φ / F.width < ε) :
    Φ.IsTaylor G ψ ε (fun u => lat (Φ.probe F φ u ⊓ Φ.old (F.T w))) (F.D G φ ⊓ F.T w ⊓ G.T w') := by
  have z := isTaylor_Γ (Φ := Φ) (G := G) (X := F.K φ ⊓ F.T w) (Class.inf _ (F.alg_K φ) (Q.curve.square.const_alg (F.raw.const_T w)))
    (On.compl (Class.inf _ (F.on_K φ) (F.on_T w)) d.symm) p c l' ((div_nonneg t.E_nonneg F.width_pos.le).trans_lt e) <| by
      have a := F.h0_K_T_le t.isOpen l (w' - mass ψ)
      rw [max_eq_left (by linarith), max_eq_left (by linarith)] at a
      refine le_of_mul_le_mul_left ?_ F.width_pos
      linear_combination a + F.le_h0_K_T t m l (w' := w') (by linarith [p.mass_nonneg]) + mass ψ * F.rk_K_T t.profile m l + ((div_lt_iff₀ F.width_pos).1 e).le
  rw [Factor.D_inf_T d]; refine z.congr fun u => ?_
  simp only [(Θ.tr _).map_inf (F.K_mem φ) (F.T_mem w), F.tr_K t.profile, F.tr_T]
  rw [Φ.far_inf (.K (P := ⊤) F t.profile) (.const (P := ⊤) trivial), far_const]

theorem isTaylor_D (d : Disjoint F.sites G.sites) (t : Q.Tame φ) (p : Profile ψ) (c : Continuous ψ) (m : mass φ ≤ F.width)
    (m' : comass φ + mass ψ ≤ G.width) (e : Q.E φ / F.width < ε) : Φ.IsTaylor G ψ ε (fun u => lat (Φ.probe F φ u)) (F.D G φ) := by
  simpa using isTaylor_D_T (Φ := Φ) d t p c m le_rfl m' le_rfl e

theorem isTaylor_of_uniform {M m} (a : Q.IsFn P A) (o : ∀ t, On F.sitesᶜ (A t)) (f : F.Follows ε U A) (u : F.Uniform m ε (grk A) U) (e : 0 ≤ ε)
    (p : Profile ψ) (top : ∀ u, ψ u ≤ M) (l : mass ψ ≤ M) (k : mass ψ ≤ m) : Φ.IsTaylor F ψ (ε * M) (fun u => lat (Φ.far A u)) U := by
  refine ⟨into_of_follows a o f e p top, ?_⟩
  have h := neg_le_of_abs_le (u 0 ψ .zero p (by simpa))
  simp only [Factor.K_zero, Lin.Sub.pow_top, inf_top_eq, zero_add] at h
  grw [total_lat (Φ.rk_far a) p.nonneg, ← l]; linarith

variable [Q.Interpolation]

theorem cost_analytic_lat_far {H H'} (a : Q.IsFn ⊤ A) (k : BoundedAtBothEndsCost ⊤ H H' A) (o : ∀ t, On S (A t)) : Φ.Analytic S fun u => lat (Φ.far A u) := by
  refine (Family.far a o).analytic fun ψ p c => ?_
  obtain ⟨C, h⟩ := Interpolation.out (Q := Q)
  obtain ⟨M, top⟩ := c.bddAbove_range_of_hasCompactSupport p.compact
  refine ⟨1, fun ε e => ?_⟩
  obtain ⟨δ, (d : 0 < δ), card, small⟩ := (eventually_mem_nhdsWithin.and ((Taylor.eventually_small (f := (· * (Nat.card ι + 2))) (c := 1) (by simp)).and
    (Taylor.eventually_small (f := (· * max M (mass ψ))) (c := 1 * ε) (by simpa)))).exists
  filter_upwards [eventually_off S, eventually_wide S (max H' (mass ψ) / δ ^ C)] with F s w
  rw [div_le_iff₀' (by positivity), max_le_iff] at w
  obtain ⟨U, -, -, -, -, u, f⟩ := h ι ⊤ A (max H 1) H' δ F le_top a (k.mono (le_max_left ..) le_rfl) (by simp) d card.le w.1 fun t => On.mono (o t) s
  exact ⟨U, (isTaylor_of_uniform a (fun t => On.mono (o t) s) f u d.le p (fun u => le_max_of_le_left (top ⟨u, rfl⟩)) (le_max_right ..) w.2).mono small.le⟩

variable [HasCopies L]

omit [Q.Crossings] [Q.Interpolation] in
theorem cost_exists_isFn_bounded_dist_le (a : Q.IsFn P A) (e : 0 < ε) : ∃ B H H', Q.IsFn ⊤ B ∧ BoundedAtBothEndsCost ⊤ H H' B ∧ ∀ᶠ t in cocompact Posn, dist (A t) (B t) ≤ ε := by
  have d : 0 < ε / 4 := by positivity
  obtain ⟨R, ⟨κ, _, X, Y, f, -, y, r⟩, near⟩ := a.exists_rat d
  obtain ⟨X', x, -, dx⟩ := Far.exists_bdl_on_dist_lt (on_univ X) d
  obtain ⟨Z, z, -, dz⟩ := Far.exists_bdl_on_dist_lt (on_univ Y) d
  obtain ⟨b, b0, big⟩ := exists_pos_lt_mul d (ht Z)
  obtain ⟨Y', m, y', dy, -⟩ := low_of_tilt (P := Θ.field) (X := Y) (η := ε / 2) b0 (by
    grw [ExactField.tilt_eq y, Low.tilt_le ⟨Z, trivial, z, dist_comm Y Z ▸ dz.le, le_rfl⟩, abs_of_pos b0]; linarith) le_rfl
  refine ⟨fun t => (X' ⊓ Θ.tr t Y').map f, _, _, ((IsFn.const trivial).inf (.tr m)).map f, ((BoundedAtBothEndsCost.const trivial x).inf ((BoundedAtBothEndsCost.tr m y').field le_top)).map f,
    near.mono fun t h => ?_⟩
  grw [dist_triangle _ (R t), h, r, dist_map_le, dist_inf_inf, (Θ.tr t).dist_eq y m, dist_comm Y]; linarith

protected theorem Analytic.far (a : Q.IsFn P A) (o : ∀ t, On S (A t)) : Φ.Analytic S fun u => lat (Φ.far A u) := by
  obtain ⟨S', c, s⟩ := a.sites
  refine (Analytic.of_near c (Family.far a s).lies (by simp) fun θ p _ ε e => ?_).of_lies c (Family.far a o).lies
  obtain ⟨B, _, _, b, k, near⟩ := cost_exists_isFn_bounded_dist_le a (div_pos e p)
  obtain ⟨T, c, t⟩ := b.sites
  replace near := near.filter_mono Posn.atTop_le_cocompact
  have h {A B : Posn → L.Sub ι} (a : Q.IsFn ⊤ A) (b : Q.IsFn ⊤ B) (n : ∀ᶠ t in Posn.atTop, dist (A t) (B t) ≤ ε / θ) (u) :
      len (lat (Φ.far A u)) (lat (Φ.far B u) ⊔ ball θ) ≤ ε := by
    grw [Taylor.len_lat_lat _ _ p, reducedExcess_le_excess _ _ p, Φ.excess_far_le a b (n.mono fun _ => (excess_le_dist₂ ..).trans), mul_div_cancel₀ _ p.ne']
  exact ⟨T, _, c, cost_analytic_lat_far b k t, fun u _ => ⟨h a.toTop b near u, h b a.toTop (by simpa only [dist_comm] using near) u⟩⟩

protected theorem Analytic.probe (p : Profile φ) (s : F.sites ⊆ S) : Φ.Analytic S fun u => lat ((Φ.probe F φ u).pow ι) :=
  have k : Q.IsFn ⊤ fun t => F.K (shift t φ) := .K F p
  (Analytic.far (k.pow (κ := ι)) fun _ => Class.pow _ (On.mono (F.on_K _) s)).congr fun u => by rw [Φ.far_pow k]

end RankTwoForms.Integers.HugePrime
