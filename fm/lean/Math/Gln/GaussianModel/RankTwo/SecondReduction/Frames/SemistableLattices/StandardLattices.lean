import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.SequenceTerm
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.UltrapowerSemistability
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.Defs

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places Maass Lin.Sub Filter Topology ValuedField Square HugePrime

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {Φ : HugePrime Q W} [Φ.Bounds] {ι : Type} [Finite ι] {S T : Set Site} {ℓ δ k w x r r' : ℝ}

theorem exists_polynomialEvaluationMap_modOver {F : ℕ → Q.Factor} {U : ℕ → L.Sub ι} {j : ℕ → ℕ} (w0 : 0 < w) (l0 : 0 < ℓ) (l1 : ℓ ≤ 1) (c : S.Countable)
    (h : ∀ n, w ≤ (F n).width ∧ Disjoint (F n).sites S ∧ 0 < j n ∧ (F n).width / j n ≤ min w (1 / (n + 1)))
    (u : ∀ n, U n ≤ ((F n).T w).pow ι ∧ Generated T x (U n)) : ∃ f : ∀ n, Φ.K.Map (Fin (j n)) Unit, (∀ n, Probes Φ (F n) S ℓ (f n)) ∧
      ∀ θ, ModOver Φ.bounded ((ValuedProd.limMod Φ.pow fun n => read (f n) (lat (Φ.old (U n)))) ⊔ ball θ) := by
  choose a b pos d using h
  obtain ⟨f, p, m⟩ := Bounds.lattice (Φ := Φ) (F := F) (U := U) (k := j) (ξ := fun _ => 0) (ρ := 0) w0 l0 l1 c
    (fun n => ⟨a n, (div_le_iff₀ (mod_cast pos n)).1 ((d n).trans (min_le_left ..)), by simp, (b n).symm⟩)
    (fun n => ⟨(u n).2.bdl, (u n).1, (u n).2.slopes⟩)
    (squeeze_zero (fun n => div_nonneg (F n).width_pos.le (by simp)) (fun n => (d n).trans (min_le_right ..)) tendsto_one_div_add_atTop_nhds_zero_nat)
  have q (n) : Probes Φ (F n) S ℓ (f n) := ⟨(p n).1, (p n).2.1, (p n).2.2⟩
  have e (n) (Y : Φ.K.Mod ι) : ((f n).left ι).act (Y.right _) = (read (f n) Y).map (.pull Prod.snd) := by
    ext y
    simp only [read, Lin.Sub.mem_map, mem_act, exists_exists_and_eq_and, mem_left, mem_right]
    constructor <;> rintro ⟨x, m, rfl⟩ <;> exact ⟨fun p => x (p.2, p.1), m, by ext; simp [along]⟩
  refine ⟨f, q, fun θ => ?_⟩
  have le (n) : read (f n) (lat (Φ.old (U n))) ≤ ball 0 := by simpa only [baseSubspaceEmb_apply] using ((q n).reads c).le_ball (U n)
  have h := Class.map _ (f := .pull ((), ·)) (m θ)
  simp only [e] at h
  rw [Lin.Sub.map_sup, map_ball_of_section (.pull Prod.snd) (by simp [funext_iff]), ValuedProd.limMod_map Φ.pow (by simp) _ (.of_forall le)] at h
  generalize (ValuedProd.limMod Φ.pow fun n => read (f n) (lat (Φ.old (U n)))) = M at h ⊢
  rwa [show (M.map (.pull Prod.snd)).map (.pull ((), ·)) = M by ext; simp [Function.comp_def]] at h

variable [HasCopies L]

theorem Stable.exists_gens {J : Φ.Star.Sub ι} (h : Stable T (ball 0) J r δ k (ball 0)) (cT : T.Countable) (b : Φ.bounded J) (r0 : 0 ≤ r) (lt : r < r')
    (r1 : r' ≤ 1) (k0 : 0 < k) (d0 : 0 < δ) : ∃ (M : _) (G : Φ.Star.Sub Unit) (A : Set Site), ModOver Φ.bounded M ∧ Φ.bounded G ∧ ball k ≤ M ∧ M ≤ ball 0 ∧
      rk G = r' ∧ On (T ∪ A) G ∧ Lies (T ∪ A)ᶜ M ∧ On Aᶜ J ∧ gens M (M ⊓ (sub G).pow ι ⊔ sub J) ≤ 3 * r' * δ / (r' - r) := by
  obtain ⟨γ, g0, g1, small⟩ : ∃ γ > (0 : ℝ), γ ≤ 1 / 2 ∧ 24 * (5 * Nat.card ι + 2) * γ ≤ δ := by
    obtain ⟨γ, p, s⟩ := exists_pos_mul_lt d0 (24 * (5 * Nat.card ι + 2))
    exact ⟨min (1 / 2) γ, by positivity, min_le_left .., le_trans (by gcongr; exact min_le_right ..) s.le⟩
  obtain ⟨ε, eε⟩ : ∃ ε, (5 * Nat.card ι + 2) * γ = ε := ⟨_, rfl⟩
  have ge : γ < ε := eε ▸ lt_mul_left g0 (by linarith [(Nat.card ι).cast_nonneg (α := ℝ)])
  have e0 := g0.trans ge
  obtain ⟨R', ⟨S, R, cS, seq, lim⟩, -, close⟩ := (Bounds.isBounded b).near (u := 0) k (by simp) (γ * k) (by positivity)
  rw [← lim 0 (by simp)] at close
  obtain ⟨d, pos, cont⟩ := seq.equicontinuous k (mul_pos g0 k0)
  have side := sideOf_volOf (lt_min g0 pos).le
  obtain ⟨ψ, M, gentle, p⟩ := exists_plateau (div_pos k0 Φ.unit_pos) (volOf_pos (lt_min g0 pos)) (side.trans_le (min_le_left ..)) g1
  have ld := side.trans_le (min_le_right γ d)
  generalize volOf (min γ d) = ℓ at *
  have := le_sideOf ℓ
  have ⟨_, _, _, t0, l0, l1, _⟩ := p
  have m0 := (mul_pos l0 t0).trans_le p.le_mass
  obtain ⟨w, ⟨C, height⟩, lo⟩ := ((seq.height gentle).and (eventually_ge_atTop (2 * mass ψ))).exists
  obtain ⟨x, x0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop (mul_pos m0 e0)).eventually_ge_atTop (Nat.card ι * w + C))).exists
  have hall := h.eventually (R := (R · 0)) (ε := ε * k) (fun n => (seq.analytic n).le 0)
    (((le_add_of_nonneg_left (len_nonneg ..)).trans close).trans_lt (by gcongr)) k0 r0
  have c := cS.union cT
  obtain ⟨s, most, good⟩ := (hall.and ((cont.and (height _ (mul_pos g0 (mul_pos l0 t0)))).filter_mono Nat.hyperfilter_le_atTop)).exists_mem
  obtain ⟨g, mem, same⟩ : ∃ g : ℕ → ℕ, (∀ n, g n ∈ s) ∧ ∀ n ∈ s, g n = n := by
    classical
    obtain ⟨a, m⟩ := Ultrafilter.nonempty_of_mem most
    exact ⟨fun n => if n ∈ s then n else a, by grind, by grind⟩
  have := wide_neBot (Q := Q) c
  choose F tall hi off using fun n => (((good _ (mem n)).2.2.filter_mono (wide_anti (Set.subset_union_left (t := T)))).and
    (eventually_wide_iff.2 ⟨w, fun _ => And.intro⟩)).exists
  have close' {u} (m : u ∈ closure (boxAt 0 ℓ)) : |u.1| ≤ 1 := have ⟨_, _⟩ := mem_of_closure m; abs_le.2 ⟨by linarith, by linarith⟩
  have term (n : ℕ) := eventually_term (δ := δ + ε) (η := 1 / (n + 1)) p (mul_div_cancel₀ k Φ.unit_pos.ne') eε c Set.subset_union_right (off n)
    ((seq.analytic (g n)).family.mono Set.subset_union_left)
    (fun u a v b => (good _ (mem n)).2.1 u v (close' a) (close' b) (by
      replace a := Metric.closure_ball_subset_closedBall (closure_mono boxAt_subset_ball a); replace b := Metric.closure_ball_subset_closedBall (closure_mono boxAt_subset_ball b)
      exact (dist_eq_norm u v).ge.trans ((dist_triangle_right ..).trans ((add_le_add a b).trans (by linarith))))) (tall n) lo (hi n) x0 big
    (fun Y a b c => ((good _ (mem n)).1 Y a b c).trans_eq (by ring)) r0 lt r1 (by positivity)
  choose j term thin using fun n : ℕ => ((term n).and ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (F n).width).eventually_le_const
    (show 0 < min w (1 / (n + 1 : ℝ)) from lt_min (by linarith) (by positivity))))).exists
  have probes {U} := exists_polynomialEvaluationMap_modOver (Φ := Φ) (ι := ι) (U := U) (T := T) (x := x) (by linarith) l0 (by linarith) c fun n => ⟨hi n, off n, thin n⟩
  obtain ⟨f, q, -⟩ := probes (U := fun _ => ⊥) fun _ => ⟨bot_le, .of_neutral (Class.bot _) (Class.bot _) x0.le⟩
  choose U Z le u term using fun n => term n ⟨_, q n⟩
  obtain ⟨f, q, bounded⟩ := probes fun n => ⟨le n, u n⟩
  choose into large term using fun n => term n _ (q n)
  obtain ⟨A, cA, oJ, o⟩ := Site.exists_large ((eventually_on J).and (eventually_countable_forall.2 fun n => (eventually_on (U n)).and (eventually_on (f n).graph)))
  choose G neutral rank oG onto using fun n => term n A cA (o n).2
  have main := gens_limMod_le (V := Φ.pow) (J := J) (R := (R · 0)) (G := fun n => (Φ.old (G n)).pow ι) (ε := ε * k)
    (c := r' / (r' - r) * (δ + ε + 6 * ε) * k) (half_pos k0) (fun n => ((q n).reads c).le_ball (U n)) fun n => ((q n).reads c).le_ball (Z n)
  rw [add_halves] at main
  replace main := main (((le_add_of_nonneg_right (len_nonneg ..)).trans close).trans (by gcongr))
    (eventually_of_mem most fun n m => by simpa only [same n m, baseSubspaceEmb_apply] using into n) (.of_forall large)
    ((squeeze_zero (fun _ => len_nonneg ..) onto tendsto_one_div_add_atTop_nhds_zero_nat).mono_left Nat.hyperfilter_le_atTop)
  refine ⟨_, Φ.pow.lim fun n => Φ.old (G n), Aᶜ, bounded (k / 2), Bounds.of_ht fun n => neutral_iff_le.1 (neutral n),
    le_sup_of_le_right (ball_le_ball (by linarith)), sup_le (by simp) (ball_le_ball (by linarith)), ?_,
    Φ.pow.point.on (on_ultralimit (.of_forall fun n => Φ.on_baseSubspace (oG n))), Class.sup _ (ValuedProd.lies_limMod _ (by simp) fun n => ?_) (lies_ball ..), by simpa, ?_⟩
  · exact (Φ.pow.point.rk_eq _).trans (tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp [rank]))
  · rw [Set.compl_union, compl_compl]
    exact lies_read (On.inter (On.mono (q n).off (by simp)) (o n).2) (lies_lat.2 (Φ.on_baseSubspace (On.inter (u n).off (o n).1)))
  · have one : 1 ≤ r' / (r' - r) := (one_le_div (sub_pos.2 lt)).2 (by linarith)
    rw [show (Φ.pow.lim fun n => (Φ.old (G n)).pow ι) = (Φ.pow.lim fun n => Φ.old (G n)).pow ι by simp [ValuedLimit.lim], Lax.map_pow] at main
    refine le_of_mul_le_mul_left (main.trans ?_) (half_pos k0)
    have := one_pos.trans_le one
    linear_combination 4 * ε * k * one + r' / (r' - r) * k / 2 * (small - 24 * eε + 2 * e0)

end RankTwoForms.Integers.Frames
