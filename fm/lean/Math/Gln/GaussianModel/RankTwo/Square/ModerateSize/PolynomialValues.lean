import Gln.GaussianModel.RankTwo.Square.ModerateSize.FarImageRates
import Gln.GaussianModel.Foundations.Motives.Reductions.ConstantMaps
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lin.Sub Filter Topology Set Real

theorem abs_excess_sub_excess_sup_le {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {u s k e n y : α} (a : u ⊔ k ≤ s) (b : y ≤ s ⊓ e) (r : rk s = rk y + rk k)
    (h : exc n k ≤ rk (e ⊓ n)) : |exc y n - exc u (n ⊔ k)| ≤ rk (e ⊓ k) + (rk y - exc u k) := by
  have ⟨us, ks⟩ := sup_le_iff.1 a; have ⟨ys, ye⟩ := le_inf_iff.1 b
  have i : exc y (n ⊔ k) ≤ exc s (u ⊔ k) + exc u (n ⊔ k) := by grw [excess_triangle₄ _ (u ⊔ k), excess_sup_le₂ u k, excess_eq_zero₂.2 (le_sup_right (a := n)), ys, add_zero]
  have j : exc u (n ⊔ k) ≤ exc s (y ⊔ k) + exc y n := by grw [excess_triangle₄ _ (y ⊔ k), excess_sup_right_le, us]
  have l : exc y n - exc y (n ⊔ k) ≤ exc e n - exc e (n ⊔ k) := by simp only [← excess_inf_of_le₄ le_sup_left]; gcongr
  rw [excess_of_ge₂ a] at i; rw [excess_of_ge₂ (sup_le ys ks)] at j; rw [excess_eq_rank_sub_rank_inf₂ e n] at l
  have : rk (e ⊔ k) ≤ rk (e ⊔ (n ⊔ k)) := by gcongr; simp
  have : rk (y ⊓ k) ≤ rk (e ⊓ k) := by gcongr
  simp only [exc, abs_le] at i j l h ⊢
  constructor <;> linarith [rk_sup_add_inf e k, rk_sup_add_inf y k, rk_mono a]

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  {F : Q.Factor} {U N X Y : L.Sub ι} {θ δ η ℓ h : ℝ} {x : PrimePlace L} (c : Cancel F.sites ⊥ (F.T (ℓ * h)))

def values (U : L.Sub ι) (t : Posn) : L.Sub ι := c.down (U ⊔ (F.K (strip t ℓ h)).pow ι)

theorem values_prod (U : L.Sub ι) (V : L.Sub κ) (t) : values c (U.prod V) t = (values c U t).prod (values c V t) := by
  have e (K : L.Sub Unit) : K.pow (ι ⊕ κ) = (K.pow ι).prod (K.pow κ) := by ext; simp
  rw [values, e, ← Lin.Sub.prod_sup]; ext y; simp [values, Cancel.mem_down, forall_and]

theorem values_right (U : L.Sub ι) (t) : values c (U.right κ) t = (values c U t).right κ := by
  rw [values, ← pow_right, ← right_sup]; ext y; simpa [values, Cancel.mem_down] using forall_comm

variable (F ℓ h) in
structure Fits : Prop where
  length : 0 < ℓ
  thick : 0 < h
  le : ℓ * h ≤ F.width

namespace Fits
variable (f : Fits F ℓ h)
include f

theorem rk_T : rk (F.T (ℓ * h)) = ℓ * h / F.width := eq_div_of_mul_eq F.width_ne_zero ((mul_comm ..).trans (F.rk_T (mul_pos f.length f.thick).le f.le))

theorem abs_excess_sub_le₃ {Ω : Lin} [Ranked Ω] (r : Spec L Ω) (o : On F.sitesᶜ N) (U t) : let K := (F.K (strip t ℓ h)).pow ι; let E := (F.T (ℓ * h)).pow ι
    |exc (r ((U ⊔ K) ⊓ E)) (r N) - exc (r U) (r N ⊔ r K)| ≤ exc E K - exc (r E) (r K) + (exc U K - exc (r U) (r K)) := by
  intro K E
  have p : Profile (strip t ℓ h) := profile_strip f.thick.le
  have m : mass (strip t ℓ h) = ℓ * h := mass_strip f.length.le
  have i : E ⊓ K = ⊥ := by rw [← Lin.Sub.pow_inf, inf_comm, F.K_inf_T_eq_bot p m.ge f.le]; simp
  have j : E ⊔ K = ⊤ := by rw [← Lin.Sub.pow_sup, F.T_sup_K p m.le]; simp
  have k : rk (U ⊔ K) = rk ((U ⊔ K) ⊓ E) + rk K := by
    have a := rk_sup_add_inf (U ⊔ K) E; have b := rk_sup_add_inf E K
    rw [sup_assoc, sup_comm K, j, sup_top_eq] at a; rw [i, j, rk_bot] at b; linarith
  refine (abs_excess_sub_excess_sup_le (r.sup_le U K) (r.inf_le _ E) (by simpa only [r.rk_eq] using k) ?_).trans ?_
  · grw [r.excess_spec_le, ← r.inf_le, r.rk_eq, inf_comm, exc_pow_eq_rk_mul_one_sub (F.indep_K o _), rk_inf_pow (F.indep_T o _), F.corank_kernel_eq_mass_div_width p (m.trans_le f.le), m, f.rk_T]
  · rw [excess_eq_rank_sub_rank_inf₂ E, excess_eq_rank_sub_rank_inf₂ (r E), i, rk_bot, r.rk_eq, r.rk_eq, exc.eq_1 U]; linarith

theorem exc_values_eq_jets_strip (u : On c.newᶜ U) (o : On (F.sites ∪ c.new)ᶜ N) (t) : exc (values c U t) N = F.jets (strip t ℓ h) U N := by
  have := f.abs_excess_sub_le₃ (Emb.id L).toSpec (On.mono o (compl_subset_compl.2 subset_union_left)) U t
  simp only [Emb.toSpec_apply, Emb.id_apply, sub_self, add_zero, abs_nonpos_iff, sub_eq_zero] at this
  have k := c.off_new (F.on_K (strip t ℓ h))
  rw [values, c.excess_down_left_eq_div (by in_class) o, Factor.jets, mass_strip f.length.le, ← this]; simp [f.rk_T, rk_bot, div_div_eq_mul_div, mul_comm]

theorem dist_values (u : On c.newᶜ U) (o : On (F.sites ∪ c.new)ᶜ N) (t) :
    dist (values c U t) N = 2 * F.jets (strip t ℓ h) U N + rk N - F.jets (strip t ℓ h) U ⊥ := by
  rw [dist_eq_two_mul_excess, f.exc_values_eq_jets_strip c u o, ← f.exc_values_eq_jets_strip c u (Class.bot _), excess_bot₂]

theorem exists_cancel [HasCopies L] {S : Set Site} (s : S.Countable) (U : L.Sub ι) :
    ∃ c : Cancel F.sites ⊥ (F.T (ℓ * h)), c.In Neutral ∧ Disjoint S c.new ∧ On c.newᶜ U := by
  obtain ⟨T, t, o⟩ := exists_on U
  obtain ⟨c, n, d⟩ := (Integers.rich (L := L) le_rfl).exists_cancel (exchangeable_of_constants_le le_rfl ⊥) (F.neutral_T _) (bot_lt_iff_ne_bot.2 fun e =>
    (div_pos (mul_pos f.length f.thick) F.width_pos).ne' (f.rk_T ▸ rk_eq_zero.2 e)) F.countable (Class.bot _) (F.on_T _) (s.union t)
  rw [disjoint_union_right] at d
  exact ⟨c, n, d.1.symm, On.mono o d.2.subset_compl_left⟩

end Fits

variable [Q.Crossings] (r : Q.Regular x)
include r

theorem reductionRankModulo_down {S E} (c : Cancel S ⊥ E) (n : c.In Neutral) (t : 0 < θ) (a : On c.newᶜ X) (b : On c.newᶜ Y) :
    Q.reductionRankModulo x θ (c.down X) (c.down Y) = Q.reductionRankModulo x θ (X ⊓ E.pow ι) (Y ⊓ E.pow ι) / rk E := by
  let f := Motives.mapAt x.2 (θ * Q.unit x) (c.along ι)
  have inj : Function.Injective f := by
    have k : (c.along ι).preimage ⊥ = ⊥ := by simpa [Cancel.down, -Cancel.down_bot] using c.down_bot (κ := ι)
    have := (Motives.redConst x.2 (θ * Q.unit x)).map_preimage (n.along (κ := ι)) (Class.bot _)
    rw [k, PHom.map_bot, PHom.map_bot] at this; exact Lin.Map.injective_iff _ |>.2 this.symm
  have := c.off_new c.on_top
  have e {X : L.Sub ι} (o : On c.newᶜ X) : f.image (Q.red x θ (c.down X)) = (Q.red x θ (X ⊓ E.pow ι ⊓ c.Q.pow ι)).left _ := by
    have range := c.range_along (κ := ι); simp only [pow_bot, sup_bot_eq, bot_sup_eq] at range
    refine eq_of_le_of_rk_le ((Motives.mapAt_redAt n.along _).trans_eq ?_) ?_
    · rw [Cancel.down, Lin.Map.image_preimage, range, ← pow_left, ← left_inf, Lax.map_left, pow_bot, sup_bot_eq, inf_comm, Lin.Sub.pow_inf, inf_assoc]
    · rw [f.rk_image_eq _ inj, rk_left, Spec.rk_eq, Spec.rk_eq, c.rk_down o, le_div_iff₀ c.pos, rk_inf_pow (On.indep_compl c.on_Q (by in_class)).symm]
      simp only [pow_bot, excess_bot₂, Nat.card_fin]; linear_combination rk (X ⊓ E.pow ι) * c.scale
  have k (X Y) : exc X Y = exc (f.image X) (f.image Y) := by simp only [exc, ← f.gc.l_sup, f.rk_image_eq _ inj]
  have p := c.pos; have s := c.scale; rw [rk_bot, sub_zero] at p s
  rw [r.reductionRankModulo_eq t, k, e a, e b, excess_left₂, ← r.reductionRankModulo_eq t, Q.reductionRankModulo_inf_pow x θ (by in_class) (by in_class) c.on_Q,
    eq_div_iff p.ne', Nat.card_fin]
  linear_combination Q.reductionRankModulo x θ (X ⊓ E.pow ι) (Y ⊓ E.pow ι) * s

theorem Fits.reductionRankModulo_values (f : Fits F ℓ h) (n : c.In Neutral) (p : 0 < θ) (u : On c.newᶜ U) (o : On (F.sites ∪ c.new)ᶜ N) (t) :
    |Q.reductionRankModulo x θ (values c U t) N - F.far x θ (strip t ℓ h) U N| ≤
      F.width / (ℓ * h) * Nat.card ι * Q.loss x θ (F.T (ℓ * h)) (F.K (strip t ℓ h)) + (F.jets (strip t ℓ h) U ⊥ - F.far x θ (strip t ℓ h) U ⊥) := by
  have o' := On.mono o (compl_subset_compl.2 subset_union_left)
  have k := c.off_new (F.on_K (strip t ℓ h))
  have w := div_pos F.width_pos (mul_pos f.length f.thick)
  have e := reductionRankModulo_down r c n p (X := U ⊔ (F.K (strip t ℓ h)).pow ι) (by in_class) (On.mono o (compl_subset_compl.2 subset_union_right))
  have le := (Q.red x θ).mono (inf_le_right (a := U ⊔ (F.K (strip t ℓ h)).pow ι) (b := (F.T (ℓ * h)).pow ι))
  rw [c.down_off o, r.reductionRankModulo_eq p (_ ⊓ _), Motives.redAt_inf_pow (F.indep_T o' _), excess_eq_rank_sub_rank_inf₂, inf_comm (Q.red x θ N), ← inf_assoc,
    ← Lax.map_pow, inf_eq_left.2 le, ← excess_eq_rank_sub_rank_inf₂, f.rk_T, div_eq_inv_mul, inv_div] at e
  have i := f.abs_excess_sub_le₃ (Q.red x θ) o' U t; dsimp only at i
  grw [values, e, r.far_eq F p o', mass_strip f.length.le, ← mul_sub, abs_mul, ← Lax.map_pow, i, abs_of_pos w]
  simp only [← r.reductionRankModulo_eq p, Factor.jets, Factor.far, mass_strip f.length.le, bot_sup_eq, excess_pow, reductionRankModulo_pow, loss]
  exact le_of_eq (by ring)

variable (F) in
theorem dist_red_K (l : 0 ≤ ℓ) (p : 0 ≤ h) (t : 0 < θ) (ξ : Posn) :
    dist (Q.red x θ (F.K (strip (ξ + x.1.frob) ℓ h))) (Q.red x θ (F.K (strip ξ ℓ h))) ≤ 2 * ℓ * exp (-ξ.1) * F.width⁻¹ * θ := by
  have d : 0 ≤ θ / exp ξ.1 := by positivity
  have k := reductionRankModulo_enlargedScale (ξ := ξ) (ℓ := ℓ) F r.pos p d
  rw [div_mul_cancel₀ _ (exp_ne_zero _), r.reductionRankModulo_eq t, excess_eq_zero₂] at k
  have e : rk (F.K (strip (ξ + x.1.frob) ℓ h)) = rk (F.K (strip ξ ℓ h)) := by rw [← shift_strip, ← F.tr_K (profile_strip p), (Θ.tr _).rk_eq (F.K_mem _)]
  grw [dist_comm, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, e, ← k, Spec.excess_spec_le, add_comm _ h, excess_thicker_strip_le F l p d, exp_neg]
  exact le_of_eq (by ring)

omit r in
theorem Fits.tendsto_loss (f : Fits F ℓ h) (t : 0 < θ) (ξ : Posn) : Tendsto (fun x => Q.loss x θ (F.T (ℓ * h)) (F.K (strip (ξ + x.1.frob) ℓ h))) Q.regular (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ n => .of_forall fun _ => n.trans_le (by simp), fun ε e => ?_⟩
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (half_pos e) (2 * ℓ * exp (-ξ.1) * F.width⁻¹)
  have ⟨l, p, m⟩ := f; have := F.width_pos
  have z (t) : exc (F.T (ℓ * h)) (F.K (strip t ℓ h)) = rk (F.T (ℓ * h)) := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_comm, F.K_inf_T_eq_bot (by profile) (mass_strip l.le).ge m, rk_bot, sub_zero]
  filter_upwards [Q.eventually_regular, ((Q.tendsto_loss (P := ⊤) (X := F.T (ℓ * h)) (Y := F.K (strip ξ ℓ h)) (by simp) (by simp)
    (lt_min d t)).mono_left inf_le_left).eventually_le_const (half_pos e)] with x r i
  refine (Q.loss_anti _ _ (min_le_right δ θ)).trans_lt ?_
  have j := (excess_le_dist₂ ..).trans ((dist_red_K F r l.le p.le (lt_min d t) ξ).trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)))
  simp only [loss, z, r.reductionRankModulo_eq (lt_min d t)] at i ⊢
  grw [excess_triangle₄ _ (Q.red x _ (F.K (strip (ξ + x.1.frob) ℓ h))), j] at i; linarith

end RankTwoForms.Square.Moderate
