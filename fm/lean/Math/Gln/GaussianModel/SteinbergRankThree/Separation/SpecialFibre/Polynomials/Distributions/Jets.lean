import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Distributions.Operators

noncomputable section
namespace SteinbergRankThree.Separation.JetDual
open GaussianFoundations Maass Maass.Adic Coordinates Filter Topology

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  {𝒜 : Adic σ F K} {ι : σ → Type} [∀ i, Fintype (ι i)] (T : JetDual 𝒜) {z : Fin 3 → F} (hz : LinearIndependent ℚ_[ℓ] z) (g : Addrˣ) {w w' : ℝ}
  {f f' : ∀ i, Matrix (ι i) (ι i) (Pol F)} (R : Chart ι) (d : Disjoint R.sites T.chart.sites)

omit [IsUltrametricDist F] [Complete K] [∀ i, Fintype (ι i)] in
include d in
theorem disjoint_move {p : Equiv.Perm Site} (h : ∀ s ∈ T.chart.sites, p s = s) : Disjoint (R.move p).sites T.chart.sites := by
  simpa [Finset.image_congr (g := id) h] using (Finset.disjoint_image p.injective).2 d

include hz in
theorem one_sub_rk_null (p : 0 < w) : 1 - rk (T.null z w) ≤ (mass T.thick)⁻¹ * w ^ 3 := by
  rw [null, rk_ker _ _ (isCond_kills (T.bounded_pairing hz w)), T.full, sub_le_comm]
  have m := mass_pos T.isThickness T.pos
  have a := T.isThickness.tendsto_ncard_jets (isLevel_stdLevel σ)
  have := le_share_of_card (T.pairing z w) <| ((a.sub (hasSize_idx (isLevel_stdLevel σ).poly p.le).tendsto).div a m.ne').congr fun i => by
    have : unitDeg (stdLevel σ) i ≠ 0 := mul_ne_zero (σ.N_pos i).ne' (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
    rw [Pi.div_apply, Nat.cast_pow, ← sub_div, div_div_div_cancel_right₀ (by positivity), ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  simpa [sub_div, m.ne', inv_mul_eq_div] using this

@[simps sites sub] def jets (hz : LinearIndependent ℚ_[ℓ] z) (g : Addrˣ) : Jets K where
  sites := T.chart.sites
  countable := T.chart.sites.countable_toSet
  sub c t := (T.proj g c t).range
  null := T.null z
  unit := (mass T.thick)⁻¹
  matrices := {M | ∃ (ι : σ → Type) (_ : ∀ i, Fintype (ι i)) (R : Chart ι) (d f w : _), IsPolyMatrix z w f ∧ T.act z R d f = M}
  unit_pos := inv_pos.2 (mass_pos T.isThickness T.pos)
  on_sub _ _ := (on_op ..).image (Class.top _)
  on_null _ := on_ker ..
  sub_union := T.proj_union g
  sub_inf := T.proj_inf g
  sub_empty _ := by simp [T.proj_eq_zero g (.inl rfl)]
  sub_zero _ := by simp [T.proj_eq_zero g (.inr rfl)]
  null_anti w _ l := ker_mono _ _ fun _ _ k => Null.comp k fun i (n : Idx (stdLevel σ) w i) j => (n j).castLE (by gcongr)
  rk_null := T.one_sub_rk_null hz
  perm_mem := by
    rintro p _ h ⟨ι, _, R, d, f, w, k, rfl⟩
    exact ⟨ι, ‹_›, _, T.disjoint_move R d h, f, w, k, (T.perm_act R d h _).symm⟩
  commute := by
    rintro _ ⟨ι, _, R, d, f, w, k, rfl⟩ _ ⟨κ, _, R', d', f', w', k', rfl⟩
    refine eventually_freshPerms.2 ((Site.eventually_subset (R.sites ∪ R'.sites).countable_toSet).mono fun A l p h n => ?_)
    rw [T.perm_act R' d' h (T.disjoint_move R' d' h)]
    refine T.act_comm hz R d _ _ (Finset.disjoint_right.2 (Finset.forall_mem_image.2 fun s a b => ?_)) k k'
    exact Finset.disjoint_left.1 d' a (n s (l (by simp [a])) (l (by simp [b])))

theorem isPoly_act (h : IsPolyMatrix z w f) (_ : 0 < w) : (T.jets hz g).IsPoly w (T.act z R d f) :=
  ⟨Subring.subset_closure (.inl ⟨ι, ‹_›, R, d, f, w, h, rfl⟩), T.act_mem_proj hz g R d h, fun _ => T.act_mem_null hz R d h⟩

end SteinbergRankThree.Separation.JetDual
