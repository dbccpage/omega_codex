import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.ExactPairs
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Ultrapower

noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}

theorem IsPair.anti {L : Lin} [Tensor L] [ValuedField L] {x y : Ω.Sub Unit → L.Sub Unit} {s t} (h : v.IsPair t x y) (l : s ≤ t) : v.IsPair s x y := by
  refine ⟨h.left, h.right, h.const, fun X a Y b c d => le_trans ?_ (h.keeps X (l.1 a) Y (l.1 b) c d)⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 l.2) (sub_nonneg.2 ((h.left.point red).rk_pair_le (.inl c) (.inl d)))

section
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ i, Tensor (L i)] {x : ∀ i, Ω.Sub Unit → (L i).Sub Unit} (h : ∀ i, v.IsValue (x i))
include h

theorem hasLim_value {X} (r : X ∈ v.regular) : HasLim (x · X) := let ⟨_, c, o⟩ := exists_on X; .of_on c fun i => (h i).on r o

theorem isValue_ultralimit : v.IsValue fun X => ulim 𝒰 (x · X) where
  rk_eq {X} r := have := hasLim_value h r
    tendsto_nhds_unique (tendsto_rk_ultralimit (𝒰 := 𝒰) (X := (x · X))) (tendsto_const_nhds.congr fun i => ((h i).rk_eq r).symm)
  map_perm g r := by have := hasLim_value h r; simp [fun i => (h i).map_perm g r]
  rk_sup_le {s} r := by
    have (X : s) := hasLim_value h (r X.2)
    rw [← Finset.sup_attach, ← ultralimit_finsetSup (X := fun i (X : s) => x i X)]
    exact le_of_tendsto' (tendsto_rk_ultralimit (𝒰 := 𝒰) (X := fun i => s.attach.sup fun X => x i X)) fun i => by
      rw [Finset.sup_attach]; exact (h i).rk_sup_le r

end

theorem eventually_of_exact (Q : Finset (Ω.Sub Unit) × ℕ → (ℝ → Ω.Sub Unit → Ω.Sub Unit → ℝ) → Prop)
    (h : ∀ (p : v.Pair) (l : Filter _) [l.NeBot] (f : _ → ℝ → _ → _ → ℝ), Tendsto (fun t : _ × ℕ => 1 / (t.2 + 1 : ℝ)) l (𝓝 0) →
      (∀ s > 0, ∀ X ∈ v.regular, ∀ Y ∈ v.regular, Tendsto (f · s X Y) l (𝓝 (excMod s (p.x X) (p.y Y)))) → ∀ᶠ t in l, Q t (f t)) :
    ∃ t₀, ∀ᶠ t in atTop, ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : Ω.Sub Unit → L.Sub Unit), v.IsPair t x y → ∀ θ > 0,
      Q t₀ fun s X Y => excMod (s * θ) (x X) (y Y) := by
  classical
  suffices ∃ t, ∀ (L : Lin) [Tensor L] [ValuedField L] (x y : Ω.Sub Unit → L.Sub Unit), v.IsPair t x y → ∀ θ > 0,
    Q t fun s X Y => excMod (s * θ) (x X) (y Y) from this.imp fun t k => (eventually_ge_atTop t).mono fun _ l L _ _ x y p => k L x y (p.anti l)
  by_contra! k
  choose L _ _ x y p θ pos bad using k
  obtain ⟨𝒰, l⟩ := Ultrafilter.exists_le (atTop : Filter (Finset (Ω.Sub Unit) × ℕ))
  rw [← prod_atTop_atTop_eq] at l
  have : Unbounded (𝒰 : Filter (Finset (Ω.Sub Unit) × ℕ)) := ⟨_, tendsto_snd.mono_left l⟩
  have z := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_snd.mono_left l)
  obtain ⟨V, -⟩ := exists_valuedProd 𝒰 L (.of_forall pos)
  have a t := (p t).left; have b t := (p t).right
  have left := (isValue_ultralimit (𝒰 := 𝒰) a).point V.point
  refine (h ⟨V.K, _, _, left, (isValue_ultralimit b).point V.point, fun c => by simp only [fun t => (p t).const c], fun {X Y} c d => ?_⟩ 𝒰 _ z
    fun s q X r Y r' => ?_).exists.elim bad
  · have := hasLim_value a (.inl c); have := hasLim_value a (.inl d)
    suffices exc X Y ≤ exc (red (V.lim (x · X))) (red (V.lim (x · Y))) by
      simpa only [exc, ValuedLimit.lim, (left.point red).rk_eq (.inl d), sub_le_sub_iff_right]
    refine ge_of_tendsto (tendsto_excMod_zero ..) (eventually_nhdsWithin_of_forall fun s (q : 0 < s) => ?_)
    have z := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_snd.mono_left l)).const_sub (exc X Y)
    refine (sub_zero _).ge.trans (le_of_tendsto_of_tendsto z (V.tendsto_excMod_lim (.of_forall pos) _ _) ?_)
    filter_upwards [l ((eventually_ge_atTop {X, Y}).prod_mk (eventually_gt_atTop 0))] with t m
    have := (le_div_iff₀' (Nat.cast_pos.2 m.2)).2 ((p t).keeps X (m.1 (by simp)) Y (m.1 (by simp)) c d)
    refine le_trans ?_ (red_le_excMod _ _ (mul_pos q (pos t)))
    simp only [exc, Function.comp, red.rk_eq, (a t).rk_eq (.inl d)]; linarith
  · have := hasLim_value a r; have := hasLim_value b r'
    exact V.tendsto_excMod_lim (.of_forall pos) (x · X) (y · Y)

end SteinbergRankThree.Surface.Var
