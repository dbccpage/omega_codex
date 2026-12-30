import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {I ι κ : Type} [Finite ι] [Finite κ]

theorem exists_point_factor {L Ω Ω' : Lin} [Sited L] [Sited Ω] [Sited Ω'] (x : Galois.Point L Ω) (y : Galois.Point L Ω')
    (s : ∀ {ι : Type} [Finite ι] (Y : Ω.Sub ι), ∃ X, x X = Y)
    (h : ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), rk ((y X).map f) ≤ rk ((x X).map f)) :
    ∃ z : Galois.Point Ω Ω', ∀ ⦃ι : Type⦄ [Finite ι] (X : L.Sub ι), z (x X) = y X := by
  have le {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y} (l : x X ≤ (x Y).comap f) : y X ≤ (y Y).comap f := by
    have := h (f.comp .fst + .snd) (X.prod Y)
    rw [Lax.map_prod, Lax.map_prod, map_prod_comp_add, map_prod_comp_add, sup_eq_right.2 (map_le_iff.2 l), x.rk_eq, ← y.rk_eq] at this
    exact map_le_iff.1 (sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right this).symm)
  have eq {ι : Type} [Finite ι] {X Y : L.Sub ι} (e : x X = x Y) : y X = y Y :=
    le_antisymm (by simpa using le (f := 1) (X := X) (Y := Y) (by simp [e])) (by simpa using le (f := 1) (X := Y) (Y := X) (by simp [e]))
  choose r e using @s
  exact ⟨⟨⟨⟨fun Y => y (r Y), (eq (by simp [e])).trans y.map_top, (eq (by simp [e])).trans y.map_bot, fun l => le (by rwa [e, e])⟩,
    fun Y => show rk (y _) = _ by rw [y.rk_eq, ← x.rk_eq, e]⟩, fun g Y => (eq (by simp [e])).trans (y.map_perm ..)⟩, fun _ _ X => eq (e _)⟩

def Tests.Mono {F : Lin} (t : Tests F) : Prop :=
  ∀ ⦃θ θ' : ℝ⦄, 0 < θ → θ ≤ θ' → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : F.Sub ι), t θ f X ≤ t θ' f X

namespace ValuedLimit
variable {𝒰 : Ultrafilter I} {F : I → Lin} [∀ i, Tensor (F i)] {t t' : ∀ i, Tests (F i)}

section
variable (V : ValuedLimit 𝒰 F t) (V' : ValuedLimit 𝒰 F t')

theorem exists_point (h : ∀ s' > 0, ∃ s > 0, ∀ᶠ i in 𝒰, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, t' i s' f X ≤ t i s f X) :
    ∃ z : Galois.Point V.K V'.K, ∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (F i).Sub ι), z (V.lim X) = V'.lim X := by
  refine (exists_point_factor V.point V'.point V.surjective fun ι κ _ _ f X => ?_).imp fun z e _ _ X => e _
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  refine le_of_tendsto (V'.depths_test f X).atTop ((eventually_gt_atTop 0).mono fun s' p => ?_)
  obtain ⟨s, q, l⟩ := h s' p
  exact (le_of_tendsto_of_tendsto (V'.tendsto_test f X p) (V.tendsto_test f X q) (l.mono fun i l => l f _)).trans ((V.depths_test f X).le_top q)

theorem exists_point_red (h : ∀ s' > 0, ∀ s > 0, ∀ᶠ i in 𝒰, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, t' i s' f X ≤ t i s f X) :
    ∃ z : Galois.Point V.K.Res V'.K, ∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (F i).Sub ι), z (red (V.lim X)) = V'.lim X := by
  refine (exists_point_factor V.redPoint V'.point V.redPoint_surjective fun ι κ _ _ f X => ?_).imp fun z e _ _ X => e _
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X
  refine le_of_tendsto (V'.depths_test f X).atTop ((eventually_gt_atTop 0).mono fun s' p => ?_)
  exact ge_of_tendsto (V.depths_test f X).zero (eventually_nhdsWithin_of_forall fun s q =>
    le_of_tendsto_of_tendsto (V'.tendsto_test f X p) (V.tendsto_test f X q) ((h s' p s q).mono fun i l => l f _))

theorem exists_iso {c : ℝ} (p : 0 < c)
    (h : ∀ s > 0, ∀ᶠ i in 𝒰, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, t' i s f X = t i (s * c) f X) :
    ∃ σ : SitedFieldEmbedding V.K V'.K, σ.Surjective ∧ (∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (F i).Sub ι), σ (V.lim X) = V'.lim X) ∧
      ∀ s > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, test s f (σ X) = test (s * c) f X := by
  obtain ⟨z, e⟩ := V.exists_point V' fun s q => ⟨_, mul_pos q p, (h s q).mono fun i h _ _ _ _ f X => (h f X).le⟩
  have k (s) (q : 0 < s) ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X) : test s f (z X) = test (s * c) f X := by
    obtain ⟨X, _, rfl⟩ := V.exists_lim X
    exact e X ▸ V'.test_lim_eq ((V.tendsto_test f X (mul_pos q p)).congr' ((h s q).mono fun i h => (h f _).symm)) q
  refine ⟨z.toSitedFieldEmbedding fun ι _ X Y => ?_, fun Y => ?_, e, k⟩
  · rw [Lin.Sub.sup_eq_map, Lin.Sub.sup_eq_map, ← z.map_prod]
    refine le_of_tendsto ((tendsto_test_atTop _ _).comp (tendsto_id.atTop_mul_const p)) ((eventually_gt_atTop 0).mono fun s q => ?_)
    exact (k s q _ _).ge.trans (test_le_rk_map _ _ q)
  · obtain ⟨X, _, rfl⟩ := V'.exists_lim Y; exact ⟨_, e X⟩

theorem unique (V V' : ValuedLimit 𝒰 F t) :
    ∃ σ : SitedFieldEmbedding V.K V'.K, σ.Surjective ∧ (∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (F i).Sub ι), σ (V.lim X) = V'.lim X) ∧
      ∀ s > 0, ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) X, test s f (σ X) = test s f X := by
  simpa using V.exists_iso V' one_pos (by simp)

end

variable {θ θ' : I → ℝ} (V : ValuedLimit 𝒰 F fun i s => t i (s * θ i)) (V' : ValuedLimit 𝒰 F fun i s => t i (s * θ' i))
  (m : ∀ᶠ i in 𝒰, (t i).Mono) (p : ∀ᶠ i in 𝒰, 0 < θ' i)
include m p

theorem exists_rescale {C : ℝ} (c : 0 < C) (h : ∀ᶠ i in 𝒰, θ' i ≤ C * θ i) :
    ∃ z : Galois.Point V.K V'.K, ∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (F i).Sub ι), z (V.lim X) = V'.lim X :=
  V.exists_point V' fun s q => ⟨s * C, mul_pos q c, by filter_upwards [m, p, h] with i m p h using m (mul_pos q p) (by nlinarith)⟩

theorem exists_rescale_red (h : Tendsto (fun i => θ i / θ' i) 𝒰 atTop) :
    ∃ z : Galois.Point V.K.Res V'.K, ∀ ⦃ι : Type⦄ [Finite ι] (X : ∀ i, (F i).Sub ι), z (red (V.lim X)) = V'.lim X :=
  V.exists_point_red V' fun s' q s r => by
    filter_upwards [m, p, h.eventually_ge_atTop (s' / s)] with i m p h
    exact m (mul_pos q p) (by rw [div_le_div_iff₀ r p] at h; linarith)

end ValuedLimit
end RankTwoForms
