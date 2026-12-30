import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank
import Gln.GaussianModel.QuaternionForms.Completion.Valuation.SeriesCorank

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Global PowerSeries
open scoped ENNReal
variable {A B k k' : Type} [Ring A] [Ring B] [OpField k] [OpField k'] {f g : k⟦X⟧}

theorem act_pow [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] (ρ : Act A B) [ρ.Unital] (a : A) (n : ℕ) : ρ (a ^ n) = ρ a ^ n := map_pow ρ.toRingHom a n

theorem level_le {G : Gauge Aᵐᵒᵖ} {G' : Gauge Bᵐᵒᵖ} (φ : A →+* B) (h : ∀ (I : RIdeal A) (I' : RIdeal B), (∀ a ∈ I, φ a ∈ I') → G' ⊤ I' ≤ G ⊤ I)
    {N : ℕ} {J : RIdeal A⟦X⟧} {J' : RIdeal B⟦X⟧} (m : X ^ N ∈ J) (l : ∀ f ∈ J, map φ f ∈ J') : G'.along C ⊤ J' ≤ G.along C ⊤ J := by
  have split {A : Type} [Ring A] (G : Gauge Aᵐᵒᵖ) (J : RIdeal A⟦X⟧) : G.along C ⊤ J = G ⊤ ((img X ⊔ J).pull C) + G.along C ⊤ (J.colon X) := by
    rw [← Gauge.add_of_le _ (le_top (a := img X ⊔ J)) le_sup_right, Gauge.sup_self, Gauge.img_left,
      G.along_eq_pull le_top fun f _ => ⟨constantCoeff f, Submodule.mem_sup_left (mem_img.2 (X_dvd_iff.2 (by simp)))⟩]
    rfl
  induction N generalizing J J' with
  | zero => simp [RIdeal.eq_top_iff.2 (by simpa using l _ m : 1 ∈ J')]
  | succ N i =>
    rw [split G, split G']
    refine add_le_add (h _ _ fun a n => ?_) (i (by simpa [pow_succ'] using m) fun f n => by simpa using l _ n)
    obtain ⟨x, n⟩ := mem_img_sup.1 n
    exact mem_img_sup.2 ⟨map φ x, by simpa using l _ n⟩

theorem exists_inverse (φ : k →ₒ k') (s : Surjective φ) : ∃ ψ : k' →ₒ k, LeftInverse ψ φ ∧ LeftInverse φ ψ := by
  choose ψ e using s
  refine ⟨⟨⟨⟨⟨ψ, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, fun _ _ => ?_, fun a => (φ.rank_map _).symm.trans (congrArg _ (e a))⟩, fun _ => ?_, e⟩ <;>
    apply φ.injective
  all_goals simp [e]

theorem seriesRank_map_of_surjective (φ : k →ₒ k') (s : Surjective φ) (f : k⟦X⟧) : SRk ⊤ (img (φ.toNHom.series f)) = SRk ⊤ (img f) := by
  have le {k k' : Type} [OpField k] [OpField k'] (φ : k →ₒ k') (f : k⟦X⟧) : SRk ⊤ (img (φ.toNHom.series f)) ≤ SRk ⊤ (img f) := by
    rw [corank_eq_iSup f, corank_eq_iSup]
    refine iSup_mono fun N => level_le φ.toNHom.toRingHom (fun I I' l => ?_) (Submodule.mem_sup_right (self_mem_img _)) fun g m => ?_
    · rw [← img_one (A := k), img, Rk_span]
      exact le_iInf₂ fun a m => (Rk.anti_right (img_le.2 (l a (by simpa using m)))).trans (by simp)
    · simpa [NHom.series_apply₁] using RIdeal.mem_push (map φ.toNHom.toRingHom) m
  obtain ⟨ψ, i, -⟩ := exists_inverse φ s
  have : ψ.toNHom.series (φ.toNHom.series f) = f := by ext; simpa using i _
  exact (le φ f).antisymm (by simpa only [this] using le ψ (φ.toNHom.series f))

variable (k) in
private def model : Puiseux k := (nonempty_puiseux k).some

theorem seriesRank_mul (f g : k⟦X⟧) : SRk ⊤ (img (f * g)) = SRk ⊤ (img f) + SRk ⊤ (img g) := by simp [Orders.corank_eq_len_series (model k), len_mul]
theorem seriesRank_pow (f : k⟦X⟧) (n : ℕ) : SRk ⊤ (img (f ^ n)) = n * SRk ⊤ (img f) := by induction n <;> simp [pow_succ, seriesRank_mul, add_mul, *]

theorem seriesRank_idempotent_mul_add {q : k} (i : q * q = q) (p : q ⫫ f) : SRk ⊤ (img (C q * f + (1 - C q))) = .ofReal ‖q‖ * SRk ⊤ (img f) := by
  have := len_mix (E := (model k).carrier) (e := Orders.series (model k) (C q)) (a := Orders.series (model k) f) (b := 1)
    (by rw [← 𝒪.coe_mul, ← map_mul, ← map_mul, i]) (𝒪.v_nonneg _) (by apart) (by apart)
  simpa [Orders.corank_eq_len_series (model k)] using this

theorem isUnit_of_seriesRank_eq_zero (h : SRk ⊤ (img f) = 0) : IsUnit f := by
  rw [Orders.corank_eq_len_series (model k), len_eq_zero_iff, Orders.rks_series] at h
  exact Series.isUnit_of_constantCoeff (isUnit_iff_rank.2 h)

theorem seriesRank_map_smul {R : Type} [NRing R] [HasConst R] (m : R →* k⟦X⟧) (g : 𝔖) (a : R) : SRk ⊤ (img (m (g • a))) = SRk ⊤ (img (m a)) := by
  obtain ⟨θ, u, -, e⟩ := HasConst.serves R g ∅ (fun _ => a) countable_empty (by simp)
  simpa [seriesRank_mul, img_unit (u.map m)] using congrArg (fun a => SRk ⊤ (img (m a))) (e 0).symm

theorem regular (h : SRk ⊤ (img f) ≠ ∞) (e : f * g = 0) : g = 0 := by
  ext m
  by_contra n
  obtain ⟨N, l⟩ := exists_nat_gt ((m + 1) * (SRk ⊤ (img f)).toReal / ‖coeff m g‖)
  refine ((div_lt_iff₀ (norm_pos_iff.2 n)).1 l).not_ge (Global.rank_coeff_le (f := f) (fun _ => ?_) (by simp) (by simp [e]))
  exact (SRk.anti_right le_sup_left).trans (ENNReal.ofReal_toReal h).ge

theorem seriesRank_pow_X_pow_le (f : k⟦X⟧) (N : ℕ) : SRk (img (f ^ N)) (img (X ^ N)) ≤ N * .ofReal ‖constantCoeff f‖ := by
  induction N with
  | zero => simp
  | succ N i =>
    grw [SRk.triangle _ (img (f * X ^ N)), Nat.cast_succ, add_mul, one_mul, ← i, ← seriesRank_X]
    refine add_le_add ?_ ?_
    · simpa [pow_succ'] using SRk.smul_le f (img (f ^ N)) (img (X ^ N))
    · simpa [pow_succ, (commute_X_pow f N).eq] using SRk.smul_le (X ^ N) (img f) (img X)

theorem eq_of_dvd {f g : A⟦X⟧} (h : ∀ n, X ^ n ∣ f - g) : f = g := sub_eq_zero.1 (ext fun n => X_pow_dvd_iff.1 (h (n + 1)) n n.lt_succ_self)

end QuaternionForms.Twist
