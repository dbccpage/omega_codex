import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.PermutationMatrix

noncomputable section
namespace RankTwoForms.Integers.Orbits.Row
open GaussianFoundations Maass Planes Filter Topology
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable {τ : Scale} {Q Z : Width τ} {R : (τ → Qbar) → Prop} {α μ : Type} [Finite μ] {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} {𝒜' : Ordinary Z R K}
  {ℬ : Ordinary (Q.mul Z) R K} [PolyClosed R] [Q.Linear] (x : Row α 𝒜) (e : ∀ i, Nat.card μ * Q i = Z i) (w : 𝒜.Widens ℬ.toActs) (w' : 𝒜'.WidensRight ℬ.toActs)

def widen : Row α 𝒜' where
  pt := x.pt
  powers := x.powers
  small k θ p := by
    have n : Nat.card μ ≠ 0 := fun z => have ⟨i⟩ := τ.𝒰.neBot.nonempty; (Z.pos i).ne (by rw [← e, z, zero_mul])
    have h := x.small k (θ := Nat.card μ * θ) (by positivity)
    rw [show Q.len (Nat.card μ * θ) = Z.len θ from funext fun i => by simp only [Width.len, ← e]; push_cast; ring_nf] at h
    exact ⟨h.1, ((Ordinary.widens_res w).scalar (Ordinary.widensRight_res w') h.1).trans h.2⟩
  apart j k n := by
    have h := (invertibles 𝒜.toActs).pow_mem ⟨x.sub_pow j k, (Lin.Map.injective_iff_surjective _ rfl).1 (x.apart n)⟩ (Nat.card μ)
    simp only [Pi.pow_def, ← pow_mul', e] at h
    dsimp only; rw [w.scalar w' h.1]; exact (Lin.Map.injective_iff_surjective _ rfl).2 h.2

variable [Z.Linear] {D : α →₀ ℝ} {σ b : ℝ}

theorem torsion_widen {A} (o : ∀ k, On (𝒜.sites ∪ 𝒜'.sites ∪ ℬ.sites)ᶜ (A k)) (z : 0 ≤ D) (p : σ ∈ Set.Icc 0 1) :
    (x.widen e w w').torsion A D σ ≤ x.torsion A ((Nat.card μ : ℝ) • D) σ + 1 := by
  have n : (1 : ℝ) ≤ Nat.card μ := have ⟨i⟩ := τ.𝒰.neBot.nonempty; Nat.one_le_cast.2 (Nat.pos_of_mul_pos_right (e i ▸ Z.pos i))
  have h (j : ℕ) : Nat.card μ * (x.widen e w w').count A D j ≤ x.count A ((Nat.card μ : ℝ) • D) (Nat.card μ * j) := by
    induction j with
    | zero => simp [count]
    | succ j ih =>
      have l : (ℬ.res.swap e).image (x.window μ A ((Nat.card μ : ℝ) • D) (Nat.card μ * j) (Nat.card μ)) ≤ ((x.widen e w w').window Unit A D j 1).pow μ := by
        refine Lin.Map.image_le_iff.2 fun y h => Lin.Map.mem_preimage.2 (Lin.Sub.mem_pow.2 fun k => ?_)
        refine image_window_le (x := x) (x' := x.widen e w w') rfl e (HasValue.comp (x := (ValuedField.red (K := K)).toSpec) (.ofMat _) (ℬ.red_op _ _ (Entries.one.submatrix ..)))
          (w.match_swap e w' k) ((Ordinary.widens_res w).match_swap e (Ordinary.widensRight_res w') k) (fun l y h => ?_) (fun k => by sites [o k]) (fun k => by sites [o k])
          z j.cast_nonneg (Lin.Map.mem_image.2 ⟨y, h, by simp [Acts.swap]⟩)
        simpa [Acts.swap] using Lin.Sub.mem_pow.1 (ℬ.op_mem_pow _ _ (Entries.one.submatrix ..) (ℬ.stable (by sites [o l])) h) k
      have r := rk_mono l
      rw [Lin.Map.rk_image_eq _ _ ((Ordinary.widens_res w).swap_swap e).injective, rk_pow, window, window, Acts.rk_window _ _ (by positivity) (by positivity) le_rfl,
        Acts.rk_window _ _ j.cast_nonneg zero_le_one (by simp), Nat.card_unique (α := Unit)] at r
      rw [Nat.cast_succ, mul_add_one]; unfold count at ih ⊢; push_cast at r; linarith
  refine torsion_le _ fun a l => le_of_mul_le_mul_left ?_ (one_pos.trans_le n)
  grw [count, 𝒜'.res.count_mono le_rfl (Nat.le_ceil a), ← count, h, x.count_le p.1 (by positivity)]
  nlinarith [x.torsion_nonneg (A := A) (D := (Nat.card μ : ℝ) • D) p.1, mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one l).le p.1, p.2]

theorem eventually_thin_smul {P : (α →₀ ℝ) → Prop} (n : ℕ) (h : ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → P D) : ∀ᶠ ε in 𝓝[>] 0, ∀ D, Thin ε D → P ((n : ℝ) • D) := by
  obtain ⟨ε, h, p⟩ := (h.and self_mem_nhdsWithin).exists
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p (n : ℝ)
  filter_upwards [Ioc_mem_nhdsGT d] with _ i D t
  exact h _ fun k => ⟨mul_nonneg n.cast_nonneg (t k).1, (mul_le_mul_of_nonneg_left ((t k).2.trans i.2) n.cast_nonneg).trans l.le⟩

variable {x} [Infinite α]

theorem Circle.integral_widen {A} (h : x.Circle A σ b) (o : ∀ θ k, On (𝒜.sites ∪ 𝒜'.sites ∪ ℬ.sites)ᶜ (A θ k)) (z : 0 ≤ D) (θ₀) :
    ∫ θ in Adele.cell 1, (x.widen e w w').torsion (A (θ₀ + θ)) D σ ≤ (∫ θ in Adele.cell 1, x.torsion (A (θ₀ + θ)) ((Nat.card μ : ℝ) • D) σ) + 1 := by
  have i := (h.continuous_torsion (smul_nonneg (Nat.card μ).cast_nonneg z : 0 ≤ (Nat.card μ : ℝ) • D)).onCellAt θ₀
  refine (MeasureTheory.integral_mono_of_nonneg (.of_forall fun _ => torsion_nonneg _ h.mem.1) (i.add (MeasureTheory.integrable_const 1))
    (.of_forall fun _ => x.torsion_widen e w w' (o _) z h.mem)).trans_eq ?_
  rw [MeasureTheory.integral_add' i (MeasureTheory.integrable_const 1)]; simp

theorem Circle.widen {A} (h : x.Circle A σ b) (o : ∀ θ k, On (𝒜.sites ∪ 𝒜'.sites ∪ ℬ.sites)ᶜ (A θ k)) : (x.widen e w w').Circle A σ (b + 1) :=
  ⟨fun θ k => by sites [o θ k], h.tendsto_rk, h.near, fun M θ₀ η p => (eventually_thin_smul (Nat.card μ) (h.bound (Nat.card μ * M) θ₀ η p)).mono fun ε k D t l => by
    linarith [h.integral_widen e w w' o t.nonneg θ₀, k D t (by rw [mass_smul]; gcongr)]⟩

theorem Circles.widen {β : Type*} {A : β → Adele → α → K.Sub Unit} {σ} (h : x.Circles A σ b) (o : ∀ y θ k, On (𝒜.sites ∪ 𝒜'.sites ∪ ℬ.sites)ᶜ (A y θ k)) :
    (x.widen e w w').Circles A σ (b + 1) :=
  ⟨fun y => (h.circle y).widen e w w' (o y), fun M => (eventually_thin_smul (Nat.card μ) (h.bound (Nat.card μ * M))).mono fun ε k D t l y θ₀ => by
    linarith [(h.circle y).integral_widen e w w' (o y) t.nonneg θ₀, k D t (by rw [mass_smul]; gcongr) y θ₀], h.misfit⟩

end RankTwoForms.Integers.Orbits.Row
