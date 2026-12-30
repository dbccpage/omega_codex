import Gln.GaussianModel.SteinbergForms.Local.Residue.JetMatrixSlowVariation

noncomputable section
namespace SteinbergForms.Local.Residue
open Maass MvPolynomial SteinbergRankThree.Half Set
open Filter hiding map
open SteinbergRankThree.Datum (ℓ)
open scoped Matrix

variable [SteinbergRankThree.Datum] {ι φ α S : Type} [Fintype ι] [Fintype φ] {e : ι → ℝ} {n k H L : ℕ} {ω C K : ℝ}

variable (ι) in
def cube : Set (ι → ℂ_[ℓ]) := {x | ∀ j, ‖x j‖ ≤ 1}

structure Chart (k : ℕ) (ξ : Pt ι → ι → ℂ_[ℓ]) : Prop where
  up (p : MvPolynomial ι ℂ_[ℓ]) : ∀ ε > 0, ∃ g ∈ polys ι k, ∀ x, ξ x ∈ cube ι → ‖eval (ξ x) p - g x‖ ≤ ε
  down (k') : ∃ B : ℝ, ∀ T ⊆ cube ι, ∀ T' ⊆ cube ι, ∀ (f : (ι → ℂ_[ℓ]) → ℂ_[ℓ]) (θ θ' : ℝ),
    Splits k' (ξ ⁻¹' T) (ξ ⁻¹' T') (pw (θ + B)) (pw (θ' + B)) (f ∘ ξ) →
      ∃ g : MvPolynomial ι ℂ_[ℓ], (∀ x ∈ T, ‖f x - eval x g‖ ≤ pw θ) ∧ ∀ x ∈ T', ‖eval x g‖ ≤ pw θ'

theorem ValuationIntegers.exists_hom {R : Type} [CommRing R] (χ : R →+* Cl) (h : ∀ r, ‖χ r‖ ≤ 1) : ∃ ψ : R →+* ValuationIntegers, ∀ r, ι₀ (ψ r) = algebraMap Cl _ (χ r) :=
  ⟨((algebraMap Cl ℂ_[ℓ]).comp χ).codRestrict 𝓞_ℂ_[ℓ] fun r =>
    (ValuationIntegers.exists_eq ((norm_algebraMap' _ _).trans_le (h r))).elim fun x e => (e ▸ x.2 : algebraMap Cl _ (χ r) ∈ 𝓞_ℂ_[ℓ]), fun _ => rfl⟩

namespace Family
variable {𝕜 : Coef} {Q : Set (MvPolynomial α 𝕜.int)} {Φ : ι ⊕ φ → MvPolynomial ι (MvPolynomial α 𝕜.int)} {σ : Scale} {κ : σ → Type} [∀ i, Fintype (κ i)]
  (F : Family ℓ n Q Φ) {ξ : Pt ι → ι → ℂ_[ℓ]} {f : ∀ i, κ i → MvPolynomial ι 𝕜.int} {b : ∀ i, κ i → Pt ι → ℂ_[ℓ]}
  (near : ∀ i v x, ξ x ∈ cube ι → ‖b i v x - aeval (ξ x) (map (algebraMap _ Cl) (f i v))‖ ≤ pw (L * σ.N i))
include near

theorem exists_fibre {w : α → Cl} (l : ∀ a, ‖w a‖ ≤ 1) (z : ∀ q ∈ Q, aeval w q = 0) : ∃ (Ψ : ι ⊕ φ → MvPolynomial ι ValuationIntegers) (d : Dual F.ν ℓ F.D (eqs n Ψ) F.c),
    (∀ s, (tube n e s fun j => map (aeval w).toRingHom (Φ j)) = tube n e s Ψ) ∧ ∀ i v, ‖v‖ ≤ 1 → ∃ g,
      (∀ x, ξ x ∈ cube ι → ‖comb (b i) v x - aeval (ξ x) g‖ ≤ pw (L * σ.N i)) ∧ ∀ r, ‖((F.mat e ω H L f).eval w i *ᵥ v) r‖ =
        pw (F.a * (σ.N i / H + 1) : ℕ) * ‖ι₀ (d.jet (L * σ.N i) ((F.idx e ω i).equivFin.symm r) g)‖ := by
  obtain ⟨ψ, E⟩ := ValuationIntegers.exists_hom (aeval (R := 𝕜.int) w).toRingHom (aeval_le l)
  have o (q) (m : q ∈ Q) : ψ q = 0 := ValuationIntegers.integers.hom_inj (by simp [E, z q m])
  obtain ⟨d, h⟩ := F.dual ψ fun q m => o q m ▸ dvd_zero _
  have ev (x : ι → ℂ_[ℓ]) (p) : aeval x (map ψ p) = aeval x (map (aeval w).toRingHom p) := by
    simp only [aeval_def, eval₂_map]; congr 1; exact RingHom.ext E
  refine ⟨_, d, fun s => by simp only [tube, ev], fun i v le => ?_⟩
  choose c hc using fun j => ValuationIntegers.exists_eq ((norm_algebraMap' _ _).trans_le ((norm_le_pi_norm v j).trans le))
  refine ⟨∑ j, c j • map ψ (map MvPolynomial.C (f i j)), fun x m => ?_, fun r => ?_⟩
  · rw [comb, map_sum, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zero_lt_negPower _).le fun j _ => ?_
    rw [map_smul, ev, MvPolynomial.map_map, Algebra.smul_def, show (v j : ℂ_[ℓ]) = _ from (hc j).symm, ← mul_sub,
      show (aeval w).toRingHom.comp MvPolynomial.C = algebraMap 𝕜.int Cl from RingHom.ext (aeval_C w)]
    exact (norm_mul_le_of_le (ValuationIntegers.norm_le _) (near i j x m)).trans (one_mul _).le
  · rw [← norm_algebraMap' ℂ_[ℓ] (_ : Cl), ← norm_p_pow (K := ℂ_[ℓ]), ← norm_mul, Matrix.mulVec, dotProduct, map_sum, map_sum, map_sum, Finset.mul_sum]
    congr 2 with j : 1
    have := h 0 (fun q m => (o q m).symm.dvd) (σ.N i / H + 1) (L * σ.N i) ((F.idx e ω i).equivFin.symm r) (map MvPolynomial.C (f i j))
    rw [zero_pow (Nat.succ_ne_zero _), zero_dvd_iff, sub_eq_zero] at this
    rw [map_mul, eval_mat, show algebraMap Cl _ (aeval w _) = _ from (E _).symm, this, map_smul, smul_eq_mul, map_mul, map_mul, hc, map_pow, map_natCast]; ring

theorem readsOn [Finite α] {Y : Set S} {w : S → α → Cl} {U : S → ℝ → Set (Pt ι)} (ch : Chart k ξ) (p : ∀ j, 0 < e j) (n₀ : n ≠ 0) (C₀ : 0 ≤ C)
    (hH : 0 < ω → 2 * F.a ≤ ω * H) (hL : K + ω * (K + C + 1) ≤ L) (hw : ∀ y ∈ Y, (∀ a, ‖w y a‖ ≤ 1) ∧ ∀ q ∈ Q, aeval (w y) q = 0)
    (hU : ∀ y ∈ Y, ∀ s ∈ Icc 0 (K + C), ξ ⁻¹' tube n e s (fun j => map (aeval (w y)).toRingHom (Φ j)) ∈ Icc (U y (s + C)) (U y (s - C))) :
    ReadsOn Y U (C + 1) K ω b fun y => (F.mat e ω H L f).eval (w y) := by
  have large (o : 0 < ω) (B) : ∀ᶠ i in σ.𝒰, B ≤ ω * σ.N i := ((tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_mul_atTop o).eventually_ge_atTop B
  have deep (o : 0 < ω) {θ s} (a : θ ≤ K) (b : s ≤ K) (i : σ) : (θ + ω * (s + C + 1)) * σ.N i ≤ L * σ.N i := by grw [← hL, a, b]
  refine ⟨fun y m => ?_, fun o y i => ?_, fun o => ⟨k, fun θ l s ⟨s₀, s₁⟩ => ?_⟩, fun o k' θ l s ⟨s₀, s₁⟩ t ⟨t₀, t₁⟩ => ?_⟩
  · obtain ⟨𝕜', l, h⟩ := ((eventually_ge_atTop 𝕜).and (eventually_all.2 fun a => Coef.eventually_mem (w y a))).exists
    refine ⟨𝕜', fun i u v => ?_⟩
    rw [eval_mat]
    exact ⟨eval₂_mem (fun _ _ => l (Subtype.prop (p := (· ∈ 𝕜.int)) _).1) h, aeval_le (hw y m).1 _⟩
  · ext u : 1
    exact (((mem_rows p).1 (Finset.mem_product.1 ((F.idx e ω i).equivFin.symm u).2).2).not_ge
      ((mul_nonpos_of_nonpos_of_nonneg o (Nat.cast_nonneg _)).trans (wt_nonneg p))).elim
  · filter_upwards [large o (2 * (F.a + F.c))] with i big y m v le z
    obtain ⟨Ψ, d, T, h⟩ := F.exists_fibre (e := e) (ω := ω) (H := H) near (hw y m).1 (hw y m).2
    obtain ⟨g, a, E⟩ := h i v le
    replace hU {s} (l : C ≤ s) (l' : s ≤ K) : U y s ⊆ ξ ⁻¹' tube n e (s - C) Ψ := by
      simpa only [T, sub_add_cancel] using (hU y m (s - C) ⟨by linarith, by linarith⟩).1
    have A : 2 * (F.a * (σ.N i / H + 1) : ℕ) ≤ ω * σ.N i + 2 * F.a := by
      push_cast; grw [← mul_assoc, mul_add, mul_one, add_le_add_iff_right, hH o, mul_assoc, ← Nat.cast_mul, Nat.mul_div_le]
    generalize F.a * (σ.N i / H + 1) = B at A E
    have N₀ : 0 ≤ ω * σ.N i := by positivity
    have N₁ := mul_nonneg N₀ C₀
    have N₂ := deep o l (s := 0) (by linarith) i
    have N₃ := F.a.cast_nonneg (α := ℝ)
    obtain ⟨h, u, u'⟩ := d.splits p n₀ (S := rows e (ω * σ.N i)) (fun J z => not_lt.1 (mt (mem_rows p).2 z)) (θ := θ * σ.N i - B) (M := L * σ.N i) (f := g)
      (by push_cast; linarith [B.cast_nonneg (α := ℝ)]) fun r m => by
        have := z ((F.idx e ω i).equivFin ⟨r, m⟩)
        rwa [E, Equiv.symm_apply_apply, ← le_div_iff₀' (zero_lt_negPower _), small_eq, ← negPower_sub_eq_div] at this
    simp only [small_eq]
    obtain ⟨q, mem, c⟩ := ch.up h _ (lt_min (zero_lt_negPower ((θ - ω * (C + 1)) * σ.N i)) (zero_lt_negPower (ω * (s - (C + 1)) * σ.N i)))
    refine ⟨q, mem, fun x m => ?_, fun x m => ?_⟩ <;> replace m := hU (by linarith) (by linarith) m
    · convert add_le (add_le ((a x m.1).trans (negPower_le_negPower_iff.2 ?_)) ((u _ (tube_mono p ?_ m)).trans (negPower_le_negPower_iff.2 ?_))) ((c x m.1).trans (min_le_left ..)) using 2
      · ring
      all_goals linarith
    · convert sub_le ((u' _ ?_ _ m).trans (negPower_le_negPower_iff.2 ?_)) ((c x m.1).trans (min_le_right ..)) using 2
      · ring
      all_goals linarith
  obtain ⟨A, down⟩ := ch.down k'
  obtain ⟨B, bound⟩ := exists_jet_le φ F.ν F.D F.c p n₀ (add_nonneg s₀ C₀) (add_nonneg t₀ C₀)
  filter_upwards [large o (2 * (A + B))] with i big y m v le ⟨q, mem, u, u'⟩ r
  obtain ⟨Ψ, d, T, h⟩ := F.exists_fibre (e := e) (ω := ω) (H := H) near (hw y m).1 (hw y m).2
  obtain ⟨g, a, E⟩ := h i v le
  replace hU {s} (l : 0 ≤ s) (l' : s ≤ K) : ξ ⁻¹' tube n e (s + C) Ψ ⊆ U y s := by
    simpa only [T, add_sub_cancel_right] using (hU y m (s + C) ⟨by linarith, by linarith⟩).2
  have N₀ : 0 ≤ ω * σ.N i := by positivity
  have N₂ := deep o l s₁ i
  simp only [small_eq] at u u' ⊢
  obtain ⟨h, c, c'⟩ := down (tube n e (s + C) Ψ) (fun _ => And.left) (tube n e (t + C) Ψ) (fun _ => And.left) (aeval · g)
    (θ * σ.N i + B + ω * σ.N i * (s + C + 1 / 4)) (θ * σ.N i + B + ω * σ.N i * (t + C + 1 / 4)) ⟨q, mem, fun x m => by
      rw [← sub_sub_sub_cancel_left _ _ (comb (b i) v x)]
      exact sub_le ((u x (hU s₀ s₁ m)).trans (negPower_le_negPower_iff.2 (by linarith))) ((a x m.1).trans (negPower_le_negPower_iff.2 (by linarith))),
    fun x m => (u' x (hU t₀ t₁ m)).trans (negPower_le_negPower_iff.2 (by linarith))⟩
  grw [E, negPower_le_one (Nat.cast_nonneg _), one_mul]
  exact bound d g h _ _ c c' _ _ (by push_cast; linarith [mul_nonneg N₀ C₀, mul_nonneg N₀ s₀])
    ((mem_rows p).1 (Finset.mem_product.1 ((F.idx e ω i).equivFin.symm r).2).2).le

end Family
end SteinbergForms.Local.Residue
