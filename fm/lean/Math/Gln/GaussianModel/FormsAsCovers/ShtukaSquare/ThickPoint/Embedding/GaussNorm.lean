import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.Toeplitz
import Gln.GaussianModel.QuaternionForms.Length.Matrix.UltraproductLimit
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Main

noncomputable section

namespace FormsAsCovers.Blur.Thick.Embed
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)

variable {K R G A E F : Type} [OpField K] [OpField R] [OpField G] [Consts K R] [Consts K G] [Consts R G] [AddCommGroup A] [VField E] [VField F] [Algebra ℚ R]
  (Λ : Lim late (fun _ => E) F) {z : R →ₒ E} {χ : ℕ → A → ℚ} (h : IsGenericChar late χ) {w : AddChar A G} (cone : IsCone K R w)

theorem tight_smul (int : ∀ q, 0 ≤ v (z (algebraMap ℚ R q))) (c : ℕ → ℚ) (a : R) : Tight late fun i => z (c i • a) := by
  simp only [Algebra.smul_def, map_mul]; exact (Tight.of_v (s := 0) fun i => int (c i)).mul (.const _)

include h cone

theorem exists_gauss (int : ∀ q, 0 ≤ v (z (algebraMap ℚ R q))) : ∃ φ : G →ₒ F, ∀ k a, φ (w k * emb R G a) = Λ fun i => z (χ i k • a) := by
  classical
  have t (k) : Tight late fun i => z (algebraMap ℚ R (χ i k)) := .of_v (s := 0) fun _ => int _
  let x : AddChar A F := ⟨fun k => Λ fun i => z (algebraMap ℚ R (χ i k)), by simp [h.zero], fun a b =>
    (Λ.congr ((h.add a b).mono fun _ e => by simp [e])).trans (Λ.map_mul (t a) (t b))⟩
  let _ : Consts R F := ⟨(Λ.emb fun _ => .id E).toOpHom.comp z⟩
  have val (k a) : x k * emb R F a = Λ fun i => z (χ i k • a) := by simp only [Algebra.smul_def, map_mul]; exact (Λ.map_mul (t k) (.const _)).symm
  refine (cone.exists_hom (ι := emb R F) (x' := x) ⟨fun k => ⟨x.val_isUnit k, fun g => (Λ.map_smul ..).symm.trans (congrArg Λ (funext fun _ =>
    (map_smul z ..).symm.trans (congrArg z ((MulSemiringAction.toRingHom 𝔖 R g).map_rat_algebraMap _))))⟩, fun S a y => ?_⟩).imp fun φ e k a => by rw [map_mul, e.1, e.2, val]
  let L := comb R fun k : S => x k
  refine le_trans (by simp [Mx.Rk_pi_bot, ENNReal.ofReal_sum_of_nonneg, S.sum_attach fun k => ‖a k‖ₑ]) <|
    (Rk.triangle (.pi univ fun k : S => img (a k)) ((ideal R y).comap L) ⊥).trans (add_le_add ?_ (Rk.le_of_fg fun Z l g => ?_))
  · rw [← Rk.map_left, ← Submodule.iSup_map_single]
    exact Rk.mono_left (Submodule.map_le_iff_le_comap.2 (iSup_le fun k => Submodule.map_le_iff_le_comap.2
      (img_le.2 (Submodule.mem_comap.2 (Submodule.mem_comap.2 (subset_span ⟨k, k.2, by simp [L, Pi.single_apply, apply_ite]⟩))))))
  obtain ⟨m, c, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 g
  let C : Matrix S (Fin m) R := .of fun k b => c b k
  refine (Rk.mono_left (X' := Mx.img C) (span_le.2 (range_subset_iff.2 fun b => ⟨Pi.single b 1, by ext; simp [C]⟩))).trans ?_
  rw [Mx.Rk_img, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by simp), show Mx.rk C = Mx.rk (C.map z) from (Mx.rk_map (by simp) _).symm]
  refine ENNReal.ofReal_le_ofReal (le_of_tendsto' (Mx.tendsto_rks_atTop _) fun θ => ge_of_tendsto (x := 𝓝[>] ‖y‖) (.const_mul (S.card : ℝ) nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun r lt => ?_))
  let row (i) : Matrix Unit (Fin m) E := .of fun _ b => ∑ k : S, z (χ i k • c b k)
  have tight : Mx.Tight late row := fun _ _ => .sum fun _ _ => tight_smul int ..
  choose q e using fun b => show y ∣ L (c b) from l (subset_span ⟨b, rfl⟩)
  have lim : Mx.lim Λ row = (.of fun _ _ => y : Matrix Unit Unit F) * (.of fun _ => q : Matrix Unit (Fin m) F) := by
    ext _ b; exact (Λ.map_sum fun _ _ => tight_smul int ..).trans (by simp [Matrix.mul_apply, ← e, L, val])
  have most : ∀ᶠ i in late, Mx.rks θ (row i) < r := by
    simp only [← not_le]
    refine Ultrafilter.eventually_not.2 fun k => not_le.2 (mem_Ioi.1 lt) ((tight.le_rks Λ k).trans ?_)
    grw [lim, Mx.rks_le_rk, Mx.rk_mul_le_left]; simp [Mx.rk_unit]
  obtain ⟨J, _, ω, d, card, good, inv⟩ := vandermonde h (w := ((↑) : S → A)) Subtype.val_injective most
  have : C.map z = ∑ j, (.of fun k _ => z (algebraMap ℚ R (d k j)) : Matrix S Unit E) * row (ω j) := by
    ext k b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply, row, Fintype.sum_unique, ← map_sum, ← map_mul, ← Algebra.smul_def, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp only [← Finset.sum_smul, inv]; simp [C]
  grw [this, Mx.rks_sum_le]
  refine (Finset.sum_le_card_nsmul _ _ r fun j _ => (Mx.rks_int_mul_le (Mx.le_v.2 fun _ _ => by exact int _) ..).trans (good j).le).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by simpa using card) ((norm_nonneg y).trans (le_of_lt lt))

theorem integral_of_gauss (int : ∀ a, 0 ≤ v (z a)) {φ : G →ₒ F} (e : ∀ k a, φ (w k * emb R G a) = Λ fun i => z (χ i k • a)) (s) : 0 ≤ v (φ s) := by
  have t (c : ℕ → R) : Tight late fun i => z (c i) := .of_v (s := 0) fun _ => int _
  obtain ⟨f, k⟩ : ∃ f : (ℕ → R) →+* F, ∀ c, f c = Λ fun i => z (c i) :=
    ⟨⟨⟨⟨fun c => Λ fun i => z (c i), by simp⟩, fun c d => by simp [Λ.map_mul (t c) (t d)]⟩, by simp, fun c d => by simp [Λ.map_add (t c) (t d)]⟩, fun _ => rfl⟩
  obtain ⟨ψ, eq⟩ := OpHom.exists_extension (i := UltraPower.mk late) (UltraPower.denseRange_mk late) (fun g x => (UltraPower.smul_mk late g x).symm) f (fun g c => by simp [k]) fun c =>
    k c ▸ tendsto_nhds_unique ((Λ.lawTo (t c)).tendsto_rank (s := 0) (.of_forall fun i =>
      let ⟨b, r⟩ := OpField.regular (c i); rks_of_regular (int b) (by simp only [← map_mul, r]) le_rfl)) (by simpa using UltraPower.tendsto_rank late c)
  obtain ⟨p, free, pe⟩ := h.exists_free R
  obtain ⟨j, je, jw⟩ := cone.exists_hom free
  obtain rfl : φ = ψ.comp j := cone.ext (fun a => .trans (by simpa [h.zero] using e 0 a) (((congrArg ψ (je a)).trans (eq fun _ => a)).trans (k _)).symm) fun a => by
    simpa [jw, pe, eq, k, Algebra.smul_def] using e a 1
  obtain ⟨c, r⟩ := UltraPower.mk_surjective late (j s)
  rw [OpHom.comp_apply, ← r, eq, k]; exact Λ.le_v (.of_forall fun _ => int _)

theorem tendsto_values {S : Type} [Fintype S] (k : S → A) (f : S → R) : Tendsto (fun i => ‖∑ s, χ i (k s) • f s‖) late (𝓝 ‖∑ s, w (k s) * emb R G (f s)‖) := by
  obtain ⟨p, free, pe⟩ := h.exists_free R
  obtain ⟨j, je, jw⟩ := cone.exists_hom free
  convert UltraPower.tendsto_rank late fun i => ∑ s, χ i (k s) • f s using 2
  rw [← j.rank_map, ← Finset.sum_fn, map_sum, map_sum]; congr! 2 with s
  simp only [map_mul, je, jw, pe, Algebra.smul_def]; exact (map_mul (UltraPower.mk late) _ fun _ => f s).symm

end FormsAsCovers.Blur.Thick.Embed
