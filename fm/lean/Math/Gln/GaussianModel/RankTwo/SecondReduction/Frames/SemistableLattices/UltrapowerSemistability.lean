import Gln.GaussianModel.RankTwo.SecondReduction.Frames.SemistableLattices.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Submodules

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Filter Topology ValuedProd

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {𝒰 : Ultrafilter ℕ} (V : ValuedPow 𝒰 1 K) {T : Set Site} {R U Z : ℕ → K.Mod ι}
  {J : V.K.Sub ι} {r c δ ε k : ℝ}

theorem tendsto_len_lim (u : ∀ n, U n ≤ ball 0) (Z : ℕ → K.Mod ι) (p : 0 < k) :
    Tendsto (fun n => len (U n) (Z n ⊔ ball k)) 𝒰 (𝓝 (len (limMod V U) (limMod V Z ⊔ ball k))) := by
  simpa [inf_of_le_left (u _)] using tendsto_len_limMod V (by simp) U Z p

variable {V}

theorem Stable.eventually (h : Stable T (ball 0) J r δ k (ball 0)) (l : ∀ n, R n ≤ ball 0) (near : len (lat J) (limMod V R ⊔ ball k) < ε) (p : 0 < k)
    (q : 0 ≤ r) : ∀ᶠ n in 𝒰, ∀ Y ≤ ball 0, ball 0 ≲ Y → Lies Tᶜ Y → len (ball 0) (Y ⊔ R n ⊔ ball k) ≤ r * len (ball 0) Y + δ * k + ε := by
  have : Nonempty {Y : K.Mod ι // Y ≤ ball 0 ∧ Lies Tᶜ Y} := ⟨ball 0, le_rfl, by simp⟩
  suffices ∀ᶠ n in 𝒰, ∀ Y : {Y : K.Mod ι // Y ≤ ball 0 ∧ Lies Tᶜ Y}, len (ball 0) (Y.1 ⊔ R n ⊔ ball k) < r * len (ball 0) (Y.1 ⊔ ball k) + (δ * k + ε) from
    this.mono fun n h Y a w b => by linear_combination h ⟨Y, a, b⟩ + r * len_mono_right (ball 0) (le_sup_left : Y ≤ Y ⊔ ball k)
  by_contra! n
  obtain ⟨Y, n⟩ := n.choice
  have t (Z : ℕ → K.Mod ι) := tendsto_len_lim V (fun _ => le_rfl) Z p
  have a := le_of_tendsto_of_tendsto (((t _).const_mul r).add_const _) (t _) n
  have e := limMod_ball V (ι := ι) (by simp) le_rfl
  simp only [zero_mul] at e
  rw [e, limMod_sup V (by simp) (.of_forall fun n => (Y n).2.1) (.of_forall l)] at a
  have x := sup_le (limMod_le_ball V fun n => (Y n).1) (ball_le_ball p.le)
  have b := h _ x (Class.sup _ (lies_limMod V (by simp) fun n => (Y n).2.2) (lies_ball ..)) (by simp)
  generalize (limMod V fun n => (Y n).1) = X at a b x
  rw [ball_smul, ball_smul, twist_zero, twist_zero, ← len_inf', sup_inf_assoc_of_le _ x, ← lat] at b
  linarith [len_mono_right (ball 0) (show X ⊔ ball k ⊔ lat J ≤ lat J ⊔ (X ⊔ limMod V R ⊔ ball k) by order),
    len_eq_of_le_left (lat_le_ball J) (X ⊔ limMod V R ⊔ ball k), len_mono_right (lat J) (show limMod V R ⊔ ball k ≤ X ⊔ limMod V R ⊔ ball k by order)]

theorem gens_limMod_le {G : ℕ → K.Sub ι} (p : 0 < k) (u : ∀ n, U n ≤ ball 0) (z : ∀ n, Z n ≤ ball 0) (near : len (limMod V R) (sub J ⊔ ball (k + k)) ≤ ε)
    (into : ∀ᶠ n in 𝒰, len (Z n) (R n ⊔ ball (k + k)) ≤ ε) (large : ∀ᶠ n in 𝒰, len (ball 0) (U n ⊔ Z n ⊔ ball (k + k)) ≤ c)
    (onto : Tendsto (fun n => len (U n) (U n ⊓ lat (G n) ⊔ Z n ⊔ ball (k + k))) 𝒰 (𝓝 0)) :
    k * gens (limMod V U ⊔ ball k) ((limMod V U ⊔ ball k) ⊓ sub (V.lim G) ⊔ sub J) ≤ c + 4 * ε := by
  have q := add_pos p p
  have a := le_of_tendsto (tendsto_len_lim V z _ q) into
  have b := le_of_tendsto (tendsto_len_lim V (fun _ => le_rfl) _ q) large
  have d := tendsto_nhds_unique (tendsto_len_lim V u _ q) onto
  have e := limMod_ball V (ι := ι) (by simp) le_rfl
  simp only [zero_mul] at e
  rw [e, limMod_sup V (by simp) (.of_forall u) (.of_forall z)] at b
  have hu := limMod_le_ball V U; have hz := limMod_le_ball V Z; have := limMod_le_ball V R
  rw [len_eq_zero, limMod_sup V (by simp) (.of_forall fun n => inf_le_left.trans (u n)) (.of_forall z)] at d
  have i : (limMod V fun n => U n ⊓ lat (G n)) ≤ (limMod V U ⊔ ball k) ⊓ sub (V.lim G) ⊔ sub J := le_sup_of_le_left <| le_inf
    (le_sup_of_le_left (limMod_mono V (by simp) (.of_forall fun _ => inf_le_left.trans inf_le_left)))
    (((limMod_mono V (by simp) (.of_forall fun _ => inf_le_left.trans inf_le_right)).trans (limMod_lat V (by simp) G).le).trans (lat_le_sub _))
  linarith [gens_sup_ball_le p hu hz le_sup_right (d.trans (sup_le_sup_right (sup_le_sup_right i _) _)),
    len_triangle (limMod V Z) (limMod V R ⊔ ball (k + k)) (sub J ⊔ ball (k + k)), len_sup_of_le (Y := limMod V R) (le_sup_right : ball (k + k) ≤ sub J ⊔ _)]

end RankTwoForms.Integers.Frames
