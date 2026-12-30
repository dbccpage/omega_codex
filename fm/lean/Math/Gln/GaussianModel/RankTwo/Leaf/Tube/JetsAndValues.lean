import Gln.GaussianModel.RankTwo.Leaf.Tube.ValueLengths
import Gln.GaussianModel.RankTwo.Leaf.Tube.DiscIntegralPolynomials

noncomputable section
namespace RankTwoForms.Leaf.Tube
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {𝒜 : Line τ F} {𝓕 : Functions 𝒜} {V : Place 𝓕 K}
  {P : Ultrafilter Pt} {ρ : ℚ} {m j : ℕ} {ε c H : ℝ} {L L' : K.Mod Unit}

theorem tendsto_values {Q : Type} (P : Ultrafilter Q) {M Z : K.Mod ι} (w : M ≲ Z) (B : Q → K.Sub ι) :
    Tendsto (fun z => len M (Z ⊔ sub (B z))) P (𝓝 (ultrafilterLimitMean P fun z => len M (Z ⊔ sub (B z)))) :=
  tendsto_ultrafilterLimitMean _ _ (.of_mem fun _ => ⟨len_nonneg .., len_mono_right _ le_sup_left w⟩)

theorem mul_le_len (p : V.Over P 0 ρ) (e : 0 ≤ ε) (l : j * ε ≤ m) (o : Lies 𝒜.sitesᶜ L) {Z : K.Mod (Fin m)} (w : L • V.polyLat m ρ ≲ Z)
    (h : ∀ᶠ z : Pt in P, c ≤ len (L • V.polyLat m ρ) (Z ⊔ sub (V.emb (𝒜.zeros m z.2 ε)))) : j * c ≤ len (L • V.polyLat m ρ) Z := by
  classical
  suffices ∃ B : Finset Qbar, #B ≤ j ∧ (∀ β ∈ B, V.abs β ≤ V.radius ρ) ∧
      j * c + len (L • V.polyLat m ρ ⊓ sub (B.inf fun β => V.emb (𝒜.zeros m β ε))) Z ≤ len (L • V.polyLat m ρ) Z from
    (le_add_of_nonneg_right (len_nonneg ..)).trans this.choose_spec.2.2
  induction j with
  | zero => exact ⟨∅, by simp⟩
  | succ j i => ?_
  push_cast at l ⊢
  obtain ⟨B, n, b, i⟩ := i (by linarith)
  obtain ⟨⟨_, α⟩, h, a, d⟩ := (h.and (p.eventually ((V.eventually_abs_eq 0 ρ).and (B.eventually_all.2 fun β _ => V.eventually_abs 0 ρ β)))).exists
  rw [sub_zero] at a
  refine ⟨insert α B, (card_insert_le ..).trans (by simpa), by simpa using ⟨a.le, b⟩, ?_⟩
  have x := V.polyLat_le_inf_sup (v := m) B a.le (fun β k => by simpa [b β k] using d β k) e (by grw [n]; linarith)
  have s (β) := V.emb.on (on_zeros 𝒜 m β ε)
  have := V.lies_polyLat m ρ
  replace x := smul_le_right (I := L) x
  rw [smul_sup_eq, smul_inf_sub, smul_sub_eq] at x
  rw [inf_insert, Hom.map_inf, inf_comm (sub _), ← inf_assoc]
  dsimp only at h x
  generalize V.emb (𝒜.zeros m α ε) = A at *
  generalize L • V.polyLat m ρ = M at *
  generalize (B.inf fun β => V.emb (𝒜.zeros m β ε)) = W at *
  rw [len_eq_of_le_left (X := M ⊓ sub W) (Y := M ⊓ sub W ⊓ sub A) inf_le_left Z] at i
  have : len M (Z ⊔ sub A) ≤ len (M ⊓ sub W) (M ⊓ sub W ⊓ sub A ⊔ Z) := by
    refine (len_mono_left (x.trans (sup_le_sup_left (sub_le_sub_iff_le.2 inf_le_left) _)) _ (by within)).trans ?_
    rw [len_sup_of_le le_sup_right]; exact len_mono_right _ (sup_le (le_sup_of_le_right inf_le_right) le_sup_left)
  linarith

theorem values_le (p : V.Over P 0 ρ) (e : 0 < ε) (u : ε ≤ m) (n : j * ε = m) (o : Lies 𝒜.sitesᶜ L) (o' : Lies 𝒜.sitesᶜ L') (w : L ≲ ball 0) (l : L' ≤ L)
    (z : 0 ≤ H) (l' : twist H L ≤ L') {a : Pt → K.Sub Unit} (s : ∀ z, On 𝒜.sitesᶜ (a z)) (J Y : K.Sub (Fin m)) {f : Pt → ℝ} (t : Tendsto f P (𝓝 c))
    (h : ∀ z, len (L • V.polyLat m ρ ⊓ sub Y) (twist H (L • V.polyLat m ρ) ⊔ sub (V.emb (𝒜.zeros m z.2 ε) ⊔ (a z).pow _)) ≤ f z) :
    m * (ultrafilterLimitMean P fun z => len L (L' ⊔ sub (a z))) ≤ len (L • V.polyLat m ρ) (L' • V.polyLat m ρ ⊔ sub J) + H * exc J Y + j * c := by
  have := V.lies_polyLat m ρ
  have b := (V.polyLat_within m ρ).1
  have v (z : Pt) := len_smul_values ⟨H, l'⟩ b this (V.emb.on (on_zeros 𝒜 m z.2 ε)) o o' (s z)
  have r (α) : exc (span (V.polyLat m ρ)) (V.emb (𝒜.zeros m α ε)) = ε := by simp [exc, rk_zeros 𝒜 α ⟨e.le, u⟩]
  have k {Z c} := mul_le_len (Z := Z) (c := c) p e.le n.le o
  have x : L' • V.polyLat m ρ ≤ L • V.polyLat m ρ := smul_le_left l
  have y : twist H (L • V.polyLat m ρ) ≤ L' • V.polyLat m ρ := twist_smul H L (V.polyLat m ρ) ▸ smul_le_left l'
  replace b := (smul_within (Y := V.polyLat m ρ) w).trans b
  generalize L • V.polyLat m ρ = M at *
  generalize L' • V.polyLat m ρ = Z at *
  have : M ≲ Z := ⟨H, y⟩
  have : len M (M ⊓ sub Y ⊔ Z) ≤ len M (Z ⊔ sub J) + H * exc J Y := by
    have e (J) := len_eq_of_le_left (X := M) (Y := M ⊓ sub J) inf_le_left Z
    linarith [e Y, len_split (sub J) x, len_inf_sub_le J Y z y b]
  suffices j * ((ultrafilterLimitMean P fun z => len L (L' ⊔ sub (a z))) * ε - c) ≤ len M (M ⊓ sub Y ⊔ Z) by rw [← n]; linarith
  refine le_of_tendsto (x := 𝓝[<] ((ultrafilterLimitMean P fun z => len L (L' ⊔ sub (a z))) * ε - c)) ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _) (eventually_nhdsWithin_of_forall fun d q => k (by within) ?_)
  filter_upwards [(((tendsto_values P ⟨H, l'⟩ a).mul_const ε).sub t).eventually_const_le q] with q d
  specialize h q; specialize v q
  rw [r, Hom.map_sup] at v; rw [Hom.map_sup] at h
  generalize sub (V.emb (𝒜.zeros m q.2 ε)) = A at *
  generalize sub ((a q).pow (Fin m)) = B at *
  have : len (M ⊓ sub Y) (Z ⊔ (A ⊔ B)) ≤ f q := (len_mono_right _ (sup_le_sup_right y _)).trans h
  have : len M (M ⊓ sub Y ⊔ (Z ⊔ (A ⊔ B))) ≤ len M (M ⊓ sub Y ⊔ Z ⊔ A) := len_mono_right _ (by simp only [← sup_assoc, le_sup_left])
  dsimp only [id]
  linarith [len_le_add_of (M := M) (Z := Z ⊔ (A ⊔ B)) (M ⊓ sub Y) (by within) (by within)]

theorem values_add {M Z W : K.Mod ι} (l : Z ≤ M) (l' : W ≤ Z) (w : M ≲ W) (B : K.Sub ι) : len M (Z ⊔ sub B) + len Z (W ⊔ sub B) = len M (W ⊔ sub B) := by
  rw [len_eq_of_le_left l (W ⊔ sub B), ← sup_assoc, sup_of_le_left l']

end RankTwoForms.Leaf.Tube
