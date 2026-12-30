import Gln.GaussianModel.RankTwo.SignComparison.Twist.CastelnuovoFrames
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.FlatLattice

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Heights Heights.Complete Component ValuedField Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} (𝓕 : Frames 𝓢) [Counted 𝓢] {τ : Kind} (v : τ.Valid) {c θ ε : ℝ}

@[simps] def shift (τ : Kind) (θ : ℝ) : Kind := ⟨τ.a, τ.b, τ.m + θ, τ.k + θ⟩

include v

theorem valid_shift (p : 0 ≤ θ) : (shift τ θ).Valid := ⟨v.a, v.b, fun Λ => add_nonneg (v.m Λ) p, add_nonneg v.k p⟩

theorem colength_shift (p : 0 ≤ θ) : 𝓕.colength (shift τ θ) = 𝓕.colength τ + τ.a * τ.b * θ := by
  obtain ⟨I, 𝒰, u, X, x, l, f : 𝓢.IsFrame 𝒰 (fam x).familySample _ _ _⟩ := 𝓕.exists_isFrame v.a v.b
  have := (Counted.out (𝓢 := 𝓢) 𝒰).2.1
  rw [← (𝓕.tendsto_complete (valid_shift v p) x l f.sized (f.sized.isLargest ..)).1, ← (𝓕.tendsto_complete v x l f.sized (f.sized.isLargest ..)).1]
  exact f.flat.dim_add_const v.m v.k p

theorem len_le_points (p : 0 ≤ c) (h : ∀ Λ, 0 < τ.m Λ → density τ.a τ.b τ.k (τ.m Λ) ≤ c) (e : 0 < ε) : ∃ η > 0, ∀ᶠ X in tame 𝓕 τ.a τ.b,
    ∀ Y, X.Holds 𝓢 τ.m τ.k (𝓕.colength τ) η Y → ∀ J ≤ X.lat, X.defect 𝓢 0 τ.k J ≤ η → X.len J Y ≤ c * X.share 𝓢.w (fun z => τ.m (𝓢.plane z)) J + ε := by
  have v₀ : Kind.Valid { τ with m := 0 } := ⟨v.a, v.b, le_rfl, v.k⟩
  have e3 : 0 < ε / 3 := by positivity
  obtain ⟨η₀, p₀, h₀⟩ := 𝓕.len_le v₀ e3
  obtain ⟨η₁, p₁, h₁⟩ := 𝓕.len_le v e3
  obtain ⟨η₂, p₂, h₁⟩ := 𝓕.eventually_complete.1 h₁
  refine ⟨_, lt_min p₀ p₂, eventually_tame.2 fun I 𝒰 _ X x l (f : 𝓢.IsFrame 𝒰 (fam x).familySample _ _ _) => ?_⟩
  obtain ⟨_, _, -⟩ := Counted.out (𝓢 := 𝓢) 𝒰
  have s := f.sized
  have r (i) : 𝓢.w ((fam x).familySample i).rank = (X i).rank := (x i).mean_rank _
  have main : ∀ᶠ i in 𝒰, ∀ J, (X i).len (J ⊓ s.largest 0 τ.k i) (s.largest τ.m τ.k i) <
      c * (X i).share 𝓢.w (fun z => τ.m (𝓢.plane z)) (J ⊓ s.largest 0 τ.k i) + ε / 3 := by
    by_contra n
    obtain ⟨J, n⟩ := ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1).choice
    have j := (s.has_largest 0 τ.k).of_le s.toEven (inf_le_right (a := J))
    have := (s.tendsto_dim j.le τ.m τ.k).eventually_lt (((s.tendsto_share j.le τ.m).const_mul c).add_const (ε / 3))
      (lt_add_of_le_of_pos (OppositeSectionBounds.dim_le f j v.k v.m p h) e3)
    simp only [r] at this
    exact (n.and this).exists.elim fun _ h => h.1 h.2
  filter_upwards [main, (𝓕.tendsto_complete v₀ x l s (s.isLargest ..)).2.eventually h₀, l.eventually h₁,
    (𝓕.tendsto_complete v x l s (s.isLargest ..)).2.eventually (𝓕.eventually_holds τ p₁)] with i main h₀ h₁ ⟨x, z⟩ Y y J j d
  have a := h₀ J j (le_min_iff.1 d).1
  have b := h₁ Y (y.mono (min_le_right ..) (by simp)) _ z.le z.defect
  have : (X i).lat ≲ _ := s.within_largest 0 τ.k i
  have := y.within; have := z.le; have := z.within; dsimp only at *
  have t := x.len_triangle J (J ⊓ s.largest 0 τ.k i) Y
  rw [Frame.len.eq_1 _ J (J ⊓ _), len_inf, ← Frame.len] at t
  linarith [main J, x.len_triangle (J ⊓ s.largest 0 τ.k i) (s.largest τ.m τ.k i) Y,
    mul_le_mul_of_nonneg_left (x.share_mono 𝓢.w (inf_le_left (a := J) (b := s.largest 0 τ.k i)) fun z => le_refl (τ.m (𝓢.plane z))) p]

end RankTwoForms.Same.Twist
