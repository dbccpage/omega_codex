import Gln.GaussianModel.RankTwo.Heights.Frames.BalanceDescent
import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality
import Gln.GaussianModel.RankTwo.Heights.Frames.PolynomialRates

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Set
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {ℋ : Huge S j} {𝓛 : Legs S j} {u : MainLog} {z κ μ θ η ξ e : ℝ} {X O : Sys (Fun E)} {a : Fin 2 → ℝ}

theorem Fits.mono (h : Fits S j ξ μ X) (l : ξ ≤ η) (p : 0 ≤ μ := by positivity) : Fits S j η μ X :=
  ⟨h.over, h.hull.imp fun _ ⟨q, a, b⟩ => ⟨q, a.trans (by gcongr), b.trans (by gcongr)⟩⟩

theorem Huge.IsLattice.le_hull {M v} (l : ℋ.IsLattice u X M) (m : v ∈ ℋ.means) (r : 0 < X.rank) (b : M.BalancedAt v θ η μ) (p : 0 < θ := by positivity)
    (q : 0 ≤ μ := by positivity) : (1 - η) * μ ≤ X.hull (surface S j).const μ := by
  have := b.trans ((M.hullAt_le_hull v θ μ).trans (l.hull_le m r))
  rw [l.mean_rank m, ← mul_assoc] at this
  exact le_of_mul_le_mul_right this r

theorem IsUpperBaseAt.fits {t M v} (h : IsUpperBaseAt S j t z O κ) (x : X ∈ t) (k : Degrees S j a X) (d : (a 0 + z) * (a 1 + z) ≤ (1 + e) * μ) (l : ℋ.IsLattice u (O * X) M)
    (m : v ∈ ℋ.means) (b : M.BalancedAt v θ e (μ * κ)) (z' : z ≤ e) (e' : e ≤ (ξ / 6) ^ 2) (o : ξ ≤ 1) (s : 0 < ξ := by positivity)
    (p : 0 < θ := by positivity) (q : 0 < μ := by positivity) : Fits S j ξ (μ * κ) (O * X) := by
  have := h.pos; have := h.degree_pos.trans_le z'
  have f := l.le_hull m (h.over.mul k.over).pos (b.raise (τ := e) (μ' := (1 + e) * μ * κ) (by linarith [show 0 ≤ e ^ 2 * μ * κ by positivity]))
  have f : (O * X).hull (surface S j).const (6 * μ / ξ * κ) ≤ (1 + ξ) * (μ * κ) := by
    refine (h.hull x k d f (by positivity)).trans ?_
    calc _ ≤ ((1 + (ξ / 6) ^ 2) * μ + 4 * (ξ / 6) ^ 2 * (6 * μ / ξ)) * κ := by gcongr ((_ + ?_) * _ + ?_ * _) * _; linarith
      _ = (1 + ((ξ / 6) ^ 2 + 2 / 3 * ξ)) * (μ * κ) := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith
  refine ⟨h.over.mul k.over, _, by positivity, f, f.trans ?_⟩
  calc _ ≤ 6 * (μ * κ) := by gcongr; linarith
    _ = _ := by field_simp

theorem IsUpperBaseAt.precedes {t t' z' T κ' D F F' σ σ' M C Y Y' v} (h : IsUpperBaseAt S j t z O κ) (h' : IsUpperBaseAt S j t' z' T κ') (x : F * F' ∈ t) (x' : D * (O * F) ∈ t')
    (f : Degrees S j (fun _ => (1 + e) * σ) F) (f' : Degrees S j (fun _ => (1 + e) * σ') F') (d : Degrees S j (fun _ => 3 * (e * σ)) D) (m : v ∈ ℋ.means)
    (l : ℋ.IsLattice u O M) (c : ℋ.IsLattice u (T * D) C) (y : ℋ.IsLattice u F Y) (y' : ℋ.IsLattice u F' Y')
    (b₁ : (M * Y).BalancedAt v θ e (σ ^ 2 * κ)) (b₂ : (M * Y').BalancedAt v θ e (σ' ^ 2 * κ)) (b₃ : (C * Y).BalancedAt v θ e (σ ^ 2 * κ'))
    (b₄ : (C * Y').BalancedAt v θ e (σ' ^ 2 * κ')) (small : max z z' ≤ min e (e * σ)) (large : σ ≤ e * σ') (e' : 720 * e ≤ ξ ^ 2) (o : ξ ≤ 1)
    (s : 0 < ξ := by positivity) (p : 0 < θ := by positivity) (q : 0 < σ := by positivity) :
    ℋ.Precedes u v θ ξ (σ ^ 2 * κ) (κ' / κ) (O * F) (T * D) (M * Y) C := by
  simp only [max_le_iff, le_min_iff] at small
  have := h.pos; have := h'.pos; have e0 := h.degree_pos.trans_le (show z ≤ e by tauto)
  have : 0 < σ' := pos_of_mul_pos_right (q.trans_le large) e0.le
  have le : 720 * e ≤ ξ := by nlinarith
  have sq {a σ} (l : a ≤ (1 + 6 * e) * σ) (p : 0 ≤ a) : a * a ≤ (1 + 20 * e) * σ ^ 2 :=
    (mul_self_le_mul_self p l).trans (by rw [← sq, mul_pow]; gcongr; nlinarith)
  have := h.degree_pos; have := h'.degree_pos
  have r (a) : κ' / κ * (a * κ) = a * κ' := by field_simp
  refine ⟨b₁.mono le_rfl (by linarith), ?_, F', Y', σ' ^ 2 * κ, by positivity, f'.over, y', ?_,
    mul_right_comm M .. ▸ (y.balancedAt b₂ m).mono le_rfl (by linarith), (r _).symm ▸ b₄.mono le_rfl (by linarith)⟩
  · rw [r, mul_comm (O * F), mul_assoc]
    exact h'.fits x' (d.mul (h.degrees.mul f)) (sq (by linarith [small.1.2, small.2.1, small.2.2]) (by positivity))
      (by convert (c.mul y).mul l using 1; ac_rfl) m ((l.balancedAt b₃ m).mono le_rfl (by linarith)) (by linarith [small.1.2, small.2.1]) (by linarith) o
  · rw [mul_assoc]
    exact h.fits x (f.mul f') (sq (by nlinarith [small.1.2, small.2.1]) (by positivity))
      (by convert (l.mul y').mul y using 1; ac_rfl) m ((y.balancedAt b₂ m).mono le_rfl (by linarith)) (by linarith [small.1.1]) (by linarith) o

variable (𝓛) in
theorem Legs.likely_balanced : ∃ C > 0, ∀ {i h X θ η η' μ}, 𝓛.HasSize i h X → (1 - η') * μ ≤ X.hull (surface S j).const μ → C * h ≤ η ^ 2 * θ → 0 < θ → 0 < μ → 0 < η →
    𝓛.Likely η fun u => ∀ Y, 𝓛.Reduces u X Y → Y.BalancedAt 𝓛.Q.w θ (η' + η) μ := by
  obtain ⟨C, c, liou⟩ := 𝓛.liouville
  refine ⟨C, c, fun {i h X θ η η' μ} s f l p q e => ?_⟩
  obtain ⟨N, A, -, -, -, -, -, rfl⟩ := s.exists_off countable_empty
  obtain ⟨n, a, r, s⟩ := Sizes.hasSize_sys.1 s
  choose B b _ using fun u => 𝓛.exists_values u a
  have := fun u => (b u).hasLim
  have k (u) : rawHull (surface S j).const μ (Fun.const E N) A - 𝓛.Q.w.hullAt θ μ (lat (𝓛.emb u N)) (B u) ∈ Icc 0 (rawHull (surface S j).const μ (Fun.const E N) A) := by
    have := (Samp.hullAt_le_hull _ _ θ μ).trans (((b u).reduces N).isLattice.hull_le Huge.w_mem (by simpa))
    exact ⟨by simpa [Sys.hull_sys, r.ne'] using this, sub_le_self _ (Weight.hullAt_nonneg ..)⟩
  refine (Legs.Likely.of_mean (t := η * μ * exc (Fun.const E N) A) (fun u => (k u).1) (by positivity) (fun mean m => ?_) (.of_mem k)).mono fun u h Y y => ?_
  · have := liou mean m Unit i _ 0 N N _ μ θ _ n le_rfl inf_le_left s (𝓛.of_neutral n i) q.le p fun u => (Huge.Values.const N).inf (b u)
    simp only [← Weight.hullAt.eq_1, fun u => 𝓛.Q.w.hullAt_inf_kernel θ μ (show lat (𝓛.emb u N) ≤ _ from inf_le_left), unnormalisedHull_inf_kernel (const_mem S j N) q.le] at this
    refine this.trans ((div_le_iff₀ p).2 ?_)
    linarith [mul_le_mul_of_nonneg_right l (mul_pos q r).le]
  · refine (((b u).reduces N).close y).balancedAt ?_
    rw [Sys.hull_sys, le_div_iff₀ r] at f
    rw [Samp.BalancedAt, ((b u).reduces N).isLattice.mean_rank Huge.w_mem, Samp.hullAt_sampled, Sys.rank_sys]; linarith

theorem Legs.SeesPoints.balancedAt (h : 𝓛.SeesPoints) : Moderate fun η' ζ => ∀ {u a X M θ η μ}, u ∈ legBox 𝓛.lo 𝓛.hi → Degrees S j a X → 𝓛.IsLattice u X M →
    M.BalancedAt 𝓛.Q.w θ η μ → a 0 ≤ ζ * θ → 0 < θ → 0 ≤ μ → ∀ v ∈ 𝓛.means, M.BalancedAt v θ (η + η') μ := by
  refine Moderate.mono h fun η' ζ _ _ _ _ h u a X M θ η μ i d l k c p q => ?_
  rintro _ (rfl | rfl)
  · exact k.mono le_rfl (by linarith)
  obtain ⟨N, n, -, e⟩ := l.exists_holds d.over countable_empty
  refine (e _ Huge.γ_mem).symm.balancedAt (n.valid.balancedAt_of_le_len fun J s _ w => ?_)
  refine le_trans ?_ (n.valid.le_len (m := fun _ => θ) ((e _ Huge.w_mem).balancedAt k) (fun _ => ⟨p.le, le_rfl⟩) s ⟨θ, w⟩)
  have := n.valid.rank_pos
  gcongr _ * ?_
  rw [show (𝓛.Q.w fun _ => θ) = θ by simp]
  linarith [le_of_abs_le (h u i a X N d n θ p c J s)]

end RankTwoForms.Heights
