import Gln.GaussianModel.RankTwo.SignComparison.Twist.FrameExtension
import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Volume.Defs
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Scaling.AlgebraicLatticeAbsorption

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points Descent Heights Heights.Complete ValuedField Filter Topology Real Finset
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] {S : GenericSurface Ω} {τ : _} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L}
  {Y : Coordinate W} {R : S.Realises Y} {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} (good : F.IsGood R f) (𝓕 : Frames F.surface)

structure RatioCountHypotheses (l : ℝ → ℝ → Filter (Samp F.K (F.sample R f).P × ℝ)) : Prop where
  fits : F.surface.Fits (F.sample R f)
  pad {M} : ExactFrameFilter.IsAlg (Q := F.sample R f) F.surface M → 𝓕.Pad M
  le {a b} : 0 < a → 0 < b → after 𝓕 (l a b) ≤ tamePairs 𝓕 a b
  hasLocal (t) : HasLocal ((F.sample R f).turn t) 𝓕 l
  solutions : HasSolutions (F.sample R f) F.surface fun a b => after 𝓕 (l a b)
  mixtures (ξ) : HasMixtures (huge good ξ)
  bridge {ξ : LogLeg} : 1 ≤ exp ξ.1 → ∃ low : Multiset Member → Multiset Member, (∀ t, Member.total (low t) ≤ (1 + |ξ.1|) * Member.total t) ∧
    ∀ A > 0, ∀ {P : ℝ × ℝ → Prop}, (∀ᶠ p in Descent.late, P p) → ∀ᶠ p in whole A, ∃ q, P q ∧ ∀ {Z U e}, (huge good ξ).Q.Typed (huge good ξ).sides Z U A q e →
    ∃ M : Samp F.K (F.sample R f).P, Sided ((F.sample R f).turn ξ.2) F.surface M Z.rank U A p e ∧
      ∀ t, letI Z' := Z * sysOver S (huge good ξ).f (S.prod (low t)); Z'.rank = Z.rank * (1 / 2) ^ t.card ∧ (huge good ξ).coeff.surf.Fixed Z' ∧
        IsBoth (F.sample R f) F.surface (.exp ξ) Z' (M * ((F.sample R f).turn ξ.2).plain t)

variable {good 𝓕} {l : ℝ → ℝ → Filter (Samp F.K (F.sample R f).P × ℝ)} (h : RatioCountHypotheses good 𝓕 l) [Counted F.surface] {φ : Lattices.Lat → ℝ} {ξ : LogLeg} {z M m γ d θ Λ ε : ℝ}
  {η : (huge good ξ).coeff.surf.Prim} {E : Coeff S} {ν : E.surf.Prim} {σ : Kind} {B : (F.sample R f).P → F.K.Sub Unit} {T : Set Site}
include h

theorem RatioCountHypotheses.often (near : NearAt φ (huge good ξ) η) (e : E.Hom (huge good ξ).coeff) (K : Knife E (fun _ => z, ν)) (s1 : 1 ≤ exp ξ.1) (v : σ.Valid) (k : σ.k = σ.b)
    (bound : HasSteps φ M) (γ0 : 0 < γ) (big : 4 * M * γ < m) (level : ∀ Λ, σ.m Λ ≤ m + γ * φ Λ) (za : 6 / exp ξ.1 ≤ σ.a / exp ξ.1 - 2 * z) (zb : 6 ≤ σ.b - 2 * z)
    (count : d ≤ (σ.b - z - m) * (σ.a / exp ξ.1 - z) - ‖ν‖ ^ 2 - 10 * m * (σ.b - z + 1) / exp ξ.1 + 2 * γ / exp (ξ.1 / 2) * ⟪e.prim ν, η⟫)
    (values : ((F.sample R f).leg (.exp ξ)).Values F.surface.g (fnOver S (legEmb S f (.exp ξ)) K.A) B) (o : ∀ z, On K.sites (B z))
    (i : K.sites ⊆ T) (t : T.Countable) (θ0 : 0 < θ) (Λ0 : 0 < Λ) (ε0 : 0 < ε) : Often 𝓕 σ T (e.emb K.Γ) B K.η (K.σ * exp ξ.1 * d) θ Λ ε := by
  classical
  have := K.pos.1
  have le := (h.le v.a v.b).trans tamePairs_le
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt ε0 (9 + K.σ * exp ξ.1)
  obtain ⟨X, line, approaches, solve⟩ := h.solutions e K ξ.1.exp_pos (sub_pos.1 (za.trans_lt' (by positivity))) (sub_pos.1 (zb.trans_lt' (by positivity)))
  simp only [show (Leg.exp ξ : ℝ) = exp ξ.1 from rfl] at solve
  obtain ⟨ι, _, U, c, u, c0, side, mix⟩ := h.mixtures ξ (d := ![σ.b - 2 * z, σ.a / exp ξ.1 - 2 * z]) near bound γ0 big line approaches zb za δ0
  have C0 := sum_nonneg fun i (_ : i ∈ univ) => c0 i
  obtain ⟨ρ, ρ0, hρ⟩ := exists_pos_mul_lt δ0 (Λ + (1 + 2 * ∑ i, c i) * exp ξ.1)
  obtain ⟨Λ₀, p₀, sur⟩ := survives 𝓕 v le (tendsto_tame.mono_left (h.le v.a v.b))
  obtain ⟨Λ₁, p₁, loc⟩ := h.hasLocal ξ.2 v k u c0 (fun Λ => (level Λ).trans_lt (side Λ)) p₀ δ0
  obtain ⟨Λ₂, p₂, sur⟩ := sur c0 p₁ δ0
  obtain ⟨e₀, loc, mix⟩ := (loc.and (mix (2 * (Λ₂ / exp ξ.1)) (by positivity))).exists
  obtain ⟨A, A0, loc, mix⟩ := ((eventually_gt_atTop 0).and (loc.and mix)).exists
  obtain ⟨low, total, bridge⟩ := h.bridge s1
  obtain ⟨p, loc, q, ⟨Z, typed, δ₁, q₁, mix⟩, bridge⟩ := (loc.and (bridge A A0 mix)).exists
  choose N n both using fun i => bridge (typed i)
  obtain ⟨s, small, loc⟩ := loc N _ n (δ₁ / (1 + |ξ.1|)) (by positivity)
  have r (i) : 0 < (Z i).rank * (1 / 2) ^ s.card ∧ ∀ z, (N i * ((F.sample R f).turn ξ.2).plain s).rank z = (Z i).rank * (1 / 2) ^ s.card :=
    ⟨mul_pos (n i).1 (by positivity), fun z => by rw [Samp.rank_mul, (n i).rank, Sample.rank_plain]⟩
  obtain ⟨j, mix, solve⟩ := ((mix _ ((total s).trans ((le_div_iff₀' (by positivity)).1 small))).and (solve (Λ := Λ₂ / exp ξ.1) (univ.image fun i => Z i * sysOver S (huge good ξ).f (S.prod (low s))) t i
    (fun z => On.mono (o z) i) values (by positivity) ρ0 (forall_mem_image.2 fun i _ => (both i s).2.1))).exists
  refine ((sur _ _ ⟨r, loc⟩ θ θ0).often (η := K.η + ρ) (d := K.σ * exp ξ.1 * (d - δ) - (1 + 2 * ∑ i, c i) * exp ξ.1 * ρ) (B := B) v le c0 r
    (On.mono (e.emb.on K.on_Γ) i) p₀.le p₂.le (by positivity) θ0 Λ0.le ?_).mp ((𝓕.eventually_holds σ one_pos).mono fun y ⟨x, _⟩ h =>
      ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) θ0.le) x.unit_pos.le)⟩)
  refine (solve.and_eventually (le (𝓕.valid_pairs ..))).mono fun y ⟨⟨off, J, sub, share, lo, hi⟩, a, b, _⟩ => ⟨off, J, sub, share, ?_⟩
  have := a.κ_pos; have := a.rank_pos; have := b.κ_pos; have := b.rank_pos
  replace lo : (K.σ * ((σ.b - z) * (σ.a / exp ξ.1 - z) - ‖ν‖ ^ 2) - ρ) * exp ξ.1 ≤ _ := (le_div_iff₀ a.unit_pos).2 (le_trans (le_of_eq (by ring)) lo)
  replace hi (i) : genericHull F.surface y J (N i * ((F.sample R f).turn ξ.2).plain s) ((Z i).rank * (1 / 2) ^ s.card) Λ₂ ≤ K.σ * exp ξ.1 * (huge good ξ).coeff.surf.V.hull
      (X j * (Z i * sysOver S (huge good ξ).f (S.prod (low s)))) ![σ.b - 2 * z, σ.a / exp ξ.1 - 2 * z] (2 * (Λ₂ / exp ξ.1)) + ρ * exp ξ.1 := by
    have := hi _ (mem_image_of_mem _ (mem_univ i)) _ (both i s).2.2
    rw [(both i s).1, ← mul_assoc (Λ₂ / _), div_mul_cancel₀ _ ξ.1.exp_pos.ne'] at this
    have p := (n i).1
    exact (div_le_iff₀ (by positivity)).2 (this.trans_eq (by ring))
  replace hi := sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hi i) (c0 i)
  simp only [mul_add (c _), sum_add_distrib, mul_left_comm (c _) (K.σ * _), ← mul_sum, ← sum_mul] at hi
  simp only [mul_sub (c _), sum_sub_distrib, ← sum_mul, Matrix.cons_val, inner_neg_left, norm_neg, LinearIsometry.norm_map] at mix
  linear_combination (1 + ∑ i, c i) * lo + hi + K.σ * exp ξ.1 * (mix + count)

end RankTwoForms.Same.Twist
