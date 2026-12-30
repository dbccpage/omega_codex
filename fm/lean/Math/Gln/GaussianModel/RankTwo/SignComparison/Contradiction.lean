import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.Descent.FarNearClasses

noncomputable section
namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent Arithmetic Surf Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {φ : Lattices.Lat → ℝ}

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [Large L] {W : AllFields τ L} {Y : Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L}
  {Q : Square Θ} [Q.Crossings] {F : Far W} {f : SitedFieldEmbedding S.const.lin F.K} {good : F.IsGood R f} {𝔈 : Algebraic R Θ} {ρ : 𝔈.Reference good} {a : RayPrime → ℝ}

variable (𝔈) in
def Algebraic.Acts : Prop := ∃ γ : 𝔈.G → 𝔈.coeff.surf.Prim → 𝔈.coeff.surf.Prim, (∀ g, (γ g).Surjective) ∧ (∀ X, Tendsto (γ · X) (𝓝 1) (𝓝 X)) ∧
  ∀ (P : Arithmetic.Path W) (B : P.Chosen R (Canonical R)) g (e e' : 𝔈.coeff.Hom B.shallow.coeff),
    𝔈.Evaluates 1 e → 𝔈.Evaluates g e' → ∀ X, e'.prim X = e.prim (γ g X)

private theorem triangle {x y z n δ ε : ℝ} (k : |x - y| ≤ δ * 1) (h : |y + z| ≤ δ * n) (l : (n + 1) * δ < ε) : |x + z| < ε := by grind

set_option maxHeartbeats 800000 in
theorem Reciprocal.not_opposes {η} (r : Reciprocal Q φ good η) (one : ∫ Λ, φ Λ ^ 2 = 1) (acts : 𝔈.Acts) (meets : 𝔈.Meets φ)
    (cuttingBlockFilter : ∀ v, (∀ X, ⟪X, v⟫ = ⟪(ρ.hom 0).prim X, η 0⟫) → HasKnives v) (zero : 𝔈.HasVisits φ a 0 0)
    (far : ∀ ν m, HasKnives ν → (∀ ξ : LogLeg, ξ.2.2 = 0 → m ≤ ⟪(ρ.hom ξ).prim ν, η ξ⟫) → 𝔈.HasVisits φ a ν m) : ¬ρ.Opposes Q a := fun o => by
  obtain ⟨γ, onto, cont, act⟩ := acts
  have proj (ξ) : ∃ v, ∀ X, ⟪X, v⟫ = ⟪(ρ.hom ξ).prim X, η ξ⟫ := ⟨_, ((ρ.hom ξ).prim.toContinuousLinearMap.adjoint_inner_right · _)⟩
  choose v hv using proj
  have same {T V} (h : ρ.CancelsFrobeniusAt Q T V) : ∃ s ∈ typicalFar W, ∀ w : 𝔈.Visit φ s, (∀ᶠ i in w.𝒰, w.x i ∈ T) →
      ∃ g ∈ V, ∀ X, ⟪w.e.prim (γ g X), w.η⟫ = ⟪X, v w.ξ⟫ := ⟨_, h.and r.eq, fun w m => by
    obtain ⟨g, m, e, ev, alike⟩ := w.mem.1 w.fine w.toPath w.B rfl m
    exact ⟨g, m, fun X => by rw [← act _ _ g _ e w.evaluates ev, hv, w.mem.2 w.fine w.toPath w.B _ rfl w.near _ _ _ alike]⟩⟩
  have near {ν m} (h : 𝔈.HasVisits φ a ν m) (X) (ξs : Finset LogLeg) (z) (close : ∀ ξ ∈ ξs, dist (z, 0) ξ.2 ≤ 8⁻¹) {ε} (p : 0 < ε) : ∃ u, m ≤ ⟪ν, u⟫ ∧ ∀ ξ ∈ ξs, |⟪X, v ξ⟫ + ⟪X, u⟫| < ε := by
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt p (‖X‖ + 1)
    obtain ⟨T, freq, two, ret⟩ := o.often _ (Metric.tendsto_nhds.1 (cont X) δ p) _ (pow_pos p 2)
    obtain ⟨s, typ, same⟩ := same ret
    refine (h δ p T freq two s typ _ ξs rfl close).imp fun u => And.imp_right fun h ξ m => ?_
    obtain ⟨w, rfl, m, h⟩ := h ξ m
    obtain ⟨g, (d : dist _ _ < δ), e⟩ := same w m
    have k := abs_real_inner_le_norm (w.e.prim (γ g X - X)) w.η
    grw [LinearIsometry.norm_map, ← dist_eq_norm, d.le, (sq_le_one_iff₀ (norm_nonneg _)).1 (w.near.norm_le.trans_eq one), map_sub, inner_sub_left, e] at k
    exact triangle k (h X) l
  have step {ξ ξ' : MainLog} (l : dist ξ.2 ξ'.2 ≤ 8⁻¹) (X) : ⟪X, v (LogLeg.ofMain ξ)⟫ ≤ ⟪X, v (LogLeg.ofMain ξ')⟫ := le_of_forall_pos_le_add fun ε p => by
    obtain ⟨u, -, h⟩ := near zero X {LogLeg.ofMain ξ, LogLeg.ofMain ξ'} ξ.2 (by simpa) (half_pos p)
    linear_combination (abs_lt.1 (h (LogLeg.ofMain ξ) (by simp))).2 + (abs_lt.1 (h (LogLeg.ofMain ξ') (by simp))).1
  have const {ξ : LogLeg} (z : ξ.2.2 = 0) (X) : ⟪X, v ξ⟫ = ⟪X, v 0⟫ := .trans (b := ⟪X, v (ξ.1, ξ.2.1, 0)⟫) (by rw [← z]) <|
    IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun ξ => ⟪X, v (LogLeg.ofMain ξ)⟫)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun ξ => eventually_of_mem (Metric.closedBall_mem_nhds ξ (ε := 8⁻¹) (by norm_num)) fun _ m =>
      (step (le_of_max_le_right m) X).antisymm (step ((dist_comm ..).trans_le (le_of_max_le_right m)) X)) (ξ.1, ξ.2.1) 0
  obtain ⟨s, typ, same⟩ := same o.all
  obtain ⟨w, X, n⟩ := meets s typ
  obtain ⟨g, -, e⟩ := same w (by simp)
  obtain ⟨X, rfl⟩ := onto g X
  have p : 0 < ⟪v 0, v 0⟫ := real_inner_self_pos.2 fun z => n (by rw [e, const w.cls_eq, z, inner_zero_right])
  obtain ⟨u, l, h⟩ := near (far _ 0 (cuttingBlockFilter _ (hv 0)) fun ξ z => hv ξ _ ▸ p.le.trans (const z _).ge) (v 0) {0} 0 (by simp) p
  exact l.not_gt (neg_of_add_lt_right (lt_of_abs_lt (h _ (Finset.mem_singleton_self _))))

end RankTwoForms.Same
