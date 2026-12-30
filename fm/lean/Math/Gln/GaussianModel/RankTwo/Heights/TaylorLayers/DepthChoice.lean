import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.NearModuleApproximation

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations hiding red
open GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Filter Topology ValuedField
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {I : Type} {𝒢 : Ground Q R j} {F : Far W} {𝓠 : 𝒢.AtPrime F} {pad : Set Site} {ρ : ℝ}

theorem IsPresentedOnInterval.mono {m δ ε H δ' ε' H' Ψ} (h : IsPresentedOnInterval 𝓠 pad ρ m δ ε H Ψ) (d : δ' ≤ δ) (e : ε ≤ ε') (k : ε * δ ≤ ε' * δ') (l : H ≤ H') : IsPresentedOnInterval 𝓠 pad ρ m δ' ε' H' Ψ := by
  obtain ⟨Φ, ξ, ℓ, v, θ, O, cost, big, hξ, hℓ, hv, deep, meas, most, alike⟩ := h
  have := hℓ.1
  refine ⟨Φ, ξ, ℓ, v, θ, O, fun n i => 𝒢.mono (cost n i) (by gcongr), big.trans (by gcongr), hξ, hℓ, hv, d.trans deep, meas, most.trans_le' (by gcongr), fun u m => ?_⟩
  obtain ⟨T, Z, Z', Γ, a, b, c, d, e, f, pos, same, h⟩ := alike u m
  have le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k hv.le) pos.le
  exact ⟨T, Z, Z', Γ, a, b, c, d, e, f, pos, same, h.le, h.fst.mono le, h.snd.mono le, fun i => (h.image i).mono le, fun i => (h.preimage i).mono le⟩

theorem exists_flat [ValuedLimits] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {δ B : I → ℝ} {Ψ : I → ℕ → F.K.Sub (Unit ⊕ Unit)} [∀ n, HasLim (Ψ · n)]
    (pos : ∀ᶠ i in 𝒰, 0 < δ i) (nonneg : ∀ᶠ i in 𝒰, 0 ≤ B i) (cheap : ∀ m, ∀ ε > 0, ∀ η > 0, ∀ᶠ i in 𝒰, IsPresentedOnInterval 𝓠 pad ρ m (δ i) ε (η * B i) (Ψ i)) :
    ∃ r₀ : I → ℝ, (∀ i, 0 < r₀ i) ∧ Tendsto r₀ 𝒰 (𝓝 0) ∧ ∀ r, r₀ ≤ᶠ[𝒰] r → Tendsto r 𝒰 (𝓝 0) →
      IsFlat 𝒰 (fun i => r i * δ i) Ψ ∧ ∀ m, ∀ ε > 0, ∀ η > 0, ∀ᶠ i in 𝒰, IsPresentedOnInterval 𝓠 pad ρ m (r i * δ i) ε (η * B i) (Ψ i) := by
  obtain ⟨V, -⟩ := exists_valuedProd 𝒰 (fun _ => F.K) pos
  let a (n) := exc (red (Lin.Sub.map (piInr Unit) ⊤)) (red (.pi fun _ => V.lim (Ψ · n)))
  obtain ⟨x, p, zero, h⟩ := exists_slow_pos (l := 𝒰)
    (p := fun x i => ∀ m ∈ Finset.range ⌈x⁻¹⌉₊, IsPresentedOnInterval 𝓠 pad ρ m (δ i) (x * x) (x * B i) (Ψ i) ∧ a m - x ≤ dimAt (x * x * δ i) (Ψ i m)) fun x p =>
    (Finset.eventually_all _).2 fun m _ => (cheap m _ (mul_pos p p) x p).and
      ((tendsto_dimAt V pos (mul_pos p p) m).eventually_const_le ((sub_lt_self _ p).trans_le (red_le_excMod _ _)))
  have mem (m) : ∀ᶠ i in 𝒰, m ∈ Finset.range ⌈(x i)⁻¹⌉₊ := by
    simpa [Nat.lt_ceil] using (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨zero, .of_forall p⟩)).eventually_gt_atTop (m : ℝ)
  refine ⟨x, p, zero, fun r le t => ⟨fun n s q ε e => ?_, fun m ε e η q => ?_⟩⟩
  · obtain ⟨θ, l, b : 0 < θ⟩ := (((tendsto_excMod_zero ..).eventually_lt_const (lt_add_of_pos_right (a n) (half_pos e))).and self_mem_nhdsWithin).exists
    have mono {θ θ' : ℝ} (p : 0 < θ) (l : θ ≤ θ') (A : F.K.Sub _) : dimAt θ A ≤ dimAt θ' A := by rw [dimAt_eq p, dimAt_eq (p.trans_le l)]; exact excMod_mono _ _ l
    filter_upwards [h, mem n, le, pos, (tendsto_dimAt V pos b n).eventually_le_const l, t.eventually_le_const b, zero.eventually_le_const q,
      zero.eventually_le_const (half_pos e)] with i h mem le pos l t q e
    specialize p i; have := p.trans_le le
    linarith [(h n mem).2, @mono (r i * δ i) (θ * δ i) (by positivity) (by gcongr) (Ψ i n),
      @mono (x i * x i * δ i) (s * (r i * δ i)) (by positivity) (by rw [mul_assoc]; gcongr) (Ψ i n)]
  · filter_upwards [h, mem m, le, pos, nonneg, t.eventually_le_const one_pos, zero.eventually_le_const q, zero.eventually_le_const e] with i h mem le pos n t a b
    specialize p i
    exact (h m mem).1.mono (mul_le_of_le_one_left pos.le t) ((mul_le_of_le_one_left p.le (le.trans t)).trans b) (by rw [mul_assoc]; gcongr) (by gcongr)

end RankTwoForms.Heights.Thick
