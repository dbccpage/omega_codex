import Gln.GaussianModel.Ramanujan.FormalSchemes.Germs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.PowerBases

namespace RamanujanBound.Formal.Example

open TopologicalSpace Filter Topology

theorem independent_of_span {S σ : Type} [CommRing S] [IsDomain S] [Fintype σ] {p : ℕ} [AddPow S p] {e z : σ → S} (b : IsFrobBasis p z) {c : S}
    (n : c ≠ 0) (span : ∀ i, ∃ G : σ → S, c ^ p * z i = ∑ j, G j ^ p * e j) (φ : σ → S) (h : ∑ j, φ j ^ p * e j = 0) : φ = 0 := by
  classical
  choose G hG using span
  choose H hH using fun j => b.2 (e j)
  have key (φ : σ → S) : ∑ i, Matrix.vecMul φ (.of H) i ^ p * z i = ∑ j, φ j ^ p * e j := by
    simp only [← hH, Matrix.vecMul, dotProduct, AddPow.sum, Finset.sum_mul, Finset.mul_sum, mul_pow, mul_assoc]
    exact Finset.sum_comm
  have p0 := AddPow.ne_zero S (Q := p)
  have : Matrix.of G * .of H = c • 1 := funext fun i => b.1 <| (key (G i)).trans <| by simp [← hG, Matrix.one_apply, p0]
  refine Matrix.eq_zero_of_vecMul_eq_zero (M := .of H) (fun d => ?_) (b.1 (by simp [key, h, p0]))
  simpa [d, n] using congrArg Matrix.det this.symm

variable {k : Type} [Field k] [IsAlgClosed k] {p : ℕ} [Fact p.Prime] [CharP k p] {𝔛 : Space k p}

theorem exists_frame {e m : ℕ} (pos : 0 < e) {s : 𝔛.O ⊤} {y : Fin 𝔛.d → 𝔛.O ⊤} (hs : s ∈ 𝔛.deg ⊤ e) (hy : ∀ i, y i ∈ 𝔛.deg ⊤ e) (ne : s ≠ 0)
    (span : ∀ {n : ℤ} {x F}, 𝔛.IsGerm (p * n) x F → ∃ G : (Fin 𝔛.d → Fin p) → 𝔛.Z → 𝔛.Series, (∀ α, 𝔛.IsGerm (n + m * e) x (G α)) ∧
      ∀ᶠ z in 𝓝 x, 𝔛.taylor z s ^ (p * (m + 𝔛.d)) * F z = ∑ α, G α z ^ p * 𝔛.taylor z (∏ i, y i ^ (α i : ℕ) * s ^ (p - α i))) :
    ∃ F : 𝔛.Frame, F.s = s := by
  refine ⟨⟨e, m, pos, s, y, hs, hy, fun x => ?_, span⟩, rfl⟩
  obtain ⟨z, b⟩ := 𝔛.exists_basis (𝔛.isChart_chart x)
  have h := 𝔛.mem_chart x
  have : IsDomain 𝔛.Series := NoZeroDivisors.to_isDomain _
  refine independent_of_span ((isPBasis_iff_linearDet (p := p)).2 ((𝔛.isPBasis_iff (𝔛.isChart_chart x)).1 b x h))
    (pow_ne_zero (m + 𝔛.d) (mt (𝔛.eq_zero_of_taylor x hs) ne)) fun β => ?_
  classical
  let f := ∏ i, z i ^ (β i : ℕ)
  obtain ⟨G, -, e⟩ := span (n := 0) (x := x) (F := fun y => if h : y ∈ 𝔛.chart x then 𝔛.series₀ h f else 0)
    ⟨_, h, f, by simp, fun y h => by simp [h]⟩
  have e := e.self_of_nhds
  simp only [h, dite_true, f, map_prod (𝔛.series₀ h), map_pow (𝔛.series₀ h), pow_mul'] at e
  exact ⟨_, e⟩

end RamanujanBound.Formal.Example
