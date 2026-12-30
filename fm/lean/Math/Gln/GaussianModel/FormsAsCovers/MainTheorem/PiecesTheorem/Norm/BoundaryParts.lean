import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.GoodPrimeCuspForm

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Summit.Fibres Filter NumberField Set Topology
open FormsAsCovers.Boundary.Good (IsRapid InTube IsBase OnBoundary Norms IsSplit)
open Grand (HasField Fld frank)
open Grand.Limit
open FormsAsCovers.Graph (Pair graph IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Boundary (thetaProfileOrder)
open FormsAsCovers.Tube (view)

variable {P : Type} [Divisors P] {Z u : P → ℝ} {d : ℕ} [NeZero d] {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] [NeZero N]
  {pr : P → Pair n} {b : ℝ} {f : ℤ → Lattices n N → ℝ} (fam : IsFamily pr)
include fam

variable (d) in
theorem exists_decays (h : IsSpecial Z N pr) (fin : ∀ p, 0 < Z p → (pr p).chain.mirror.z = 0) (hb : 1 < b) (rapid : IsRapid b f)
    (short : ∀ j, ∃ σ, IsShort (f j) σ) : ∃ H : P → ℝ, IsConvex H ∧ ∃ e, ∀ φ, ∀ A ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∃ E : Fin 3 → P → ℝ,
      (∀ p, |(view (pr p).chain 1).val φ| ≤ ∑ i, E i p + ε * majorant p) ∧ ∀ i, E i ∈ (whole P).Div ∧
        ∃ V ∈ base pr, ∃ j, Clipped Z (E i - V) H d e (fun T => test pr T (f j) Z) (ε / A ^ j.natAbs) := by
  obtain ⟨H, cH, e, a, ha, decays⟩ := exists_clipped d h hb rapid short
  refine ⟨H, cH, e, fun φ A hA ε pε => ?_⟩
  have U : FormsAsCovers.Boundary.HasUnits fun p => view (pr p).chain 1 := ⟨(h.charts.units.smul _).unit, (h.charts.units.smul _).bound⟩
  have v := isBase fam fun p q => ⟨h.1.mem p q, fin p q⟩
  have pos : 0 < b := by positivity
  have grows := tendsto_pow_atTop_atTop_of_one_lt hb
  have unit : (fun p => (view (pr p).chain 1).val φ) ∈ units P := U.1 _
  obtain ⟨K, split⟩ := FormsAsCovers.Boundary.Good.exists_split (f := Subtype.val) (h := fun p => |(view (pr p).chain 1).val φ|) U v
    ⟨_, (IsConvex.max (Divisors.unit_mem unit) (Divisors.unit_mem (neg_mem unit))).dominates⟩ (FormsAsCovers.Boundary.Good.onBoundary_units {φ} (zero_mem _) (by simp)) 5
  obtain ⟨E, split⟩ := (grows.eventually (split 1)).choice
  obtain ⟨l, small⟩ := FormsAsCovers.Boundary.Good.exists_absorb hb (A := A ^ 4 * a ^ 4) (by positivity) 1
  obtain ⟨C, hC, sees⟩ := decays (l + 1)
  obtain ⟨J, ⟨split, dom⟩, small, lε⟩ := (split.and <| (small C).and <|
    grows.inv_tendsto_atTop.eventually_le_const pε).exists
  rw [pow_one] at small split
  refine ⟨E J, fun p => (sub_le_iff_le_add.1 (split.le p)).trans (add_le_add_right (mul_le_mul_of_nonneg_right lε (majorant_pos p).le) _), fun i => ?_⟩
  have div : E J i ∈ (whole P).Div := (FormsAsCovers.Boundary.Good.dominates (f := id) (fun _ => id) (dom i).2.choose_spec.2).div
  have quot (i : ℤ) : b ^ i / b ^ J = b ^ (i - J) := by rw [zpow_sub₀ pos.ne', zpow_natCast]
  have long {i : ℤ} (l : 2 * J ≤ i) : b ^ J ≤ b ^ i / b ^ J := by rw [quot, ← zpow_natCast]; exact zpow_le_zpow_right₀ hb.le (by omega)
  have range {i : ℤ} (l : i.natAbs ≤ 4 * J) : b ^ i / b ^ J ∈ Icc ((b ^ J) ^ 5)⁻¹ ((b ^ J) ^ 5) := by
    rw [quot, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    constructor <;> exact zpow_le_zpow_right₀ hb.le (by omega)
  obtain ⟨j, abs, _, ⟨-, V, mem, above⟩, miss⟩ : ∃ t : ℤ, t.natAbs = 3 * J ∧ ∃ V ∈ under Z pr,
      ∀ p : {p // 0 < Z p}, InTube (view (pr p).chain 1) (b ^ t / b ^ J) (b ^ (-t) / b ^ J) → E J i p ≤ V p := by
    fin_cases i
    · exact ⟨3 * J, by omega, split.first.misses v.first (long (by omega)) (by positivity)⟩
    · exact ⟨-(3 * J), by omega, (split.second.misses v.second (long (i := - -(3 * J)) (by omega)) (by positivity)).imp fun V h => ⟨h.1, fun p k => h.2 p k.mirror⟩⟩
    · exact ⟨3 * J, by omega, split.rest _ (range (by omega)) _ (range (by omega))⟩
  refine ⟨div, V, mem, j, (sees j J _ (sub_mem div (Space.mem_div (base_convex fam mem).1)) fun p q tube => sub_nonpos.2 ((miss ⟨p, q⟩ tube).trans (above _))).mono
    (fun _ _ => le_rfl) ((le_div_iff₀ (by positivity)).2 (le_trans ?_ (small.trans lε)))⟩
  exact le_of_le_of_eq (b := C * a ^ (4 * J) / (b ^ J) ^ (l + 1) * A ^ (4 * J)) (by gcongr <;> first | assumption | omega) (by ring)

variable {X : Summit.Model P d} {B : (convex P).Convex}

omit [NeZero d] in
theorem IsSolid.exists_covers (solid : IsSolid X B u pr) {good : (P → ℝ) → Prop} (parts : ∀ φ, ∀ ε > (0 : ℝ), ∃ E : Fin 3 → P → ℝ,
    (∀ p, |(view (pr p).chain 1).val φ| ≤ ∑ i, E i p + ε * majorant p) ∧ ∀ i, E i ∈ (whole P).Div ∧ ∃ V ∈ Boundary.base pr, good ((E i - V) ⊔ 0)) {ε : ℝ} (pos : 0 < ε) :
    ∃ S, Covers X B u ε S ∧ ∀ D ∈ S, good D := by
  obtain ⟨toric, neg⟩ := solid
  have one (φ) {ε : ℝ} (p : 0 < ε) : ∃ S, Covers X B (fun p => |(pr p).chain.val φ|) ε S ∧ ∀ D ∈ S, good D := by
    obtain ⟨ψ, same⟩ : ∃ ψ, ∀ c : Grand.Chain n, (Tube.view c 1).val ψ = c.val φ :=
      have k (γ : GL (Fin n) Grand.𝔸) : ∃ ψ, ∀ c : Grand.Chain n, (γ • c).val ψ = c.val φ := ⟨γ • φ, fun c => by rw [Grand.Chain.smul_val, inv_smul_smul]⟩; k _
    obtain ⟨E, le, k⟩ := parts ψ ε p
    choose div V mem clip using k
    have all : ∑ i, V i ∈ Boundary.base pr := sum_mem fun i _ => mem i
    refine ⟨.ofFn fun i => (E i - V i) ⊔ 0, ⟨List.forall_mem_ofFn_iff.2 fun i => ⟨le_sup_right,
      Space.sup_div (Y := whole P) (sub_mem (div i) (Space.mem_div (Y := whole P) (base_convex fam (mem i)).1)) (zero_mem _)⟩,
      _, Space.mem_div (Y := convex P) (base_convex fam all).1, (base_convex fam all).2, neg _ all, fun q => ?_⟩,
      List.forall_mem_ofFn_iff.2 clip⟩
    simp only [List.sum_ofFn, Pi.add_apply, Finset.sum_apply, Pi.sup_apply, ← same]
    grw [le, X.le_weak, ← Finset.sum_le_sum fun i _ => le_max_left ((E i - V i) q) _]
    simp
  have many (k) (φ : Fin k → Grand.Exponent n) {ε : ℝ} (p : 0 < ε) : ∃ S, Covers X B (fun p => ∑ i, |(pr p).chain.val (φ i)|) (k * ε) S ∧ ∀ D ∈ S, good D := by
    induction k with
    | zero => exact ⟨[], ⟨by simp, 0, zero_mem _, le_rfl, neg _ (zero_mem _), fun _ => by simp⟩, by simp⟩
    | succ k ih =>
      obtain ⟨⟨S, a, b⟩, S', a', b'⟩ := And.intro (one (φ 0) p) (ih (φ ·.succ))
      exact ⟨_, (a.add a').mono (fun _ => (Fin.sum_univ_succ _).le) (by push_cast; linarith), List.forall_mem_append.2 ⟨b, b'⟩⟩
  obtain ⟨k, φ, v, dv, v0, nv, le⟩ := toric _ (half_pos pos)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos pos) k
  obtain ⟨S, a, b⟩ := many k φ δ0
  exact ⟨S, ((show Covers X B ((ε / 2) • X.weak + v) (ε / 2) [] from ⟨by simp, v, dv, v0, nv, by simp⟩).add a).mono
    (fun p => (le p).trans_eq (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)) (by linarith), b⟩

end FormsAsCovers.Summit.Boundary
