import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.LimitClassTower
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Monomials
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Volume.Cover

namespace FormsAsCovers.Powers.Factor
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology
open QuaternionForms hiding red ulim
open Grand.Volume (Exact vol ofMap single Monos counter)
open Grand.Variety (late familyProduct tens excess ev od below_familyProduct above_familyProduct)
open Grand.Variety.Cover (Tiny)
open Grand.Toric (points)
open Submodule (span)
open scoped Pointwise Grand.Volume

variable (𝓕 : Factor) {Q : Val 𝓕.E → ℝ} {δ : ℝ} {c : ℕ → Op 𝓕.F}

def IsSlight (δ : ℝ) (s : Op 𝓕.F) : Prop := ∃ R, Tiny 𝓕.H δ R ∧ s ∈ span (Op 𝓕.k.lin)ᵐᵒᵖ R

def IsSum (δ : ℝ) (Ψ : Finset 𝓕.E) (m : ℕ) (s : Op 𝓕.F) : Prop :=
  ∃ R, Tiny 𝓕.H δ R ∧ ∃ g : 𝔖, g • s ∈ span (Op 𝓕.k.lin)ᵐᵒᵖ (tens ((fun ψ => ofMap (𝓕.u ψ m).rep.1) '' Ψ) R)

variable {𝓕} in
theorem IsSlight.isSum {s} (h : 𝓕.IsSlight δ s) (m) : 𝓕.IsSum δ {0} m (ev (ofMap (𝓕.u 0 m).rep.1) * od s) := h.imp fun R h => ⟨h.1, 1, by
  rw [one_smul]; exact Variety.mul_oddEmbedding_mem_of_mem_span (fun _ i => Submodule.subset_span (Variety.mul_mem_tens (Set.mem_image_of_mem (fun ψ => ofMap (𝓕.u ψ m).rep.1) (by simp)) i)) h.2⟩

set_option maxHeartbeats 1000000 in
theorem exists_sum (dim : 𝓕.d ≠ 0) (q : IsPolytope Q) (z : 0 ≤ Q) (big : 0 < vol (𝓕.isUnits.numbers 𝓕.stable) Q) (below : 𝓕.monos.Below (single c) (points Q)) (p : 0 < δ) :
    ∃ Ψ : Finset 𝓕.E, ↑Ψ ⊆ points Q ∧ ∀ᶠ m in late, ∃ σ β, IsUnit σ ∧ 𝓕.IsSlight δ 1 ∧ 𝓕.IsSlight δ σ ∧ 𝓕.IsSum δ Ψ m β ∧ ‖ev (c m) * od σ - β‖ ≤ δ := by
  classical
  have mult {P W} := 𝓕.isUnits.hasMult 𝓕.stable (P := P) (W := W)
  obtain ⟨𝔏, -, reads, base⟩ := Variety.Cover.exists_terms 𝓕.stable fun Λ p => by
    simpa [Volume.vol, dim, p.le, p.ne'] using mult .zero (by simpa using Monos.Fills.one) Λ p
  have prod {δ} {R R' : Set (Op 𝓕.F)} : Tiny 𝓕.H (δ / 3) R → Tiny 𝓕.H (δ / 3) R' → Tiny 𝓕.H δ (tens R R') :=
    fun ⟨_, _, r, s, x, l⟩ ⟨_, _, r', s', x', l'⟩ => ⟨_, _, r.tens r', Variety.tens_mono s s', x.mul x', by linarith [𝓕.H.tilt_mul_le_two x x' zero_le_one]⟩
  have fills {W W' A B} (a : 𝓕.monos.Fills W A) (b : 𝓕.monos.Fills W' B) : 𝓕.monos.Fills (familyProduct W W') (A + B) := ⟨below_familyProduct a.1 b.1, above_familyProduct a.2 b.2⟩
  obtain ⟨X, f, w⟩ := 𝓕.isUnits.exists_fills 𝓕.stable q z
  obtain ⟨k, small, small'⟩ := ((Variety.tendsto_inv_nat.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually
    ((w.eventually_flow 𝓕.stable.scales one_pos (show 0 < δ / 3 by positivity)).and (w.eventually_flow 𝓕.stable.scales one_pos (show 0 < δ / 3 / 3 by positivity)))).exists
  have s0 : (0 : ℚ) < (2 ^ k)⁻¹ := by positivity
  obtain ⟨Z, r, o, f⟩ := f _ s0
  replace small := Variety.Cover.tiny_of_within (H := 𝓕.H) (𝒰 := late) (δ := δ / 3) r o (by simpa using small)
  replace small' := Variety.Cover.tiny_of_within (H := 𝓕.H) (𝒰 := late) (δ := δ / 3 / 3) r o (by simpa using small')
  rw [← Volume.points_smul s0] at f
  have poly := q.ratCast_smul s0.le
  have nonneg := smul_nonneg (Rat.cast_nonneg (K := ℝ).2 s0.le) z
  obtain ⟨Ψ, fin, tiles⟩ := Blur.True.exists_tiles poly nonneg k
  rw [smul_smul, ← Rat.cast_mul, mul_inv_cancel₀ (by positivity), Rat.cast_one, one_smul] at tiles
  replace big : 0 < vol (𝓕.isUnits.numbers 𝓕.stable) ((((2 ^ k)⁻¹ : ℚ) : ℝ) • Q) := by rw [Vol.vol_smul _ q]; positivity
  generalize (((2 ^ k)⁻¹ : ℚ) : ℝ) • Q = P at f poly nonneg tiles big
  lift Ψ to Finset 𝓕.E using fin
  refine ⟨Ψ, fun ψ m => tiles.le ⟨ψ, m, 0, fun G => by simpa using nonneg G, add_zero ψ⟩, ?_⟩
  obtain ⟨W, w, eW⟩ : ∃ W, 𝓕.monos.Fills W Ψ ∧ ∀ m, (W m : Set (Op 𝓕.F)) = (fun ψ => ofMap (𝓕.u ψ m).rep.1) '' Ψ :=
    ⟨_, Set.biUnion_of_singleton (Ψ : Set 𝓕.E) ▸ Monos.Fills.finsetSup (𝓜 := 𝓕.monos) (s := Ψ) fun ψ _ => .of_mono ⟨_, 𝓕.isUnits.agrees_rep ψ, rfl⟩, fun m => by
      ext; simp [Finset.sup_apply, eq_comm]⟩
  have all := fills .one (fills w (fills f f))
  rw [zero_add, ← add_assoc, tiles] at all
  have le := ((below_familyProduct below f.1).sub all.2).le
  rw [← Toric.points_add q poly] at all
  have one : (counter 𝓕.stable).tail Z (vol (𝓕.isUnits.numbers 𝓕.stable) P) = 1 := by simpa [big.ne'] using mult poly f _ big
  generalize vol (𝓕.isUnits.numbers 𝓕.stable) P = v at big one
  have third := div_pos p three_pos
  obtain ⟨m, lm⟩ := exists_nat_one_div_lt third
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt third (m + 1 + 1)
  obtain ⟨a, a0, large⟩ := exists_pos_lt_mul (mul_pos big θ0) (vol (𝓕.isUnits.numbers 𝓕.stable) (Q + P))
  have va := mul_pos big a0
  replace large := lt_of_mul_lt_mul_left (c := θ) (((mult (q.add poly) all _ va).trans_le (min_le_left ..)).trans_lt (by linarith)) va.le
  have near := (((reads (familyProduct 1 (familyProduct W (familyProduct Z Z)) ⊔ familyProduct (single c) Z) va).const_mul (a + 1)).sub
    ((reads (familyProduct 1 (familyProduct W (familyProduct Z Z))) va).const_mul a)).eventually_lt_const (u := θ) (by grw [sup_comm, le _ va]; linarith)
  by_contra no
  obtain ⟨j, ⟨no, z, z', y, o'⟩, near, full⟩ := ((base (fun n P => _ ∧ _ ∧ _ ∧ Tiny 𝓕.H (δ / 3) P ∧ 1 ∈ P) fun Y B r o neg => (Ultrafilter.eventually_not.2 no).and <| small.and <| small'.and <|
    (Variety.Cover.tiny_of_within r o (neg _ third)).and (.of_forall fun n => Finset.one_subset.1 (o n))).and
    (near.and ((reads Z big).eventually_const_le ((sub_lt_self 1 third).trans_eq one.symm)))).exists
  have fin := Variety.finite_tens (Z j.n).finite_toSet j.P.finite_toSet
  have mem : 1 ∈ tens (Z j.n : Set (Op 𝓕.F)) j.P := by simpa using Variety.mul_mem_tens (Finset.mem_coe.2 (Finset.one_subset.1 (o j.n))) (Finset.mem_coe.2 o')
  have pos := mul_pos (Nat.cast_pos.2 j.pos) big
  obtain ⟨σ, i, u, g, b, nb, h⟩ := Variety.exists_unit_denominator (K := Op 𝓕.k.lin) (θ := θ) (Set.finite_singleton (c j.n)) fin
    (Variety.finite_tens (familyProduct W (familyProduct Z Z) j.n).finite_toSet j.P.finite_toSet) pos (by
      rw [← Variety.one_tens, ← Variety.excess_assoc]
      exact (le_sub_iff_add_le.2 (Variety.excess_add_le pos a0 ..)).trans_lt (by simpa [Variety.union_tens, mul_assoc] using near)) m.succ_pos
  obtain ⟨β, x, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 (h _ rfl)
  rw [Set.union_eq_left.2 (Set.one_subset.2 mem)] at i
  obtain ⟨γ, assoc⟩ := Variety.exists_assoc
  refine no ⟨σ, β, u, ⟨_, prod z y, Submodule.subset_span mem⟩, ⟨_, prod z y, i⟩, ⟨_, prod (prod z' z') y, γ * g⁻¹, ?_⟩, ?_⟩
  · convert Variety.copy_mem_span (γ * g⁻¹) x using 2
    rw [← eW, Variety.coe_familyProduct, Variety.coe_familyProduct, Set.image_image]
    generalize tens (Z j.n : Set (Op 𝓕.F)) (Z j.n) = A
    simp only [Variety.tens_eq, Set.image_image2]
    exact (Set.image2_assoc (by simp [mul_smul, assoc, mul_assoc])).symm
  rw [← e, add_sub_cancel_left]
  rw [one_div] at lm; push_cast at nb; linarith [rank_mul_le_left b w]

end FormsAsCovers.Powers.Factor
