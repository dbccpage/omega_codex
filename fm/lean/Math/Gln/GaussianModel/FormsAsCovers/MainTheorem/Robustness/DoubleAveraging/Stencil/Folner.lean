import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Stencil.LinearConditions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.SmallSystemsOnRays
import Gln.GaussianModel.FormsAsCovers.FibrePowers.FunctionFields.Bounded
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Statement

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Second.Stencils

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact)
open Grand.Variety (ev od tens excess late emb HasPoints)
open scoped Pointwise Grand.Volume

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {φ : Powers.Flow k} {𝓣 : Smallness φ} {W : ℕ → Sys Ω} {δ ε C : ℝ}
  (𝓢 : 𝓣.Stable late W) (w : Systems k late W) (bounded : ∀ X : Sys Ω, X.Over k ⊤ → 𝓣.Bounded late fun _ => X) (s : Op Ω)
include 𝓢 w bounded

local notation "K" => Op k.lin

theorem exists_hulls (pC : 0 < C) (pε : 0 < ε) : ∃ A : Finset (Op Ω), 1 ∈ A ∧ ∃ κ > 0, 1 - ε < excess K κ (A : Set (Op Ω)) ∅ ∧ C * excess K (C * κ) (tens {1, s} A) ∅ < 1 + ε := by
  classical
  obtain ⟨X, rep⟩ := Volume.exists_sys k {1, s}
  have oX := rep.over (Finset.mem_insert_self ..) one_ne_zero
  obtain ⟨δ, pδ, small⟩ := 𝓢.small w pC.le (half_pos pε)
  obtain ⟨t, tiny, pt : 0 < t⟩ := ((bounded X oX δ pδ).and self_mem_nhdsWithin).exists
  obtain ⟨P, κ, o, -, pκ, base⟩ := 𝓢.bases (s := {W, φ.along t (fun _ => X) * W}) (by simp)
  have z : Systems k late (φ.along t (fun _ => X) * W) := (Systems.along (Eventually.of_forall fun _ => oX) pt).mul w
  have p : Systems k late P := .of_forall (o · |>.1)
  have one := tendsto_hullIn (p.mul w) pκ zero_le_one
  have two := tendsto_hullIn (p.mul z) pκ pC.le
  rw [(base _ (.inl rfl) w).eq zero_le_one, 𝓢.ruler zero_le_one, min_self] at one
  rw [(base _ (.inr rfl) z).eq pC.le] at two
  obtain ⟨n, w, one, two⟩ := (Eventually.and w ((one.eventually_const_lt (sub_lt_self 1 pε)).and (two.eventually_lt_const (u := 1 + ε)
    (by linarith [small _ tiny, 𝓢.ruler pC.le, min_le_left 1 C])))).exists
  have pu : (0 : ℝ) < (t : ℝ)⁻¹ := by positivity
  have oY := φ.over_flow pu ((o n).1.mul w)
  obtain ⟨Q, A, const, row, mem⟩ := Volume.exists_rep oY
  have eq {Y B Λ} (oY : Y.Over k ⊤) (r : Volume.Rep k (Y * Q) B) (m : 1 ∈ B) (p : 0 < Λ) : excess K Λ (B : Set (Op Ω)) ∅ = Y.hull k Λ / Λ :=
    (r.tail_eq p).trans (by rw [Volume.tail_one m, one_mul, Sys.hull_mul_const (Exact.rich k) oY.source const p.le])
  obtain ⟨B, both, coe⟩ := Bridge.rep_tens rep row
  rw [Finset.coe_pair] at coe
  refine ⟨A, mem, _, pκ n, by rw [one_mul] at one; rwa [eq oY row mem (pκ n), φ.hull_flow pu], lt_of_eq_of_lt ?_ two⟩
  rw [← coe, eq (oX.mul oY) (by rwa [mul_assoc X]) (coe.ge ⟨_, ⟨1, .inl rfl, map_one _⟩, _, ⟨1, mem, map_one _⟩, one_mul _⟩) (mul_pos pC (pκ n)),
    ← φ.hull_flow (inv_pos.1 pu), map_mul, φ.flow_flow_inv (inv_pos.1 pu), mul_left_comm _ (P n), ← mul_div_assoc, mul_div_mul_left _ _ pC.ne']
  rfl

theorem exists_absolute [HasPoints K (Op Ω)] (pδ : 0 < δ) : ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (α β : ι → Op Ω) (z : κ → K) (a b : κ → ι → K),
    IsKnot (emb K (Op Ω)).toRingHom δ (ev s) (od <| α ·) (od <| β ·) fun k i => ev (z k) * od (a k i) - od (b k i) := by
  obtain ⟨θ, pθ, knot⟩ := Blur.ModuleRanks.Fixed.exists_knot_of_pads («K» := K) (F := Op Ω) (v := 3⁻¹) pδ (by simp) two_pos
  obtain ⟨ε, pε, lt⟩ := exists_between (show 0 < min (min (θ / 4) 2⁻¹) (δ / 2) by positivity)
  simp only [lt_min_iff] at lt
  obtain ⟨lt, _⟩ := lt
  obtain ⟨A, mem, κ, pκ, lo, hi⟩ := exists_hulls 𝓢 w bounded s (inv_pos.2 pε) pε
  have copy (Λ) : excess K Λ (od '' (A : Set (Op Ω))) ∅ = excess K Λ (A : Set (Op Ω)) ∅ := by
    obtain ⟨g, e⟩ := Variety.exists_move_on TestsBoundedBy.odd A.countable_toSet
    rw [← Variety.excess_copy g (A : Set (Op Ω)), Set.image_empty]; exact congrArg (excess K Λ · ∅) (Set.image_congr e)
  have sub : od '' (A : Set (Op Ω)) ⊆ tens {1, s} A := fun _ m => ⟨_, ⟨1, .inl rfl, map_one _⟩, _, m, one_mul _⟩
  rw [← copy] at lo; rw [inv_mul_lt_iff₀ pε] at hi
  have few : excess K (ε⁻¹ * κ) (tens {1, s} A) ∅ < 2 * ε := by nlinarith [lt.2]
  have less := (Variety.excess_mono le_rfl sub subset_rfl).trans_lt few
  have more := lo.trans_le (Variety.excess_le_mul (c := ε⁻¹) ((one_le_inv₀ pε).2 (by linarith [lt.2])))
  rw [lt_inv_mul_iff₀ pε, mul_comm κ] at more
  have near := Bridge.excess_le_of_hulls (θ := ε * (2 * ε)) sub (Variety.finite_tens (by simp) A.finite_toSet) pκ (inv_pos.2 pε) (by linarith) few
  rw [inv_mul_cancel_left₀ pε.ne'] at near
  have cancel : ε⁻¹ * κ * (2 * ε) = κ * 2 := by field_simp
  have half : 1 ≤ κ * 2 := by
    have one := (copy 1).trans (Volume.tail_one mem)
    obtain l | l := le_total (ε⁻¹ * κ) 1
    · linarith [(Variety.excess_mono l subset_rfl subset_rfl).trans_lt less, lt.2]
    grw [← one, Variety.excess_le_mul l, one_mul, less, cancel]
  have up := Nat.le_ceil κ
  obtain ⟨d, mem, z, ab⟩ := knot s A A ⌈κ⌉₊ (Nat.ceil_pos.2 pκ) A.finite_toSet A.finite_toSet
    (((Variety.excess_mono up (Set.mul_subset_mul_right (Set.image_mono (Set.subset_insert ..))) subset_rfl).trans near).trans_lt (by linarith [lt.1]))
    ((Blur.True.Close.of_excess (by positivity) less).weaken (by linarith [lt.1]) (by linarith))
    (le_trans (by linarith [lt.1]) (lo.le.trans (Variety.excess_mono (by linarith [Nat.ceil_lt_add_one pκ.le]) subset_rfl subset_rfl)))
  choose α _ eα using fun i => (mem i).1
  choose β _ eβ using fun i => (mem i).2
  choose z ez using z
  choose a ea using fun k i => (ab k i).1
  choose b eb using fun k i => (ab k i).2
  exact ⟨_, _, d.fintype, d.points, α, β, z, a, b, by simpa only [eα, eβ, ez, ea, eb] using isKnot_of d.small d.large⟩

end

theorem exists_shtuka_knot {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) (s : Op (Sht (matrices L) n)) {δ : ℝ} (pδ : 0 < δ) :
    ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ) (α β : ι → Op (Sht (matrices L) n)) (z : κ → Sht.Ground L n) (a b : κ → ι → Sht.Ground L n),
      IsKnot (emb (Sht.Ground L n) _).toRingHom δ (ev s) (od <| α ·) (od <| β ·) fun k i => ev (z k) * od (a k i) - od (b k i) :=
  have r := (Blur.Periods.total 𝓖).isRuler fun _ => Classical.arbitrary _
  exists_absolute r.nonempty_stable.some r.systems (fun X o => by
    convert (Blur.Periods.total 𝓖).bounded_emb (j := ()) (X := X) o
    rw [← X.sys_source]; exact (sysMap_sys (.id _) ..).symm) s pδ

end FormsAsCovers.Summit.Robustness.Second.Stencils
