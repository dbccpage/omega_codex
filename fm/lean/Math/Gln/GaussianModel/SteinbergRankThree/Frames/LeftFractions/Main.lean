import Gln.GaussianModel.SteinbergRankThree.Frames.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Images
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Entropy.Main
import Gln.GaussianModel.SteinbergRankThree.Generation.Uniformity.BoundedFunctions
import Gln.GaussianModel.MaassForms.Variety.Hull.Map

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real

variable {Ω : Lin} [Tensor Ω]

theorem Fractions.exc_le_of_nearIso {k : SubField Ω} {δ : ℝ} {N A K : Ω.Sub Unit} (h : NearIso k δ N (fun _ : Unit => A) ⊤ fun _ => K) (l : A ≤ N) :
    exc N A ≤ (exc ⊤ K + δ) * rk N := by
  obtain ⟨S, c, n, a, k⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on K)))
  obtain ⟨Q, Q', Θ, -, -, -, o, o', z, -, iso, d⟩ := h S c
  have e : rk Q' = rk N * rk Q := by simpa [(On.indep_compl n o).rk_inf, eq_comm] using iso.rk_sub
  replace d := (abs_le.1 ((abs_rk_sub_le ..).trans (d ()))).1
  rw [iso.rk_relImage, inf_eq_left.2 (inf_le_inf_right Q l), excess_bot₂, rk_bot, (On.indep_compl n o).rk_inf, (On.indep_compl a o).rk_inf,
    (On.indep_compl k o').rk_inf, e] at d
  rw [excess_of_ge₂ l, show exc ⊤ K = 1 - rk K by simp [excess_of_ge₂]]
  exact le_of_mul_le_mul_right (by linarith) ((rk_nonneg Q).lt_of_ne' (mt rk_eq_zero.1 z))

variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {Φ : Type} [Group Φ] [TopologicalSpace Φ]

namespace Fractions

theorem const_le_bounded (R : v.Symmetries Φ) : R.const.toClass ≤ R.boundedClass := fun _ _ _ c =>
  ⟨R.le c, fun φ => ⟨0, fun s T m o => by simp [v.deficit_const m (R.const_le (R.act_const _ c)) ((R.act _).toPPoint.on (R.le c) o)]⟩⟩

theorem bounded_perm {R : v.Symmetries Φ} {ι : Type} [Finite ι] {A : Ω.Sub ι} (a : R.Bounded A) (g) : R.Bounded (perm g A) :=
  ⟨R.field.perm_mem g a.mem, fun φ => (a.deficit φ).imp fun C h s T m o => by
    rw [(R.act _).map_perm g a.mem, ← v.deficit_move g⁻¹, perm_inv_perm]
    exact h s _ (v.move_mem m _) (by simpa [Equiv.image_compl] using On.image o g⁻¹)⟩

theorem noEntropy_rational (R : v.Setting Φ) {A : Ω.Sub Unit} (a : R.field A) : NoEntropy R.const A := by
  have same {N A} (n : R.field N) (a : R.field A) (m : ℕ) {Λ} (p : 0 ≤ Λ) : (sys N A ^ m).hull v.const Λ = (sys N A ^ m).hull R.const Λ := by
    obtain ⟨n, a, -⟩ := of_sys_pow (fun g _ => R.field.perm_mem g) n a (sys N A ^ m).sys_source
    rw [Sys.hull, R.rawHull_eq R.values n a p, Sys.hull]
  have h := v.noEntropy (R.field_le a)
  exact ⟨fun p => (h.direct p).congr fun m => by rw [same (Class.top _) a m (by positivity)],
    fun p => (h.opposite p).congr fun m => same a (Class.bot _) m (by positivity)⟩

theorem keepsHulls (R : v.Setting Φ) (φ : Φ) : KeepsHulls R.const v.const (R.act φ) := by
  refine ⟨fun _ _ _ c => R.const_le (R.act_const φ c), fun a p => ?_⟩
  rw [R.rawHull_eq R.values (R.act.mem φ a) (Class.bot _) p, ← unnormalisedHull_emb (k' := R.const) (R.act φ) R.le (fun K => ?_) a (Class.bot _), PHom.map_bot]
  exact ⟨fun c => ⟨_, R.act_const φ⁻¹ c, R.act.apply_inv_apply φ (R.le c)⟩, fun ⟨_, c, e⟩ => e ▸ R.act_const φ c⟩

end Fractions

open Fractions in
theorem Surface.Var.Setting.hasFractions (R : v.Setting Φ) : R.HasFractions := by
  intro w ψ z small wide ε p
  have area := Divisor.area_pos.2 z
  have w0 : 0 < w := (mul_pos S.bound_pos (Divisor.peak_pos.2 z)).trans_le wide
  obtain ⟨x, x0, ex⟩ : ∃ x > 0, ψ.area = 2 * x * w ^ 2 := ⟨ψ.area / (2 * w ^ 2), by positivity, by field_simp⟩
  obtain ⟨δ, δ0, δx, δε⟩ : ∃ δ > 0, δ ≤ x ∧ δ ≤ ε * x / 2 := ⟨min x (ε * x / 2), by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨ι, _, B, b, h⟩ := R.generates w0 small wide δ δ0
  obtain ⟨E, (e : R.Bounded E), lt, into⟩ := exists_fraction (C := R.boundedClass) R.rich R.le R.swaps (fun g _ a => bounded_perm a g)
    (const_le_bounded _) (fun _ _ _ a => a.1) (fun _ => noEntropy_rational R) b x0 (half_pos p)
  refine ⟨E, e, fun s => ?_⟩
  obtain ⟨T, m, width, X, c, iso⟩ := h s
  have s0 := exp_pos s
  have f : S.Fits T (exp s • ψ) := ⟨v.subset m, (Divisor.tsupport_smul_subset ..).trans small, by
    rw [Divisor.peak_smul, max_eq_left s0.le, width, mul_left_comm]; gcongr⟩
  have n : 0 < rk T.space := T.rk_space ▸ mul_pos T.unit_pos (pow_pos T.width_pos 2)
  have rank : exc T.space (T.K v.pt (exp s • ψ)) = 2 * x * rk T.space := by
    rw [S.exc_K f, Divisor.area_smul, max_eq_left s0.le, T.rk_space, width, ex]; ring
  have big : x ≤ exc ⊤ (X.relImage (R.act (R.Fr s) B)) := by
    linarith [le_of_mul_le_mul_right (rank.ge.trans (exc_le_of_nearIso iso (by simp))) n]
  have first := into_of_nearIso (ε := ε / 4) v.rich iso () (by simp) le_top (x0.lt.trans_le big) (by
    rw [rank]; linarith [mul_le_mul_of_nonneg_right δε n.le])
  exact width ▸ has_of_into m f (Divisor.area_pos.1 (by rw [Divisor.area_smul]; positivity))
    (Sys.over_sys.2 ⟨Class.top _, R.field_le (R.act.mem _ e.mem), by simpa [excess_of_ge₂, (R.act _).rk_eq e.mem]⟩)
    fun η l => (first.trans (into _ _ v.rich (keepsHulls R _) X c big)).mono (by linarith)

end SteinbergRankThree
