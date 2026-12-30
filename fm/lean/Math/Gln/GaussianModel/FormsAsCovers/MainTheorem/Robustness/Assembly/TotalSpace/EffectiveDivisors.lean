import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.ThetaHalves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SurfaceModel

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Whole
open Grand Grand.Limit FormsAsCovers.Graph Filter Topology Set Counted Far.Halves
open scoped Grand.Volume

section
open Summit.Line
variable {P : Type} [Divisors P] {u : P × ℝ → ℝ} (c : IsConvex u)
include c

theorem convex_zero : IsConvex fun p => u (p, 0) := Divisors.limit_mem fun ε z => by
  obtain ⟨ι, _, _, A, s, cv, net⟩ := exists_net c ε z
  exact ⟨_, Finset.sup'_mem _ (fun _ a _ => Divisors.sup_mem a) .univ Finset.univ_nonempty A fun i _ => cv i, fun p => by
    simpa [Line.majorant_eq, abs_sub_comm] using net.abs_le (p, 0)⟩

theorem exists_slope : ∃ M ≥ 0, ∀ x, u x ≤ u (x.1, 0) + M * |x.2| := by
  obtain ⟨M, l⟩ := Divisors.exists_le c
  refine ⟨|M|, abs_nonneg _, fun (p, t) => le_of_forall_pos_le_add fun δ pos => ?_⟩
  obtain ⟨ε, z, small⟩ := exists_pos_mul_lt pos (2 * (majorant p + |t|))
  obtain ⟨ι, _, _, A, s, -, net⟩ := exists_net c ε z
  obtain ⟨i, ge⟩ := net.ge (p, t)
  have slope : s i * t - (M + ε) * |t| ≤ 0 := nonpos_of_bounded (c := (M + ε) * majorant p - A i p) fun υ h => by
    have a := net.le i (p, t * υ); have b := le_of_abs_le (l (p, t * υ))
    simp only [Line.majorant_eq, abs_mul, abs_of_nonneg h] at a b; linarith
  have le := net.le i (p, 0)
  simp only [Line.majorant_eq, abs_zero] at le ge ⊢
  linarith [mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg t)]

end

open GaussianFoundations.Laurent QuaternionForms Variety MulOpposite in
theorem _root_.FormsAsCovers.Summit.Variables.injective {K F E : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] (𝒮 : Variables K F E) : Function.Injective 𝒮.x := by
  classical
  intro a b e; by_contra ne
  have one : Rk (Fᵐᵒᵖ ∙ 𝒮.x b) (ideal F (0 : 𝒮.G)) ≤ 1 := (Rk.mono (LinearMap.span_singleton_eq_range ..).le bot_le).trans
    (le_self_add.trans ((Rk.range_add_ker _).trans_le (by rw [← Rk.congr (opLinearEquiv Fᵐᵒᵖ (M := F))]; simp)))
  exact absurd (le_trans (a := 2) (by simpa [ne, e, image_insert_eq] using 𝒮.adjoins.free {a, b} 1 0) one) (by simp)

variable {P : Type} {d e : ℕ} [Meets d P] {W : Counted P} (B : W.Base e)

theorem eventually_exceeds {V : Submodule ℚ B.source.E} [Module.Finite ℚ V] : ∀ᶠ A in W.aligned, ∀ {Δ : Val V → ℝ} {E}, IsPolytope Δ → 0 ≤ Δ →
    0 < Volume.vol B.source.numbers (fun G => Δ (G.comp V.subtype.toAddMonoidHom)) → IsConvex E → IsLimit B.val E →
      ∃ x > (0 : ℝ), A.model.Effective (x • (fun p => Δ ((B.val p).comp V.subtype.toAddMonoidHom)) - E) := by
  obtain ⟨s, span⟩ := Module.Finite.iff_fg.1 ‹_›
  obtain ⟨A₀, -, mem⟩ := exists_atlas (W := B.counted) (Q := fun _ => True) univ_mem fun _ => s
  have le : V ≤ (A₀.piece 0).V := span.ge.trans (Submodule.span_le.2 (mem 0))
  refine (A₀.eventually_maps (W' := W) B.hom).mono fun A maps Δ E q nonneg pos c lim => ?_
  obtain ⟨M, M0, top⟩ : ∃ M > (0 : ℚ), (M : ℝ) • E ≤ majorant := by
    obtain ⟨M, l⟩ := Divisors.exists_le c
    obtain ⟨x, z, lt⟩ := exists_pos_rat_lt (x := (|M| + 1)⁻¹) (by positivity)
    exact ⟨x, z, fun p => by
      have := majorant_pos p
      change x * E p ≤ _; grw [le_of_abs_le (l p), (le_abs_self M).trans (lt_add_one _).le, lt, inv_mul_cancel_left₀ (by positivity)]⟩
  let B' : W.Base e := { B with
    size := B.size ⊔ (M : ℝ) • E, convex := Divisors.sup_mem B.convex (Divisors.smul_mem (by positivity) c), nonneg := le_sup_of_le_left B.nonneg, le := sup_le B.le top
    limit ε z := by
      obtain ⟨⟨_, a, h⟩, _, b, k⟩ := And.intro (B.limit ε z) (lim (ε / M) (by positivity))
      refine ⟨_, a.sup (b.ratCast_smul M0.le), fun p => (abs_max_sub_max_le_max ..).trans (max_le (h p) ?_)⟩
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      grw [k p, abs_of_pos (by positivity)]; exact le_of_eq (by field_simp)
    bound ψ := let ⟨K, l⟩ := B.bound ψ; ⟨|K|, fun p => (l p).trans (mul_le_mul (le_abs_self K) (le_max_left ..) (B.nonneg p) (abs_nonneg K))⟩ }
  let A' : B'.counted.Atlas := ⟨A₀.piece, A₀.mono, A₀.base, fun ψ ε z => (A₀.dense ψ ε z).imp fun _ => .imp fun χ => .imp_right fun l p =>
    B.cases (Q := fun p => |B.val p χ - B.val p ψ| ≤ ε * weak p) p.1 l fun p h => by simpa [Base.val_zero h] using (mul_pos z (weak_pos p)).le⟩
  have f := Atlas.hom (A := A') (B := A) (f := B.hom) (fun k => ⟨(maps k).1, (maps k).2⟩) B'.isPull (fun ψ => (Base.descends_unit (B := B') ψ).pull_eq.symm)
    ⟨1, one_pos, fun p => B'.cases p (fun q => by rw [Base.pull_val, one_mul]; rfl) fun p h => by simpa [Base.pull_zero h] using (weak_pos p).le⟩
  have r := q.comp (Submodule.inclusion le).toAddMonoidHom
  have big : A'.model.IsBig _ := ⟨A'.model.isConvex (n := 0) r, fun _ => nonneg _, pos.trans_eq <| .symm <|
    (A'.model.vol_eq (n := 0) r).symm.trans (((A₀.piece 0).chart.vol_eq r).trans ((congrArg (Volume.vol · _) (A₀.piece 0).numbers).trans (Powers.Vol.vol_comap _ _ r)))⟩
  obtain ⟨C, C0, h⟩ := Far.Halves.exists_effective Divisors.majorant_mem big
  refine ⟨C * (M : ℝ)⁻¹, by positivity, ((h (M : ℝ)⁻¹ (by positivity)).pull f).mono fun p => ?_⟩
  have a : B'.pull majorant = B'.size := Base.descends_size.pull_eq
  have b := Base.pull_toric (B := B') (q.comp V.subtype.toAddMonoidHom).toric
  have l : E p ≤ (M : ℝ)⁻¹ * B'.size p := (le_inv_mul_iff₀ (by positivity)).2 (le_max_right ..)
  simp only [map_sub, map_smul, a]; erw [b]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith!

variable {B} in
theorem isLimit_of_mem {A : W.Atlas} {o} (onto : ∀ ψ : W.E, ψ o = 0 → ψ ∈ range B.hom.exp) {E} (m : E ∈ (rest A.places o).line.cone) : IsLimit B.val fun p => E (p, 0) := fun ε z => by
  obtain ⟨Q, near, has⟩ := m
  obtain ⟨k, l⟩ := (near.3 ε z).exists
  obtain ⟨s, ne, eq⟩ := near.2 k
  have (ψ : s) : ∃ φ, B.hom.exp φ = (show (A.piece k).V × ℚ from ψ.1).1 := by
    obtain ⟨⟨ψ, t⟩, m⟩ := ψ
    obtain ⟨_, v, q, ⟨χ, zero, -, rfl⟩, e, val⟩ := (has k).is (ψ := (ψ, t)) fun G => by rw [eq]; exact Finset.le_sup' G m
    obtain ⟨p⟩ := Divisors.nonempty P
    obtain rfl : t = q := by
      have a : W.val p ψ + t * (0 : ℝ) = v p + q * 0 := congrFun val (p, 0); have b : W.val p ψ + t * (1 : ℝ) = v p + q * 1 := congrFun val (p, 1)
      exact Rat.cast_injective (α := ℝ) (by linarith)
    have := ((A.piece k).x ψ).symm.trans (GaussianFoundations.Laurent.OpHom.injective _ (((Line.rational W.K W.F ℚ).x.val_isUnit t).mul_left_cancel e))
    exact onto _ (W.scalars.injective this ▸ zero)
  choose φ e using this
  refine ⟨fun G => s.attach.sup' ne.attach (G <| φ ·), .fun_finsetSup' _ fun _ _ => by fun_prop, fun p => ?_⟩
  have val (ψ : s) : B.val p (φ ψ) = A.model.line.val k (p, 0) ψ := (congrArg (W.val p) (e ψ)).trans (show _ = _ + _ * (0 : ℝ) by rw [mul_zero, add_zero]; rfl)
  convert l (p, 0) using 1
  · rw [abs_sub_comm, eq]; congr 2
    exact eq_of_forall_ge_iff fun _ => by simp only [Finset.sup'_le_iff, val, Finset.mem_attach, true_imp_iff, Subtype.forall]
  simp

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}

theorem box_line {P : Type} [Divisors P] {X : Summit.Model P d} (F : Diagonal.True.Fibred 𝓖 X Unit) (p) : F.line.Z p = F.Z p.1 + max p.2 0 := by
  change ∑ i, max (X.lineVal F.stage p (F.exp.prodMap (.id ℚ) (Fin.cons (α := fun _ => F.V × ℚ) (0, 1) (fun i => (F.box i, 0)) i))) 0 = _
  simp [Fin.sum_univ_succ, Diagonal.Fibration.Z, add_comm]

theorem effective_line {P : Type} [Divisors P] {X : Summit.Model P d} (F : Diagonal.True.Fibred 𝓖 X Unit) {E} (c : IsConvex E)
    (h : ∃ x > (0 : ℝ), X.Effective (x • F.Z - fun p => E (p, 0))) : ∃ x ≥ (0 : ℝ), X.line.Effective (x • F.line.Z - E) := by
  obtain ⟨⟨x, z, h⟩, M, M0, l⟩ := And.intro h (exists_slope c)
  refine ⟨x + 2 * M, by positivity, ((h.pull X.toLine).add (.of_convex (Line.isConvex_snd M))).mono fun p => ?_⟩
  have a : 0 ≤ F.Z p.1 := F.Z_nonneg _
  have b : |p.2| = 2 * max p.2 0 - p.2 := by grind
  change x * F.Z p.1 - E (p.1, 0) + M * p.2 ≤ (x + 2 * M) * F.line.Z p - E p
  rw [box_line]; linarith [b ▸ l p, mul_nonneg M0 a, mul_nonneg z.le (le_max_right p.2 0)]

end FormsAsCovers.Summit.Robustness.Whole
