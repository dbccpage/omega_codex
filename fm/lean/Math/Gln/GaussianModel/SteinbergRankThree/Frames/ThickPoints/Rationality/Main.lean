import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rationality.ApproximateMaximisers
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.PlateauDecomposition
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ι : Type} [Finite ι]
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {v : S.Var} {E : Profile G} {s : Finset Φ} {U : Set Site} {ε τ : ℝ}

namespace Symmetries.HasApproximations
variable {R : v.Symmetries Φ} (h : R.HasApproximations) {A : Ω.Sub Unit}
include h

theorem exists_sum (z : E ≠ 0) (e : ∀ φ ∈ s, S.IsCell ((R.scaling φ).app E)) (a : R.field A) (c : U.Countable) (o : On U A) (p : 0 < ε) :
    ∃ (n : ℕ) (b : Fin n → ℝ) (B : Fin n → Ω.Sub Unit), (∀ i, 0 ≤ b i) ∧ (∀ i, R.field (B i)) ∧ ∀ φ ∈ s, ∀ Y, v.field Y → On U Y →
      |v.acts ((R.scaling φ).app E) Y (R.act φ A) - ∑ i, b i * exc Y (R.act φ (B i))| ≤ ε := by
  have pos := Divisor.area_pos.2 z
  obtain ⟨n, ψ, g, t, q, l⟩ := exists_tiling E (p := fun _ ψ => R.Imitated s ψ (ε / 2) A ∧ ∀ φ ∈ s, S.IsCell ((R.scaling φ).app ψ))
    (fun _ t q => (h s a t q _ (half_pos p)).and <| s.eventually_all.2 fun φ _ => (R.scaling φ).tendsto_app_plateau.eventually <|
      ((plateau_support S.nhd_mem).and plateau_ne_zero).mono fun _ k => ⟨k.1, k.2⟩) (mul_pos pos (half_pos p))
  choose B m b b0 k using fun i => (q i).1 U c o
  refine ⟨n, fun i => (ψ i).area / E.area * b i, fun i => v.act (g i) (B i), fun i => mul_nonneg (div_nonneg (ψ i).area_nonneg pos.le) (b0 i),
    fun i => (R.translate (g i)).elim fun φ f => (congrArg _ (f.2 (m i))).mp (R.act.mem φ (m i)), fun φ f Y y u => ?_⟩
  have w := (t.app (R.scaling φ)).abs_acts (e φ f) (fun i => (q i).2 φ f) y (R.field_le (R.act.mem φ a))
  replace k (i) := k i φ f _ ((v.act ((R.scaling φ).aut (g i))⁻¹).on y u)
  have r (i) : exc Y (R.act φ (v.act (g i) (B i))) = exc (v.act ((R.scaling φ).aut (g i))⁻¹ Y) (R.act φ (B i)) := by
    rw [R.act_act _ _ (m i)]
    nth_rw 1 [← v.act.apply_inv_apply ((R.scaling φ).aut (g i)) y]
    exact (v.act _).exc_apply_apply (v.act.mem _ y) (R.field_le (R.act.mem φ (m i)))
  simp only [Scaling.area_app, mul_assoc, ← Finset.mul_sum, ← mul_sub, abs_mul, abs_sq] at w
  replace w := (le_of_mul_le_mul_left w (pow_pos (R.scale_pos φ) 2)).trans
    (mul_le_of_le_one_right (sub_nonneg.2 t.sum_le) ((excess_le_rk₂ ..).trans (by simp)))
  have u := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (s := .univ) fun i _ =>
    (abs_mul (ψ i).area _).trans_le (mul_le_mul (abs_of_nonneg (ψ i).area_nonneg).le (k i) (abs_nonneg _) (ψ i).area_nonneg))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at u
  simp only [r, div_mul_eq_mul_div, mul_assoc, ← Finset.sum_div]
  rw [sub_div' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀ pos, mul_comm]
  exact ((abs_sub_le ..).trans (add_le_add w u)).trans (by nlinarith [t.sum_le])

theorem exists_near (z : E ≠ 0) (e : ∀ φ ∈ s, S.IsCell ((R.scaling φ).app E)) (a : R.field A) (τ) (p : 0 < ε) :
    ∃ Z, R.field Z ∧ ∀ φ ∈ s, dist (R.act φ Z) (v.shade ((R.scaling φ).app E) τ (R.act φ A)) ≤ ε := by
  have a' (φ) := R.field_le (R.act.mem φ a)
  have q : 0 < ε / 3 := by positivity
  obtain ⟨σ, d, l⟩ := ((s.eventually_all.2 fun φ f => v.eventually_dist_shade (e φ f) (a' φ) τ q).and self_mem_nhdsWithin).exists
  obtain ⟨U, c, o⟩ := exists_on A
  obtain ⟨n, b, B, b0, m, k⟩ := h.exists_sum z e a c o (half_pos (mul_pos (sub_pos.2 l) q))
  obtain ⟨Z, r, u, x⟩ := IsEnergyMinimisingPair.exists_max_mix b0 m U σ
  refine ⟨Z, r, fun φ f => (d φ f _ ?_).trans (by linarith)⟩
  have y := v.on_shade (e φ f) (a' φ) ((R.act φ).on a o) σ
  unfold shortfall
  linarith [x (R.act φ) _ y, (abs_le.1 (k φ f _ (v.field_shade (e φ f) (a' φ) σ) y)).1,
    (abs_le.1 (k φ f _ (R.field_le (R.act.mem φ r)) ((R.act φ).on r u))).2]

theorem shade_unit (e : S.IsCell E) (a : R.field A) (τ) : R.field (v.shade E τ A) ∧
    ∀ φ, S.IsCell ((R.scaling φ).app E) → R.act φ (v.shade E τ A) = v.shade ((R.scaling φ).app E) τ (R.act φ A) := by
  classical
  have one : (R.scaling 1).app E = E := (R.scaling 1).app_bijective.1 (by rw [← R.app_mul, one_mul])
  have k (φ) (f : S.IsCell ((R.scaling φ).app E)) {ε} (p : 0 < ε) :
      ∃ Z, R.field Z ∧ dist (v.shade E τ A) Z ≤ ε ∧ dist (R.act φ Z) (v.shade ((R.scaling φ).app E) τ (R.act φ A)) ≤ ε :=
    (h.exists_near (s := {1, φ}) e.ne_zero (by simp [one, e, f]) a τ p).imp fun Z ⟨z, d⟩ =>
      ⟨z, by simpa only [one, R.act.one_apply z, R.act.one_apply a, dist_comm] using d 1 (by simp), d φ (by simp)⟩
  have m : R.field (v.shade E τ A) := (R.field.closed Unit).closure_subset <| Metric.mem_closure_iff.2 fun ε p =>
    (k 1 (by rwa [one]) (half_pos p)).imp fun _ z => ⟨z.1, z.2.1.trans_lt (half_lt_self p)⟩
  refine ⟨m, fun φ f => eq_of_forall_dist_le fun ε p => ?_⟩
  obtain ⟨Z, z, d, d'⟩ := k φ f (half_pos p)
  exact (dist_triangle ..).trans ((add_le_add (((R.act φ).dist_eq m z).trans_le d) d').trans (add_halves ε).le)

theorem shade_spec {A : Ω.Sub ι} (e : S.IsCell E) (a : R.field A) (t : τ ∈ Set.Ico 0 1) : R.field (v.shade E τ A) ∧
    ∀ φ, S.IsCell ((R.scaling φ).app E) → R.act φ (v.shade E τ A) = v.shade ((R.scaling φ).app E) τ (R.act φ A) := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · have k (X Y : Ω.Sub ι) : X = Y := SetLike.ext fun x => by simp [Subsingleton.elim x 0]
    exact ⟨(congrArg _ (k A _)).mp a, fun _ _ => k ..⟩
  obtain ⟨U, u, o⟩ := exists_on A
  obtain ⟨Θ, p, c, n⟩ := R.rich.ample.exists_packing ι u
  have a' := R.field_le a
  have r : R.field Θ := R.le c
  have y := v.on_shade e a' o τ
  have k := h.shade_unit e (Class.pack _ r a) τ
  rw [v.shade_pack e a' p (R.const_le c) ⟨U, o, n⟩ t] at k
  have m : R.field (v.shade E τ A) := R.field.copious.of_inf_pow (Indep.base ⟨U, y, n⟩) p.base_ne_bot
    (p.packs.unpack_pack _ ▸ Class.unpack _ r k.1)
  refine ⟨m, fun φ f => ?_⟩
  have w {X} (x : R.field X) : R.act φ (pack Θ X) = pack (R.act φ Θ) (R.act φ X) := by simp (disch := in_class) [pack]
  have p' : IsPacking (R.act φ Θ) := by
    obtain ⟨Θ, rfl⟩ := R.field.exists_incl r
    exact (SubField.isPacking_of_emb R.field.incl p).hom (R.act φ).toSitedFieldEmbedding.toHom
  have b := R.field_le (R.act.mem φ a)
  have o' := (R.act φ).on a o
  have i {X : Ω.Sub ι} (x : On U X) : Indep X (R.act φ Θ) := ⟨U, x, (R.act φ).on r n⟩
  replace k := k.2 φ f
  rw [w m, w a, v.shade_pack f b p' (R.const_le (R.act_const φ c)) (i o') t, ← dist_eq_zero,
    p'.dist_pack (i ((R.act φ).on m y)) (i (v.on_shade f b o' τ))] at k
  simpa [Nat.card_pos.ne'] using k

theorem thickPoints : R.ThickPointsRational where
  mem s z t a := (h.shade_spec ⟨s, z⟩ a ⟨t.1.le, t.2⟩).1
  act φ s s' z t a := (h.shade_spec ⟨s, z⟩ a ⟨t.1.le, t.2⟩).2 φ ⟨s', R.app_ne_zero φ z⟩

end Symmetries.HasApproximations

theorem Setting.thickPoints_of_imitations (R : v.Setting Φ) (h : R.HasApproximations) : R.ThickPointsRational := Symmetries.HasApproximations.thickPoints h

end SteinbergRankThree.Surface.Var
