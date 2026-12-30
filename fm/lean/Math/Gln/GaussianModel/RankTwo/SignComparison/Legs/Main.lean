import Gln.GaussianModel.RankTwo.SignComparison.Legs.FarField
import Gln.GaussianModel.RankTwo.SignComparison.NearClasses.Defs
import Gln.GaussianModel.RankTwo.Arithmetic.Assembly.BaseFields
import Gln.GaussianModel.RankTwo.Descent.FarNearClasses

noncomputable section
namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Descent Arithmetic ArithmeticSynthesis Filter Topology
open scoped RealInnerProductSpace

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {W : AllFields τ L}
  {Y : Coordinate W} {R : S.Realises Y} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.HasMembers Y] {𝔈 : Algebraic R Θ}

theorem Algebraic.HasFar.hasVisits {φ a ν m} (far : 𝔈.HasFar Q φ a ν m) (near : HasNear R Q φ) (one : ∫ Λ, φ Λ ^ 2 = 1) (quadrics : HasQuadrics R)
    (same : ∀ p, Θ.primes.div p = W.primes.div p) : 𝔈.HasVisits φ a ν m := fun ε p T freq two s typ _ ξs main close => by
  obtain ⟨s₁, typ₁, far⟩ := far
  obtain ⟨d, ⟨deep, slow⟩, far⟩ := far _ tendsto_natCast_atTop_atTop
  obtain ⟨s₂, typ₂, u, usual, near⟩ := near.deep (t := (· / 2)) ⟨deep, fun ε p => by simpa only [div_mul_comm, mul_comm ε] using slow _ (half_pos p)⟩
  obtain ⟨𝒰, big, turn, cls, c, paths⟩ := Legs.exists_paths same Q freq (inter_mem (inter_mem typ (inter_mem typ₁ typ₂)) (quadrics.and (typical_hasUnit Q same))) main close
  obtain ⟨E, incl, j, range, comm, value⟩ := Legs.exists_field Q deep 𝔈 big
  let F : FarField R Θ fun n => √(d n) := ⟨E, LogLeg, 𝒰, (⌊·.1⌋₊), id, tendsto_nat_floor_atTop.comp (tendsto_remote.1 (tendsto_id'.2 big)), turn, _, incl, comm,
    fun Z _ m h => (SitedFieldEmbedding.range_apply _).1 (range.ge (subset_closure ⟨Z, 1, ‹_›, fun i => ⟨trivial, (m i).2⟩, h 1 one_pos, rfl⟩))⟩
  obtain ⟨D, norm, le, out⟩ := far F (.mono (big (tendsto_comap.eventually (eventually_ge_atTop 0))) fun σ p => ⟨Nat.floor_le p, (Nat.lt_floor_add_one σ.1).le.trans (by simp [F])⟩) cls j value
  refine ⟨j.prim.toContinuousLinearMap.adjoint D, ?_⟩
  simp only [ContinuousLinearMap.adjoint_inner_right]
  refine ⟨le, fun ξ m => ?_⟩
  obtain ⟨P, rfl, t, ⟨⟨m, m₁, m₂⟩, ⟨f, good⟩, _, unit⟩, random, mem, sound⟩ := paths ξ m
  have n := F.tendsto.comp t
  obtain ⟨_, _, _, _, r, -⟩ := Remote.Reductions.out P.𝒰 P.v
    ((sound.and ((deep.comp n).eventually_gt_atTop 0)).mono fun _ h => ⟨h.1.regular, mul_pos h.2 h.1.unit_pos⟩) (.inl rfl)
  have B := chosen P good
  obtain ⟨A, -⟩ := exists_residue same B sound (deep.comp n) r
  obtain ⟨η', h⟩ := near P B _ A m₂ n <| (random (fun σ => {x | (⌊σ.1⌋₊, x) ∉ u}) fun ξ => ENNReal.tendsto_nhds_zero.2 fun δ p => by
    refine tendsto_comap.eventually (p := fun σ : ℝ => window Θ.primes 1 (σ - ξ) {x | (⌊σ⌋₊, x) ∉ u} ≤ δ) ?_
    filter_upwards [tendsto_nat_floor_atTop.eventually (usual δ p), eventually_ge_atTop 0, eventually_ge_atTop (2 * ξ)] with σ h p l
    exact h _ (by linarith [Nat.floor_le p])).mono fun _ => of_not_not
  obtain ⟨σ, eq⟩ := exists_partialFieldEmb (A.red.after (FieldUltraproduct.reindex (fun _ => L) t)) fun _ _ _ _ f _ => random.keeps deep sound t A f
  let e : E.Hom A.toCoeff := ⟨σ.after incl fun _ _ X => range.le (incl.range_self X), SitedFieldEmbedding.ext fun _ _ X => (eq _).trans (red_f A F t rfl X)⟩
  have red (ι : Type) [Finite ι] (X) (Z : LogLeg → L.Sub ι) [HasLim Z] (h : incl X = ulim 𝒰 Z) : e.emb X = A.red (ulim P.𝒰 fun i => Z (P.σ i)) :=
    (congrArg (σ ·) h).trans (by rw [eq, Point.after_apply, FieldUltraproduct.reindex_ultralimit])
  obtain ⟨l, close, lim⟩ := (isCompact_closedBall (-2 : ℝ) (ε ^ 2)).ultrafilter_le_nhds' (P.𝒰.map fun i => a (P.p i))
    (mem.mono fun i m => by simpa [dist_eq_norm] using two _ m)
  have half := out P B P.σ A e l η' m₁ t rfl red lim h
  obtain ⟨e₀, ev⟩ := 𝔈.exists_evaluates unit B 1
  obtain ⟨η, shallow, k⟩ := IsNear.reduce (x := B.shallow.coeff.id.spec) A.spec h
  refine ⟨⟨P, m, random.isFine same, B, e₀, ev, η, shallow⟩, rfl, mem, fun X => ?_⟩
  have d := dist_le_of_inner (y := -e.prim D) ((sq_le_one_iff₀ (norm_nonneg _)).1 (h.norm_le.trans_eq one)) (by simpa) p.le <| by
    have := (Real.le_norm_self _).trans (mem_closedBall_iff_norm.1 close)
    rw [inner_neg_right, real_inner_comm, half]; simp at this; linarith
  change |⟪e₀.prim X, η⟫ + ⟪j.prim X, D⟫| ≤ _
  rw [← k _ (e.comp j) e₀ (spec_ext fun _ _ X => ?_), ← e.prim.inner_map_map, ← Coeff.Hom.prim_comp, ← inner_add_right]
  · grw [abs_real_inner_le_norm, LinearIsometry.norm_map, ← sub_neg_eq_add, ← dist_eq_norm, d, mul_comm]
  have := (𝔈.isFunction_fn (SubField.incl _ X)).hasLim (fun σ => σ) fun _ => 1
  exact (congrArg (A.spec.point ·) (red _ _ _ (value X))).trans (((A.spec_red _).trans (P.limit.point_ultralimit₂ _)).trans (ev X).symm)

end RankTwoForms.Same
