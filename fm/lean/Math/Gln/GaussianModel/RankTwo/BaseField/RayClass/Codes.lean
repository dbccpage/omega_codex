import Gln.GaussianModel.RankTwo.BaseField.RayClass.FixedPointCount
import Gln.GaussianModel.MaassForms.TwoLegs.Square.InducedIdeleClasses

noncomputable section
namespace RayClassTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology
open Maass.Legs hiding Splits
variable {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z : Flow} {ι : Type} [Finite ι] (N : Cover Θ Z) {A : Y → L.Sub ι} (m : ∀ y, N.field (A y))

def group : Subgroup Z where
  carrier := {u | ∃ w, Y.pos w = Z.pos u ∧ ∀ y, N.act u (A y) = A (y * w)}
  one_mem' := ⟨1, by simp, fun y => by simp [N.act.one_apply, m]⟩
  mul_mem' := fun ⟨w, p, a⟩ ⟨w', q, b⟩ => ⟨w * w', by simp [p, q], fun y => by rw [N.act.mul_apply _ _ (m _), a, b, mul_assoc]⟩
  inv_mem' {u} := fun ⟨w, p, a⟩ => ⟨w⁻¹, by simp [p], fun y => by simpa [m, N.act.one_apply] using congrArg (N.act u⁻¹ ·) (a (y * w⁻¹)).symm⟩

theorem isClosed_group (c : Continuous A) : IsClosed (group N m : Set Z) := by
  convert isClosedMap_fst_of_compactSpace (⋂ y, {x : Z × Y.ker | N.act x.1 (A y) = A (y * (Y.real (Z.pos x.1) * x.2))})
    (isClosed_iInter fun y => isClosed_eq (N.act.continuous (m y)).fst' (by fun_prop))
  refine Set.ext fun u => ⟨fun ⟨w, p, a⟩ => ⟨(u, ⟨_, Y.pos_phase w⟩), by simpa [← p], rfl⟩, ?_⟩
  rintro ⟨x, h, rfl⟩
  exact ⟨_, by simp [Y.mem_ker.1 x.2.2], Set.mem_iInter.1 h⟩

theorem exists_hom (c : Continuous A) (sep : Faithful A) :
    ∃ f : group N m →ₜ* Y, ∀ u, Y.pos (f u) = Z.pos u ∧ ∀ y, N.act u (A y) = A (y * f u) := by
  choose f pos act using fun u : group N m => u.2
  let φ : group N m →* Y := .mk' f fun u v => inv_mul_eq_one.1 <| sep _ (by simp [pos]) fun y => by
    rw [← mul_assoc, ← mul_assoc, ← act, ← act, N.act.apply_apply _ _ (m _), ← Subgroup.coe_mul, act, inv_mul_cancel_right]
  refine ⟨⟨φ, continuous_of_continuousAt_one φ ?_⟩, fun u => ⟨pos u, act u⟩⟩
  rw [ContinuousAt, φ.map_one]
  have t := continuous_subtype_val.tendsto (1 : group N m)
  have p : Tendsto (Y.pos <| f ·) (𝓝 1) (𝓝 0) := by simpa [pos, Function.comp_def] using (Z.continuous_pos.tendsto 1).comp t
  have a y : Tendsto (fun u => A (y * f u)) (𝓝 1) (𝓝 (A y)) := by simpa [act, Function.comp_def] using (N.act.tendsto_one (m y)).comp t
  exact (Y.isCompact_preimage_pos (isCompact_closedBall 0 1)).tendsto_nhds_of_unique_mapClusterPt (p (Metric.closedBall_mem_nhds _ one_pos)) fun z _ m =>
    sep z (eq_of_nhds_neBot (ClusterPt.mono (m.continuousAt_comp Y.continuous_pos.continuousAt) p))
      fun y => eq_of_nhds_neBot (ClusterPt.mono (m.continuousAt_comp (c.comp (continuous_const_mul y)).continuousAt :) (a y))

variable [Sheaves L] [Places L] [HasCopies L] {θ : Classes Θ.primes Y} (h : θ.IsCode A)
include h

theorem group_spec : IsOpen (group N m : Set Z) ∧
    ∀ᶠ x in most Θ.primes, x ∈ θ.given → ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → u ∈ group N m := by
  obtain ⟨Ω, cl⟩ := exists_isClosure Θ
  obtain ⟨Z', i, ρ, θ', -, pos, -, act, given, -, -, code⟩ := CodeSymmetries.out θ (h.sum θ.isCode_theta)
  obtain ⟨lA, lΘ⟩ := sup_le_iff.1 (fieldOf_prod A fun z => Θ.A (Y.pos z)).ge
  have hi : (fieldOf fun z => (A z).prod (Θ.A (Y.pos z))) ≤ N.field := fieldOf_le.2 ⟨N.act.constants_le, fun z => prod_mem_iff.2 ⟨m z, N.le (Θ.mem _)⟩⟩
  generalize (fieldOf fun z => (A z).prod (Θ.A (Y.pos z))) = M at ρ act code lA lΘ hi
  have a z := lA (fieldOf_self A z)
  have t s : M (Θ.A s) := by simpa using lΘ (fieldOf_self _ (Y.real s))
  simp only [PHom.map_prod _ (a _) (t _), prod_eq_prod, forall_and] at act
  let U : Above Θ Z' := ⟨M, ρ, fieldOf_le.2 ⟨ρ.constants_le, t⟩, fun u s => by simpa [pos] using act.2 u (Y.real s)⟩
  have o : IsOpen (group N m : Set Z) := by
    let F : Above Θ .line := ⟨ρ.fixed, ρ.flow, U.le_fixed, fun u s => (U.act_theta _ s).trans (by simp)⟩
    obtain ⟨condA, condB⟩ := Interpolation.out F θ'.toLine fun κ _ B m =>
      (code _ B (ρ.fixed_le m)).of_pos (θ := θ') (θ' := θ'.toLine) rfl rfl fun z z' e => (ρ.apply_of_fixed z m).trans (e ▸ rfl)
    obtain ⟨Z₁, N₁, _, le⟩ := (FinitenessCriterion.out F.le (hasPackings Θ.constants_le) (rich F.act.constants_le).swaps condA condB).exists_cover cl
    have hi' : F.field ≤ N.field := ρ.fixed_le.trans hi
    choose z p e using fun u => Square.exists_act_eq F.le le ((N.act u).restrict hi') (fun _ _ _ => N.act.const u) (N.act_theta u)
    have same u w (k : Z₁.phase (z u) = Z₁.phase (z w)) : u * w⁻¹ ∈ group N m := by
      have eq {κ : Type} [Finite κ] {X : L.Sub κ} (f : F.field X) : N.act (u * w⁻¹) X = ρ (Z'.real (Z.pos u - Z.pos w)) X := by
        have f' := F.act.mem (Flow.line.real (Z.pos u - Z.pos w)) f
        have : N.act u X = N.act w (F.act (Flow.line.real (Z.pos u - Z.pos w)) X) := (e u f).symm.trans <| .trans (by
          rw [N₁.flow_eq F le f, N₁.act.apply_apply _ _ (le f), ← Z₁.real_mul_phase (z w), ← k, ← mul_assoc, Flow.ofLine_apply, ← Z₁.real_add, p,
            Flow.pos_real, sub_add_cancel, ← p, Z₁.real_mul_phase]) (e w f')
        rw [N.act.mul_apply _ _ (hi' f), this, N.act.apply_apply _ _ (hi' f'), mul_inv_cancel, N.act.one_apply (hi' f')]; rfl
      obtain ⟨g, h⟩ := ρ.action.conjugate (ρ (Z'.real (Z.pos u - Z.pos w))).toSitedFieldEmbedding.toPoint ((N.act (u * w⁻¹)).restrict hi).toSitedFieldEmbedding.toPoint
        fun _ _ X f => eq (ρ.fixed_action.le f)
      refine ⟨i (g * Z'.real (Z.pos u - Z.pos w)), by rw [pos]; simp [Z'.mem_ker.1 g.2, sub_eq_add_neg], fun y => ?_⟩
      rw [← act.1]; simpa [Acts.incl_action, a] using h (M.toLin (A y))
    have : Finite (Z ⧸ group N m) := .of_injective (fun c => (⟨_, Z₁.pos_phase (z c.out⁻¹)⟩ : Z₁.ker)) fun c d k => by
      rw [← c.out_eq', ← d.out_eq']; exact QuotientGroup.eq.2 (inv_inv d.out ▸ same _ _ (congrArg Subtype.val k))
    have := (group N m).finiteIndex_of_finite_quotient
    exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (isClosed_group N m h.uniformContinuous.continuous)
  obtain ⟨I, ε, e, test⟩ := Square.exists_finset_forall_le_imp_mem Z.isCompact_ker o (fun y g => dist (A y) (N.act g (A y)))
    (fun y => continuous_const.dist (N.act.continuous (m y))) fun g z k => ⟨1, by simpa [eq_comm] using z, by simpa [eq_comm] using k⟩
  refine ⟨o, ?_⟩
  filter_upwards [I.eventually_all.2 fun y _ => ((N.dist_period (m y) (half_pos e)).filter_mono most_le_likely).and
    (eventually_inf_principal.1 (((code _ _ (a y)).tendsto_val 1).eventually_lt_const (half_pos e)))] with x k g u per p
  obtain ⟨w, q, eq⟩ := Square.exists_act_eq U.le hi (ρ (θ'.cls x)⁻¹) (fun _ _ _ => ρ.const _) (U.act_theta _)
  refine ((group N m).mul_mem_cancel_left (x := w) ⟨_, (pos _).trans q.symm, fun y => (eq (a y)).trans (act.1 ..)⟩).1 (test _ ?z fun y i => ?_)
  case z => simp [q, p, θ'.pos_cls]
  have l := (k y i).1 u per w (by simp [q, p, θ'.pos_cls])
  have l' := (k y i).2 (given ▸ g)
  rw [ρ.one_apply (a y), one_mul, ← eq (a y)] at l'
  linarith

omit m in
theorem exists_lie (lie : Z.Lie) (lie' : Y.Lie) (sep : Faithful A) : ∃ (Z' : Flow) (N' : Cover Θ Z'), Z'.Lie ∧ N.field ≤ N'.field ∧ ∀ y, N'.field (A y) := by
  obtain ⟨⟨Z₁, M⟩, le, m⟩ := ((eventually_le_covers N).and (eventually_fieldOf_le h)).exists
  replace m y : M.field (A y) := m (fieldOf_self A y)
  obtain ⟨f, r⟩ := exists_restricts M N le
  obtain ⟨a, act⟩ := exists_hom M m h.uniformContinuous.continuous sep
  obtain ⟨V, v, small⟩ := lie
  obtain ⟨V', v', small'⟩ := lie'
  obtain ⟨Z', g, lie, ker⟩ := exists_lie_hom (inter_mem (mem_map.1 ((map_continuous f).tendsto' 1 1 (map_one f) v))
    ((group_spec M m h).1.isOpenMap_subtype_val.image_mem_nhds ((map_continuous a).tendsto' 1 1 (map_one a) v')))
  obtain ⟨N', mem, -⟩ := M.exists_quotient g
  let K := (g : Z₁ →* Z').ker
  refine ⟨Z', N', lie, fun _ _ X x => mem.2 ⟨le x, fun u k => ?_⟩, fun y => mem.2 ⟨m y, fun u k => ?_⟩⟩
  · rw [← r.act_eq u x, Subgroup.mem_bot.1 ((small (K.map (f : Z₁ →* Z)) (by rintro _ ⟨w, k, rfl⟩; exact (ker w k).1)).le (x := f u) ⟨u, k, rfl⟩), N.act.one_apply x]
  obtain ⟨u, -, rfl⟩ := (ker u k).2
  have : a u = 1 := (small' ((K.subgroupOf _).map (a : group M m →* Y)) (by
    rintro _ ⟨w, k, rfl⟩; exact Subtype.val_injective.mem_set_image.1 (ker w k).2)).le ⟨u, k, rfl⟩
  rw [(act u).2, this, mul_one]

end RayClassTheory
