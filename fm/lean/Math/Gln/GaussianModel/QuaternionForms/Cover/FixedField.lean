import Gln.GaussianModel.QuaternionForms.Cover.Completion
import Gln.GaussianModel.QuaternionForms.Cover.AlmostIntegralLabels

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology Covering

variable {F L N G D D' : Type} [VField F] [VField L] [VField N] [Group G] [TopologicalSpace G] {φ : F →ᵥ L}
  [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D']
  {S : Scaling F D} {S' : Scaling L D'} {π : ScaledHom D' D}

theorem Covering.exists_integral_near {y : F} {r : ℝ} (h : ∀ t < 0, rks t y ≤ r) : ∃ b, 0 ≤ v b ∧ ‖y - b‖ ≤ r := by
  obtain ⟨b, p⟩ := exists_splits 0 y
  obtain ⟨c, q⟩ := exists_splits 0 b
  refine ⟨y - y * b * y + y * b * c * (b * y), le_v_add p.rest (v_mul_nonneg (v_mul_nonneg p.left (by simpa using q.inv)) p.right), ?_⟩
  rw [show y - (y - y * b * y + y * b * c * (b * y)) = y * (b - b * c * b) * y by noncomm_ring]
  refine (rank_mul_le_mid ..).trans (q.rank_rest ▸ sub_le_comm.1 (ge_of_tendsto ((tendsto_rks_right 0 b).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)) ?_))
  filter_upwards [self_mem_nhdsWithin] with t (l : 0 < t)
  have := rks_mul_le (-t) t y b
  rw [neg_add_cancel, rks_idem p.idem_left le_rfl, p.rank_left, ← p.rank] at this
  linarith [h (-t) (by linarith)]

namespace Covering.IsPure
variable [MeasurableSpace G] [CGroup G] [VComplete F] {ρ : OpAction G L} {u : ℕ → Label L G} (h : IsPure ρ u) (o : ρ.Over φ.toOpHom)
include h o

theorem fixed {j : L →ᵥ N} (d : j.Dense) {T : G → N →ₒ N} (p : ∀ g, Scales 1 (T g)) (e : ∀ g a, T g (j a) = j (ρ g a)) {x : N} (f : ∀ g, T g x = x) :
    ∃ a, j (φ a) = x := by
  choose y l using fun n : ℕ => (j.comp φ).exists_le_v_sub (x := x) (fun s ε z => by
    obtain ⟨a, l⟩ := d x (s + 1)
    have r := rks_eq_zero_of_le l (lt_add_one s)
    obtain ⟨y, k⟩ := h.exists_near o (a := a) (s := s) (fun g => by
      rw [← j.rks_map, show j (ρ g a - a) = -T g (x - j a) + (x - j a) by simp [e, f], rks_add_of_rks_eq_zero r, rks_neg, (p g).rks_map, div_one, r]) z
    exact ⟨y, by rwa [show x - j.comp φ y = j (a - φ y) + (x - j a) by simp, rks_add_of_rks_eq_zero r, j.rks_map]⟩) n
  exact (j.comp φ).exists_of_tendstoM (l := atTop) (f := y) <| tendstoM_of_v fun s =>
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop s).mono fun n k => le_v_of_le (v_sub_comm x _ ▸ l n) k

theorem constResidue [AlgClosed (Const F)] (r : ConstResidue F) (c : ∀ c, c ∈ consts L ↔ ∃ a ∈ consts F, φ a = c) : ConstResidue L := by
  let T g : L →ᵥ L := ⟨ρ g, o.v_apply g⟩
  have e g a : T g a = ρ g a := rfl
  let α : OpAction G (Res L) := ⟨fun g => (T g).res, red_surjective.forall.2 fun a => by rw [ValuedFieldHom.res_red]; congr; ext; simp [e],
    fun _ _ => red_surjective.forall.2 fun a => by simp only [ValuedFieldHom.res_red]; congr 1; ext; simp [e], red_surjective.forall.2 fun a => by
      simp only [ValuedFieldHom.res_red]
      exact continuous_red.comp (continuous_iff_continuousAt.2 fun g => 𝒪.tendsto_iff.2 (tendstoM_of_rank ((ρ.continuous _).tendsto g)))⟩
  let i : Const F →ₒ Res F := ⟨(red.comp (𝒪.ofConst F)).toRingHom, NHom.map_smul' _, fun a => by simpa using rks_const a.mem le_rfl⟩
  have s : Surjective i := red_surjective.forall.2 fun a => let ⟨b, m, z⟩ := r a; ⟨.mk b m, (red_eq_red.2 z).symm⟩
  have k : α.Over φ.res := by
    refine ⟨fun {x} => ⟨?_, fun f => ?_⟩, fun g S x n f => ?_⟩
    · rintro ⟨y, rfl⟩ g
      obtain ⟨a, rfl⟩ := red_surjective y
      simp only [α, ValuedFieldHom.res_red]; congr 1; ext; exact o.fixes ..
    · obtain ⟨a, rfl⟩ := red_surjective x
      refine φ.res.isometry.isClosedEmbedding.isClosed_range.closure_subset (Metric.mem_closure_range_iff.2 fun ε z => ?_)
      obtain ⟨y, l⟩ := h.exists_near o (a := a) (s := 0) (fun g => red_eq_red.1 (((T g).res_red a).symm.trans (f g))) (half_pos z)
      have small t (n : t < 0) : rks t y ≤ rks 0 (a - φ y) := by
        refine le_trans ?_ (rks_mono _ n.le)
        rw [sub_eq_neg_add, rks_add_of_rks_eq_zero (rks_eq_zero_of_le a.v_nonneg n), rks_neg, φ.rks_map]
      obtain ⟨b, m, q⟩ := Covering.exists_integral_near small
      refine ⟨red (.mk b m), ?_⟩
      rw [ValuedFieldHom.res_red, dist_eq_norm, ← map_sub, rank_red]
      have := (rks_add_le 0 (a - φ y) (φ (y - b))).trans_lt (add_lt_add l (((rks_le_rank ..).trans ((φ.rank_map _).trans_le q)).trans_lt l))
      simpa using this
    · obtain ⟨_, m, u, l, e⟩ := CField.swaps_const g S x n f
      obtain ⟨θ, rfl⟩ := Res.mem_consts.1 m
      obtain ⟨a, m, q⟩ := (c _).1 θ.mem
      rw [← show φ.res (red (𝒪.ofConst F (.mk a m))) = red (𝒪.ofConst L θ) from (φ.res_red _).trans (congrArg red (𝒪.ext q))] at u l e
      exact ⟨_, by rwa [isUnit_iff_rank, ← φ.res.rank_map, ← isUnit_iff_rank], φ.res.lies_iff.1 l, e⟩
  intro a
  obtain ⟨b, q⟩ := (k.comp_right s).isGalois.surjective (red a)
  exact ⟨φ b, (c _).2 ⟨_, b.mem, rfl⟩, red_eq_red.1 (q.symm.trans (φ.res_red _))⟩

end Covering.IsPure

namespace Scaling.Covers
variable (c : S'.Covers S φ π)
include c

theorem fixed_of_dense [VComplete F] {S'' : Scaling N D'} {j : L →ᵥ N} (d : j.Dense) (e : ∀ σ a, S'' σ (j a) = j (S' σ a)) {x : N}
    (f : ∀ g, π g = 1 → S'' g x = x) : ∃ a, j (φ a) = x :=
  c.exists_pure.choose_spec.fixed c.galois d (T := fun g => S'' (g : D')⁻¹) (fun g => by simpa [expo] using Covering.scales S'' (g : D')⁻¹) (fun _ => e _) fun _ => f _ (by simp)

theorem constResidue [VComplete F] [AlgClosed (Const F)] (r : ConstResidue F) : ConstResidue L :=
  c.exists_pure.choose_spec.constResidue c.galois r fun _ => c.mem_consts

abbrev hatMap : Hat F →ᵥ Hat L := Hat.map φ fun _ => c.map_const

theorem hat_map (σ a) : S'.hat σ (c.hatMap a) = c.hatMap (S.hat (π σ) a) :=
  DFunLike.congr_fun (Hat.ext ((Covering.scales S'.hat σ).comp c.hatMap.scales) (c.hatMap.scales.comp (Covering.scales S.hat (π σ))) (by simp) (by simp [c.apply_map])) a

theorem exists_dense : ∃ (N : Type) (_ : VField N) (i : Hat F →ᵥ N) (j : N →ᵥ Hat L) (ρ : OpAction π.gal N) (σ : L →ᵥ N),
    (∀ a, j (σ a) = Hat.of L a) ∧ (∀ g a, ρ g (σ a) = σ (c.action g a)) ∧ ρ.Over i.toOpHom ∧
    (∀ c, c ∈ consts N ↔ ∃ a ∈ consts (Hat F), i a = c) ∧ j.Dense ∧ (∀ a, j (i a) = c.hatMap a) ∧ ∀ (g : π.gal) a, S'.hat (g : D')⁻¹ (j a) = j (ρ g a) := by
  obtain ⟨N, _, σ, i, j, ρ, p, q, o, e⟩ := c.galois.exists_baseChange c.faithful (Hat.of L).toOpHom c.hatMap.toOpHom fun x =>
    ⟨fun ⟨a, (e : c.hatMap a = Hat.of L x)⟩ => c.fixed fun g z => (Hat.of L).toOpHom.injective <| show Hat.of L _ = Hat.of L x by
      rw [← S'.hat_of, ← e, c.hat_map, z, S.hat.one_apply], fun ⟨a, e⟩ => ⟨Hat.of F a, by simp [← e]⟩⟩
  replace p a : j (σ a) = Hat.of L a := DFunLike.congr_fun p a
  replace q a : j (i a) = c.hatMap a := DFunLike.congr_fun q a
  let _ := o.vField
  have w := o.v_eq j (.id N) (by simp [q]) o.vHom.v_map
  refine ⟨N, _, o.vHom, ⟨j, w⟩, ρ, ⟨σ, fun a => (w _).symm.trans (by simp [p])⟩, p, e, o, fun _ => .rfl,
    (Hat.spans L).dense_of_le _ (fun a m => ?_) fun a => ⟨_, p a⟩, q, fun g => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Hat.mem_consts_of_le φ (fun _ => c.map_const) (fun _ => c.mem_consts.1) a m
    exact ⟨_, q b⟩
  obtain ⟨d, k⟩ := o.conjugate j ((S'.hat (g : D')⁻¹).comp j) (by ext; simp only [OpHom.comp_apply, q, c.hat_map]; simp [S.hat.one_apply])
  obtain rfl : g = d := c.faithful.eq fun a => (Hat.of L).toOpHom.injective (by simpa [e, p, action_apply] using DFunLike.congr_fun k (σ a))
  exact DFunLike.congr_fun k

theorem hat_fixed {x : Hat L} (f : ∀ g, π g = 1 → S'.hat g x = x) : x ∈ range c.hatMap := by
  obtain ⟨N, _, i, j, ρ, σ, -, h, o, -, d, q, e⟩ := c.exists_dense
  replace h := c.exists_pure.choose_spec.image σ h
  simpa only [q, mem_range] using h.fixed o d (T := fun g => S'.hat (g : D')⁻¹) (fun g => by simpa [expo] using Covering.scales S'.hat (g : D')⁻¹) e fun _ => f _ (by simp)

theorem hat_constResidue [AlgClosed (Const F)] (r : ConstResidue (Hat F)) : ConstResidue (Hat L) := fun x => by
  obtain ⟨N, _, i, j, ρ, σ, -, h, o, k, d, q, -⟩ := c.exists_dense
  replace h := c.exists_pure.choose_spec.image σ h
  obtain ⟨a, l⟩ := d.exists_int x 1
  obtain ⟨_, m, z⟩ := h.constResidue o r k a
  obtain ⟨b, n, rfl⟩ := (k _).1 m
  refine ⟨c.hatMap b, Hat.map_mem_consts _ _ b n, ?_⟩
  rwa [show x - c.hatMap b = j (a - i b) + (x - j a) by simp [q], rks_add_of_rks_eq_zero (rks_eq_zero_of_le l one_pos), j.rks_map]

theorem of_mem {K : ConstSubfield (Hat L)} (l : ∀ a, c.hatMap a ∈ K)
    (h : ∀ g : π.gal, (∀ a ∈ K, (Continuous fun g : π.gal => S'.hat g a) → S'.hat g a = a) → g = 1) (a : L) : Hat.of L a ∈ K := by
  let C : ConstSubfield (Hat L) := {
    carrier := {a | Continuous fun g : π.gal => S'.hat g a}
    one_mem' := by simpa using continuous_const
    zero_mem' := by simpa using continuous_const
    add_mem' p q := by simpa using Continuous.fun_add p q
    mul_mem' p q := by simpa using Continuous.fun_mul p q
    neg_mem' p := by simpa using Continuous.fun_neg p
    const_le a m := show Continuous _ by simpa only [S'.hat.const _ m] using continuous_const
    smul_mem' g a p := show Continuous _ by simpa only [map_smul] using (continuous_const_smul g).comp' p
    isClosed' := show IsClosed {a | Continuous fun g : π.gal => S'.hat g a} by
      simp only [continuous_iff_continuousAt, ofPred_forall]
      exact isClosed_iInter fun g => Equicontinuous.isClosed_setOfPred_tendsto (F := fun (g : π.gal) a => S'.hat g a)
        (Metric.equicontinuous_of_continuity_modulus id tendsto_id _ fun x y g => ((S'.hat g).isometry.dist_eq x y).le) (S'.hat g).continuous
    inverse_mem' {a} p := show Continuous _ by
      by_cases u : IsUnit a
      swap; · simpa [Ring.inverse_non_unit a u] using continuous_const
      refine Metric.continuous_iff'.2 fun g ε z => (Metric.continuous_iff'.1 p g ε z).mono fun k => lt_of_le_of_lt ?_
      rw [dist_eq_norm, dist_eq_norm']
      refine le_trans (le_of_eq ?_) (rank_mul_le_mid (S'.hat k (Ring.inverse a)) _ (S'.hat g (Ring.inverse a)))
      rw [mul_sub, sub_mul, mul_assoc, ← map_mul, ← map_mul]; simp [Ring.mul_inverse_cancel, Ring.inverse_mul_cancel, u] }
  choose f e using fun g : π.gal => ((S'.hat (g : D')⁻¹).comp C.incl).exists_comp_eq C.incl fun a =>
    C.exists_incl (show Continuous _ from (Continuous.comp (C.incl_mem a) (continuous_const_mul g⁻¹)).congr fun _ => S'.hat.mul_apply ..)
  replace e g a : C.incl (f g a) = S'.hat (g : D')⁻¹ (C.incl a) := DFunLike.congr_fun (e g) a
  let ρ : OpAction π.gal C.Field := ⟨f, fun _ => C.incl.injective (by simp [e, S'.hat.one_apply]), fun _ _ _ => C.incl.injective (by simp [e, S'.hat.mul_apply]),
    fun a => C.incl.isometry.comp_continuous_iff.1 ((Continuous.comp (C.incl_mem a) continuous_inv).congr fun _ => (e ..).symm)⟩
  have fix (g : D') (z : π g = 1) a : S'.hat g (c.hatMap a) = c.hatMap a := by rw [c.hat_map, z, S.hat.one_apply]
  obtain ⟨i, q⟩ := c.hatMap.toOpHom.exists_comp_eq C.incl fun a => C.exists_incl (continuous_const.congr fun g => (fix _ g.2 a).symm)
  replace q a : C.incl (i a) = c.hatMap a := DFunLike.congr_fun q a
  have o : ρ.Over i := by
    refine ⟨fun {x} => ⟨fun ⟨a, r⟩ g => C.incl.injective (by rw [e, ← r, q, fix _ (by simp)]), fun z => ?_⟩, fun g T x n f => ?_⟩
    · exact (c.hat_fixed (x := C.incl x) fun g m => by simpa [ρ, e] using congrArg C.incl (z ⟨g, m⟩⁻¹)).imp fun a r => C.incl.injective ((q a).trans r)
    obtain ⟨θ, m, u, l, e⟩ := CField.swaps_const g T x n f
    obtain ⟨b, r⟩ := c.hat_fixed fun g _ => S'.hat.const g (C.incl_mem_consts.2 m)
    obtain rfl := C.incl.injective ((q b).trans r)
    exact ⟨b, by simpa [isUnit_iff_rank] using u, i.lies_iff.1 l, e⟩
  obtain ⟨x, r⟩ := C.exists_incl (a := Hat.of L a) (((Hat.of L).toOpHom.continuous.comp (c.continuous a)).congr fun _ => (S'.hat_of ..).symm)
  refine r ▸ o.mem_of_fixing (S := C.incl ⁻¹' K) (K.range_incl ▸ (IsOpSubfield.range K.incl).preimage C.incl) (by simpa [q] using l) fun g z =>
    (inv_eq_one.1 (h g⁻¹ fun b m p => ?_)) ▸ ρ.one_apply x
  obtain ⟨b, rfl⟩ := C.exists_incl p
  exact (e ..).symm.trans (congrArg _ (z b m))

end Scaling.Covers

theorem Scaling.exists_covers_of_dense [IsTopologicalGroup G] [CompactSpace G] (S'' : Scaling N D') {ρ : OpAction G L} (o : ρ.Over φ.toOpHom)
    (k : ∀ c, c ∈ consts L ↔ ∃ a ∈ consts F, φ a = c) {j : L →ᵥ N} (d : j.Dense) (s : Surjective π) (e : ∀ σ a, S'' σ (j (φ a)) = j (φ (S (π σ) a)))
    (stable : ∀ σ a, S'' σ (j a) ∈ range j) (onto : ∀ g, ∃ σ, ∀ a, S'' σ (j a) = j (ρ g a))
    (small : ∀ V ∈ 𝓝 (1 : D'), ∀ᶠ g : π.gal in 𝓝 1, ∀ σ : D', σ * g * σ⁻¹ ∈ V) :
    ∃ S' : Scaling L D', S'.Covers S φ π ∧ ∀ σ a, S'' σ (j a) = j (S' σ a) := by
  choose f q using fun σ => ((S'' σ).comp j.toOpHom).exists_comp_eq j.toOpHom (stable σ)
  replace q σ a : j (f σ a) = S'' σ (j a) := DFunLike.congr_fun (q σ) a
  have i : Injective j := j.toOpHom.injective
  have m σ a : f σ (φ a) = φ (S (π σ) a) := i (by rw [q, e])
  refine ⟨⟨f, fun _ => i (by rw [q, S''.one_apply]), fun _ _ _ => i (by simp [q, S''.mul_apply]), fun σ c h => ?_, fun σ a => by rw [← j.v_map, q, S''.v_apply, j.v_map],
    fun a σ => j.tendstoM_map.1 (by simpa only [q] using S''.continuous (j a) σ),
    fun σ h => S''.faithful σ (DFunLike.congr_fun (d.ext (Covering.scales S'' σ) .id (by simp [← q, h])))⟩,
    ⟨m, s, k _, fun a => ?_, fun {a} h => o.mem_range.2 fun g => ?_, small _⟩, fun _ _ => (q ..).symm⟩
  · obtain ⟨a, n, rfl⟩ := (k c).1 h
    rw [m, S.const _ n]
  · refine continuous_iff_ultrafilter.2 fun g U l => ?_
    obtain ⟨b, -, (t : Tendsto (fun g : π.gal => f g a) U _)⟩ := (isCompact_range (ρ.continuous a)).ultrafilter_le_nhds' (U.map fun g : π.gal => f g a) <|
      Eventually.of_forall (f := U.1) fun g : π.gal =>
      (o.conjugate (.id L) (f g) (by ext; simp [m, S.one_apply])).imp fun _ r => (DFunLike.congr_fun r a).symm
    rwa [i (((tendstoM_of_rank t).map j).unique (b := j (f g a)) (by
      simpa only [q] using (S''.continuous (j a) g).comp ((continuous_subtype_val.tendsto g).mono_left l)))] at t
  · obtain ⟨σ, r⟩ := onto g
    replace r a : f σ a = ρ g a := i ((q ..).trans (r a))
    exact (r a).symm.trans (h σ (S.faithful _ fun b => φ.toOpHom.injective ((m ..).symm.trans ((r _).trans (o.fixes g b)))))

end QuaternionForms
