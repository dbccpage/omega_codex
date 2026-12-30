import Gln.GaussianModel.QuaternionForms.WeilGroup.WeilIdentification
import Gln.GaussianModel.QuaternionForms.WeilGroup.FilteredGroupProduct
import Gln.GaussianModel.QuaternionForms.WeilGroup.NumberFields.Theorems
import Gln.GaussianModel.QuaternionForms.Stepanov.Results
import Gln.GaussianModel.QuaternionForms.Tree.Results
import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.Results
import Gln.GaussianModel.QuaternionForms.Position.GenericPointsQuotientsSubgroups
import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Theorems

namespace QuaternionForms.Weil
open Set Function MeasureTheory Ram
open GaussianFoundations.Motives (GalQ Qbar)
open WeilGroup (deg gal weilToQuaternion)
variable {F F' G G' : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [Group G] [TopologicalSpace G] [MeasurableSpace G] [Scaled G]
  [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [Scaled G'] {S : Scaling F G} {S' : Scaling F' G'}

theorem IsTower.exists_usual {Z : GaussianFoundations.Flow} {γ : Z →ₜ* GalQ} {D μ} (h : IsTower γ D μ) {p : Nat.Primes} [Fact (p : ℕ).Prime] (Δ : Disc S)
    (j : G ≃ₜ* D p) (d : ∀ σ, Z.pos (j σ) = pos σ) (m : μ p = ENNReal.ofReal (Real.log p) • Δ.crossing.map fun σ => (j σ : Z)) :
    ∃ (ι : Qbar →ₐ[ℚ] PadicAlgCl p) (w : G ≃ₜ* WeilGroup p), Usual Δ w ∧ ∀ σ, γ (j σ) = PadicAbsoluteGaloisGroup.restrict ι (gal (w σ)) := by
  have me : MeasurableEmbedding fun σ => (j σ : Z) :=
    have ⟨_, _, _, _, s⟩ := h.splits
    ((s.closed p).isClosedEmbedding_subtypeVal.comp j.toHomeomorph.isClosedEmbedding).measurableEmbedding
  have c : Scaled.Cyclic G (Real.log p) := by
    obtain ⟨_, _, _, _, s⟩ := h.splits
    refine ⟨Real.log_pos (mod_cast p.2.one_lt), Set.ext fun x => ?_⟩
    have : (∃ z : D p, Z.pos z = x) ↔ ∃ n : ℤ, n * Real.log p = x := by
      simpa [Cone.Spot.periods, AddSubgroup.mem_zmultiples_iff] using Set.ext_iff.1 (s.periods p) x
    simpa only [j.surjective.exists, d, mem_range] using this
  have := c.discrete
  have : TotallyDisconnectedSpace (inertia G) := ⟨isTotallyDisconnected_of_image (f := fun σ : inertia G => γ (j σ)) (by fun_prop)
    (fun a b e => Subtype.ext (me.injective (h.bij.injOn ((d _).trans a.2) ((d _).trans b.2) e))) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  have plain := Δ.plain_of_profinite
  have f := plain.isFiltration
  obtain ⟨ι, e, w⟩ := h.exists_weil (p := p) fun z k zero A l _ => by
    obtain ⟨τ, t⟩ := j.surjective ⟨z, k⟩
    have (B : Set Z) (l : B ⊆ {z | 0 < Z.pos z}) : μ p B = .ofReal (Real.log p) * haar G ((fun σ => (j σ : Z)) ⁻¹' B) := by
      have l : (fun σ => (j σ : Z)) ⁻¹' B ⊆ {σ | 0 < pos σ} := fun σ k => lt_of_lt_of_eq (l k) (d σ)
      rw [m, Measure.smul_apply, me.map_apply, ← Measure.restrict_eq_self _ l, plain.crossing_outside, Measure.restrict_eq_self _ l, smul_eq_mul]
    rw [this A l, this _ fun x k => by simpa [zero] using l k, ← measure_preimage_mul (haar G) τ (_ ⁻¹' A)]
    congr 2; ext; simp [t]
  let v := e.trans j.symm
  have jv (x) : j (v x) = e x := j.apply_symm_apply _
  let R (s) := (Δ.ram s).comap (v : WeilGroup p →* G)
  have z : R 0 = WeilGroup.inertia p := Subgroup.ext fun x => by
    change _ ↔ deg x = 0
    simp [R, ← d, jv, w.pos, c.pos.ne', -Real.log_eq_zero]
  have eq : R = WeilGroup.ramificationGroup p := by
    refine h.eq_ram w ⟨fun _ _ l => Subgroup.comap_mono (f.anti l), fun l => by simp only [R, f.start l], f.isOpen.preimage v.continuous,
      fun s => v.toHomeomorph.isCompact_preimage.2 (f.compact s), fun _ => Subgroup.le_normalizer_of_normal, f.left,
      fun k => by simpa using f.eq_one k⟩ (fun _ => inferInstance) z fun U _ o => ?_
    let V := U.map (v : WeilGroup p →* G)
    have o : IsOpen (V : Set G) := v.toHomeomorph.isOpenMap _ o
    have : (fun x => (e x : Z)) '' (↑(R 0) \ ↑U) = (fun σ => (j σ : Z)) '' (↑(inertia G) \ ↑V) := by
      simp only [← jv, ← image_image (fun σ => (j σ : Z)) v, image_sdiff v.injective]
      simp [R, V, v.surjective.image_preimage]
    rw [this, m, Measure.smul_apply, me.map_apply, me.injective.preimage_image, ← Measure.restrict_eq_self _ sdiff_subset, plain.crossing_inertia,
      Measure.restrict_eq_self _ (by simp), Δ.descends_ram.spread_apply (c.isOpen_inertia.measurableSet.diff o.measurableSet), smul_eq_mul]
    congr 2; ext r
    rw [sdiff_eq_compl_inter, ← Measure.restrict_apply o.measurableSet.compl, restrict_prob_self (f.compact r) (Δ.ram_le r), prob_compl_eq_one_sub o.measurableSet,
      prob_subgroup (f.compact r) (V.isClosed_of_isOpen o) (f.index_ne o r), ← Subgroup.relIndex_map_map_of_injective U (R r) (f := (v : WeilGroup p →* G)) v.injective,
      Subgroup.map_comap_eq_self_of_surjective v.surjective]
  refine ⟨ι, v.symm, ⟨v.surjective.forall.2 fun x => by simp [← d, jv, w.pos], fun s => eq ▸ Subgroup.map_equiv_eq_comap_symm v.symm.toMulEquiv _⟩,
    v.surjective.forall.2 fun x => by simp [jv, w.gal]⟩

theorem Usual.exists_product {p : ℕ} [Fact p.Prime] {Δ : Disc S} {w : G ≃ₜ* WeilGroup p} (h : Usual Δ w) {Δ' : Disc S'} (b : Balanced G')
    (π : ScaledHom G' G) (s : Surjective π) (m : Δ.crossing = (Δ'.crossing.map π).restrict {1}ᶜ) {Z : Shape G'} (o : Δ'.Obeys Z) (z : Z.H = ⊥) :
    ∃ e : G' ≃ₜ* WeilGroup p × S3, (∀ σ, e σ = (w (π σ), Z.rot σ)) ∧ (∀ σ, weilToQuaternion (e σ) = Z.u σ) ∧
      (ENNReal.ofReal (Real.log p) • Δ'.crossing).map e = WeilGroup.measure p := by
  have lt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have c : Scaled.Cyclic G (Real.log p) :=
    ⟨Real.log_pos lt, by rw [funext h.pos]; exact (Local.deg_surjective.comp w.surjective).range_comp fun n : ℤ => n * Real.log p⟩
  have c' := (π.cyclic_iff s).2 c
  have := c.discrete
  have := c'.discrete
  let q := (w : G →* WeilGroup p).comp (π : G' →* G)
  have cq : Continuous q := w.continuous.comp π.continuous
  have d (σ) : QuaternionForms.pos σ = deg (q σ) * Real.log p := π.pos_map σ ▸ h.pos _
  have top {N} : Z.image N = ⊤ ↔ ∀ x, ∃ σ ∈ N, Z.hom z σ = x := by rw [Z.image_of_bot z, Subgroup.eq_top_iff']; rfl
  have onto := top.1 o.image_inertia
  have k : Δ.Obeys (Z.push π s) := by
    obtain ⟨t, ct, e, -⟩ := exists_factor isCompact_inertia _ (Z.continuous_hom z) onto
    obtain ⟨Y, y, -⟩ := Δ.exists_obeys
    have : TotallyDisconnectedSpace G := w.symm.toHomeomorph.totallyDisconnectedSpace
    have a : (Z.push π s).H = ⊤ := (Z.map_H ..).trans (top.2 fun x => ⟨t x, by simpa [q] using map_connected (q.comp t) (cq.comp ct) x, e x⟩)
    convert y; ext ⟨σ, x⟩
    rw [Shape.mem_graph, Shape.mem_graph, a, y.plain_iff.1 Δ.plain_of_profinite]; rfl
  have map (r) : (Δ'.ram r).map q = WeilGroup.ramificationGroup p r := by rw [← Subgroup.map_map, o.map_ram k m, h.ram]
  obtain ⟨e, eq⟩ := exists_equiv b q cq (w.surjective.comp s) d map _ (Z.continuous_hom z) onto fun N _ _ n => by
    obtain ⟨_, _, _, _, _, quot, const⟩ := Δ'.exists_quot (ScaledHom.surjective_quotient N)
    obtain ⟨Γ, -⟩ := Δ'.exists_disc quot fun a => (const a).1
    have k := o.push Γ quot
    have m := Γ.crossing_covers Δ' quot.nearQuot
    have := Scaled.Discrete.map _ (ScaledHom.surjective_quotient N)
    have plain := k.plain_iff.2 ((Z.map_H ..).trans (top.2 fun x => (n x).imp fun σ => .imp_left (QuotientGroup.eq_one_iff σ).2))
    exact ⟨Γ.ram, plain.isFiltration, Γ.ram_zero, o.map_ram k m,
      fun _ l L _ _ _ _ _ _ big => (stepanov_subquotient L l big).imp fun _ => .imp_right fun h => h Γ plain, plain.square⟩
  have eu (σ) : weilToQuaternion (e σ) = Z.u σ := by
    rw [eq, weilToQuaternion, Shape.u, d, Real.rpow_def_of_pos (by linarith)]; congr 2; ring
  refine ⟨e, eq, eu, Eq.trans ?_ (map_eq_measure c' Δ'.descends_ram e (by simpa only [eq] using d) fun r l => ?_)⟩
  · have : (fun σ => ‖weilToQuaternion (e σ)‖ₑ ^ 2 / ‖1 - weilToQuaternion (e σ)‖ₑ ^ 2) = Z.density 1 1 := funext fun σ => by
      have n := Z.u_ne_zero σ
      rw [Z.density_of_bot _ _ z, eu, show 1 - 1 * (Z.u σ)⁻¹ = (Z.u σ - 1) * (Z.u σ)⁻¹ by simp [sub_mul], enorm_mul, enorm_inv n, mul_pow, ← ENNReal.inv_pow,
        ← div_eq_mul_inv, ENNReal.inv_div (by simp) (by simp), enorm_sub_rev]
    have i := c'.isOpen_inertia.measurableSet
    have sp : (spread Δ'.ram (Ioi 1)) (inertia G')ᶜ = 0 := by
      simp [Δ'.descends_ram.spread_apply i.compl, (prob_compl_eq_zero_iff i).2 (prob_of_subset (Δ'.descends_ram.compact _) (Δ'.ram_le _))]
    have out : Δ'.crossing.restrict (inertia G')ᶜ = ((Z.measure 1 1).restrict (inertia G')ᶜ).restrict {1}ᶜ := by
      rw [Measure.restrict_restrict (by simp), inter_eq_right.2 (by simp)]; exact o.crossing
    congr 2
    rw [this, ← Shape.measure, ← Δ'.crossing.restrict_add_restrict_compl i, o.crossing_inertia, out, ← Measure.restrict_add, add_right_comm,
      Measure.restrict_add_restrict_compl i]
  · have {σ} (m : σ ∈ Δ'.ram r) : Z.rot σ = 1 := z.le (o.rot_mem (by linarith) m)
    ext ⟨v, x⟩
    simp only [← map, Subgroup.mem_map, Subgroup.mem_prod, Subgroup.mem_bot, MonoidHom.coe_coe, eq, Shape.coe_hom]; grind

end QuaternionForms.Weil
