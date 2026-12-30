import Gln.GaussianModel.QuaternionForms.Statement.LocalGroups
import Gln.GaussianModel.QuaternionForms.Cover.DiscTheorems
import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Theorems
import Gln.GaussianModel.QuaternionForms.Cone.PeriodicPlaces
import Gln.GaussianModel.QuaternionForms.LocalFactors.UnitaryDecomposition

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Cone Spin
variable {F F' D D' : Type} [VField F] [VComplete F] [VField F'] [VComplete F'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group D'] [TopologicalSpace D'] [MeasurableSpace D'] [Scaled D'] {S : Scaling F D} {S' : Scaling F' D'}

theorem PreDisc.Obeys.crossing_push {Δ : Disc S} {Δ' : Disc S'} {Y} (h : Δ'.Obeys Y) {r : ScaledHom D' D} (s : Surjective r)
    (e : Δ.crossing = (Δ'.crossing.map r).restrict {1}ᶜ) : Δ.crossing.restrict (pos ⁻¹' Ioi 0) = ((Y.push r s).measure 1 1).restrict (pos ⁻¹' Ioi 0) := by
  rw [e, Measure.restrict_restrict_of_subset (by simp), Y.measure_push]
  simp only [Measure.restrict_map r.continuous.measurable (Cone.measurable_pos measurableSet_Ioi), preimage_preimage, r.pos_map, h.crossing_pos]

theorem PreDisc.Obeys.image_ker {Δ : Disc S} {Δ' : Disc S'} {Y Y'} (h : Δ'.Obeys Y') (k : Δ.Obeys Y) (bot : Y.H = ⊥) {r : ScaledHom D' D} (s : Surjective r)
    (e : Δ.crossing = (Δ'.crossing.map r).restrict {1}ᶜ) : Y'.image (r : D' →* D).ker = ⊥ := by
  have eq := (h.crossing_push s e).symm.trans k.crossing_pos
  simp only [Shape.measure, restrict_withDensity (Cone.measurable_pos measurableSet_Ioi)] at eq
  rw [withDensity_eq_iff_of_sigmaFinite (Continuous.aemeasurable (by fun_prop)) (Continuous.aemeasurable (by fun_prop))] at eq
  replace eq := Measure.eqOn_open_of_ae_eq eq (isOpen_Ioi.preimage continuous_pos) (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
  obtain ⟨σ, p⟩ := Scaled.exists_pos (D := D)
  have pow (Y : Shape D) (n : ℕ) : newton Y.H 1 (Real.exp (-pos σ / 2) ^ n • (1 * Y.rot σ ^ n).1) = Y.density 1 1 (σ ^ n) := by
    rw [Y.density_one_one, radius_pow, eq_comm, ← newton_mul_mem_right (Y.mem_graph.1 (Y.rot_pow_mem σ n)), smul_mul_assoc, ← Metric.unitSphere.coe_mul,
      mul_inv_cancel_left, one_mul]
  have := spinCoeff_eq_of_newton_eq (Real.exp_pos _) (Cone.radius_lt p)
    ((eventually_gt_atTop 0).mono fun n z => (pow _ n).trans ((eq (by simp [p, z])).trans (pow Y n).symm)) 1
  rw [← Y'.map_H (r : D' →* D) r.isProperMap s]
  exact by_contra fun n => by rw [spinCoeff_one n, bot] at this; norm_num at this

theorem Shape.rot_eq_one {Y : Shape D} {N : Subgroup D} (e : Y.image N = ⊥) {σ} (m : σ ∈ N) : Y.rot σ = 1 := e.le (Y.rot_mem_image m)

theorem OpHom.exists_factor {A B C : Type} [OpField A] [OpField B] [OpField C] (x : A →ₒ C) (j : B →ₒ C) (h : ∀ a, x a ∈ range j) : ∃ y : A →ₒ B, ∀ a, j (y a) = x a := by
  choose y e using h
  exact ⟨⟨.mk' ⟨⟨y, j.injective (by simp [e])⟩, fun _ _ => j.injective (by simp [e])⟩ fun _ _ => j.injective (by simp [e]),
    fun g a => j.injective (show j (y _) = j (g • y a) by simp [e]), fun a => show ‖y a‖ = _ by rw [← j.rank_map, e, x.rank_map]⟩, e⟩

theorem IsCover.exists_covering {L : Type} [OpField L] {φ : F →ₒ L} (h : IsCover S φ) :
    ∃ (M : S.Covering) (j : L →ₒ M.L), Surjective j ∧ ∀ a, j (φ a) = M.φ a := by
  obtain ⟨G, _, _, _, _, ρ, o, -⟩ := id h
  let _ := o.vField
  obtain ⟨D', _, _, _, _, T, π, c⟩ := IsCover.exists_covers (φ := o.vHom) h fun _ => .rfl
  exact ⟨⟨L, D', T, _, π, c⟩, .id L, surjective_id, fun _ => rfl⟩

namespace Scaling.Covering
variable {M N : S.Covering}

instance instNonempty : Nonempty S.Covering := ⟨F, D, S, _, _, .refl S⟩

instance instIsDirectedOrder : IsDirectedOrder S.Covering := ⟨fun M N => by
  obtain ⟨L, _, ψ, j, c, e, -⟩ := IsCover.exists_compositum fun b => (bif b then M else N).covers.isCover
  obtain ⟨P, k, -, f⟩ := c.exists_covering
  have le (b : Bool) : (bif b then M else N) ≤ P := ⟨k.comp (j b), fun a => (congrArg k congr($(e b) a)).trans (f a)⟩
  exact ⟨P, le true, le false⟩⟩

theorem exists_tower (l : M ≤ N) : ∃ (j : M.L →ᵥ N.L) (r : ScaledHom N.G M.G), (∀ a, j (M.φ a) = N.φ a) ∧ N.T.Covers M.T j r ∧ (Injective r → N ≤ M) := by
  obtain ⟨j, e⟩ := l
  obtain ⟨j, r, rfl, -, c⟩ := M.covers.exists_tower N.covers j e
  refine ⟨j, r, e, c, fun i => ?_⟩
  obtain ⟨k, -, f⟩ := j.toOpHom.exists_inverse (c.surjective_iff.2 i)
  exact ⟨k, fun a => e a ▸ congr($f _)⟩

variable (M) in
def HasHalf : Prop := ∃ (Δ : Disc M.T.hat) (Y : Shape M.G), Δ.Obeys Y ∧ Y.H = ⊥

theorem HasHalf.tower (h : M.HasHalf) {j r} (c : N.T.Covers M.T j r) {Δ : Disc N.T.hat} {Y} (y : Δ.Obeys Y) : Y.image (r : N.G →* M.G).ker = ⊥ :=
  let ⟨Δ', _, k, b⟩ := h; y.image_ker k b c.surjective (Δ'.crossing_covers Δ c.isQuot.nearQuot)

theorem HasHalf.bot (h : M.HasHalf) (l : M ≤ N) {Δ : Disc N.T.hat} {Y} (y : Δ.Obeys Y) : Y.H = ⊥ :=
  let ⟨_, _, _, c, _⟩ := exists_tower l; le_bot_iff.1 ((Y.H_le_image _).trans (h.tower c y).le)

theorem algClosed (b : Bijective (pos : D → ℝ)) (top : IsTop M) : AlgClosed M.L := by
  obtain ⟨τ, e⟩ := M.covers.galois.isGalois.exists_lift (AlgClosure.emb F)
  obtain ⟨k, -, f⟩ := τ.exists_inverse fun x => by
    obtain ⟨G, _, _, _, _, π, E, _, i, j, ρ, -, ji, o, faith, -, m, -⟩ := (AlgClosure.galois F).exists_small (countable_singleton x)
    obtain ⟨N, y, -, yi⟩ := (isCover_of_line (S := S) b o faith).exists_covering
    obtain ⟨z, zi⟩ := top N
    obtain ⟨g, rfl⟩ := o.conjugate (τ.comp (z.comp y)) j (ji.trans (e.symm.trans (OpHom.ext fun a => by simp [yi, zi])))
    obtain ⟨a, rfl⟩ := m rfl
    exact ⟨_, rfl⟩
  exact .of_surjective (φ := k) fun a => ⟨τ a, congr($f a)⟩

end Scaling.Covering

theorem Spin.conjBy_pin_ne (g : S3) : conjBy g pin ≠ ⊤ := fun e => pin_ne_top (by simpa using congrArg (conjBy g⁻¹) e)

theorem PreDisc.Obeys.exists_weilReal {Δ : Disc S} {Y} (h : Δ.Obeys Y) (l : Scaled.Line D) (bot : Y.H = ⊥) (im : Y.image (inertia D) = pin) :
    ∃ w : D ≃ₜ* WeilReal, ∀ σ, (w σ).1.1 = Y.u σ := by
  have mem (σ) : Y.rot σ ∈ pin := normalizer_pin.le (im ▸ Y.mem_normalizer_image (Y.rot_mem σ))
  let w : D →* WeilReal := Factors.polar.comp ((posHom D).prod ((Y.hom bot).codRestrict pin mem))
  have c : Continuous w := Factors.continuous_polar.comp (continuous_pos.prodMk ((Y.continuous_hom bot).subtype_mk mem))
  have e (σ) : WeilReal.pos (w σ) = pos σ := Factors.pos_eq (q := Y.rot σ) rfl
  have b : Bijective w := by
    refine ⟨(injective_iff_map_eq_one w).2 fun σ k => ?_, Factors.polar_surjective.forall.2 fun ⟨t, q⟩ => ?_⟩
    · have z : pos σ = 0 := by rw [← e, k, ← map_one w, e, pos_one]
      exact h.eq_one l (im ▸ pin_ne_top) z (bot.ge (Subtype.ext (by simpa [Shape.u, z] using show Y.u σ = 1 from congr($k.1.1))))
    obtain ⟨σ, rfl⟩ := l t
    obtain ⟨τ, m, f⟩ := ((Y.image_of_bot bot _).symm.trans im).ge (mul_mem (inv_mem (mem σ)) q.2)
    exact ⟨σ * τ, congrArg Factors.polar (Prod.ext (pos_coset σ ⟨τ, m⟩) (Subtype.ext (((Y.hom bot).map_mul σ τ).trans (f ▸ mul_inv_cancel_left ..))))⟩
  have p := isProperMap_of_comp_of_t2 (g := WeilReal.pos) c (.log (by fun_prop) (by simp)) (by simpa only [comp_def, e] using isProperMap_pos)
  exact ⟨.mk' ((Equiv.ofBijective w b).toHomeomorphOfContinuousClosed c p.isClosedMap) w.map_mul, fun _ => rfl⟩

end QuaternionForms
