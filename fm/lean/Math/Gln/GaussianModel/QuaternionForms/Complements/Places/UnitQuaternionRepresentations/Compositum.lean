import Gln.GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Cones
import Gln.GaussianModel.QuaternionForms.Cone.Main

noncomputable section
namespace QuaternionForms.Text.Spins
open GaussianFoundations.Laurent Set Function Filter MeasureTheory Cone Translations Spin
open GaussianFoundations (Flow)
variable {E ι : Type} [VField E]

section
variable {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {M N : S.Covering}
  {j : M.L →ᵥ N.L} {r : ScaledHom N.G M.G} (c : N.T.Covers M.T j r) {Δ : Disc M.T.hat} {Δ' : Disc N.T.hat} {Y : Shape N.G} (all : ∀ Y, Δ.Obeys Y → Y.H = ⊥) (y : Δ'.Obeys Y)
include c all y

theorem image_ker : Y.image (r : N.G →* M.G).ker = ⊥ := (Y.map_H ..).symm.trans (all _ (y.push Δ c.isQuot))

theorem invariant {e : Const _ →ᵣ 𝒪 E} {x : ι → Point e} {a} (p : Δ'.Places Y x a) (i k) {τ} (m : r τ = 1) :
    let μ := (Δ'.green (x i) (x k)).restrict (unequal N.G (a i) (a k)); μ.map (· * τ) = μ := by
  have z : pos τ = 0 := by rw [← r.pos_map, m, pos_one]
  have d (σ) : Y.density (a i) (a k) (σ * τ) = Y.density (a i) (a k) σ := by
    rw [← Y.density_move_right]; simp [Shape.u, z, Shape.rot_eq_one (image_ker c all y) m]
  have P : MeasurePreserving (· * τ) (Y.measure (a i) (a k)) (Y.measure (a i) (a k)) := ⟨by fun_prop, Measure.ext fun s m => by
    rw [Measure.map_apply (by fun_prop) m, Shape.measure, withDensity_apply', withDensity_apply',
      ← (measurePreserving_mul_right (haar N.G) τ).setLIntegral_comp_preimage_emb (measurableEmbedding_mulRight τ) _ s]; simp only [d]⟩
  rw [p.green]
  simpa [unequal, discExp_eq_one_iff_pos_eq_zero.2 z] using (P.restrict_preimage_emb (measurableEmbedding_mulRight τ) (unequal N.G (a i) (a k))).map_eq

end

variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} {X : α.Extension Z} {o : X.β.Place} {o₀ : α.Place} {s : Spot}

structure Compositum (C : o₀.Completion) (B : o.Completion) where
  (L N : Type)
  [field : VField L] [field' : VField N] [complete : VComplete N]
  T : Scaling L o.D
  φ : C.F →ᵥ L
  π : ScaledHom o.D o₀.D
  covers : T.Covers C.S φ π
  e : X.L →ₒ L
  base (a) : e (X.i a) = φ (C.ι a)
  j : L →ᵥ N
  dense : j.Dense
  mem_consts {x} : x ∈ consts N ↔ ∃ a ∈ consts L, j a = x
  S : Scaling N o.D
  equivariant (σ a) : S σ (j a) = j (T σ a)
  disc : Disc S
  k : B.F →ₒ N
  t : ℝ
  scales : Scales t k
  surjective : Surjective k
  map_ι (a) : k (B.ι a) = j (e a)
  same : S.IsQuot B.S scales.int (.id _)

attribute [instance] Compositum.field Compositum.field' Compositum.complete

theorem nonempty_compositum (h : X.Above o o₀) (C : o₀.Completion) (B : o.Completion) : Nonempty (Compositum C B) := by
  obtain ⟨L, _, T, φ, π, e, j, t, c, sc, je, base, eq⟩ := h.exists_covers C.toGerm B.toGerm
  have s := Rescale.scales B.F (inv_pos.2 sc.pos)
  obtain ⟨S, k⟩ := B.S.exists_rescale s Rescale.surjective_of (by simp)
  obtain ⟨Δ, -⟩ := B.disc.exists_rescale s Rescale.surjective_of (by simp) k
  refine ⟨L, _, T, φ, π, c, e, base, sc.toRescale, Rescale.surjective_of.forall.2 fun x r => ?_, fun {x} => ?_, S, fun σ a => (k σ (j a)).trans (congrArg _ (eq σ a)), Δ, _, _, s,
    Rescale.surjective_of, fun a => congrArg _ (je a).symm, ⟨by simp [s.depth_int, sc.pos], by simp [s.depth_int], fun a => ?_, surjective_id, fun σ a => 𝒪.ext (k σ a)⟩, fun {a} _ => ?_⟩
  · obtain ⟨a, l⟩ := B.dense x (r / t⁻¹)
    exact ⟨e a, by rwa [Scales.toRescale_apply, ← map_sub, s.le_v_iff, je]⟩
  · obtain ⟨x, rfl⟩ := Rescale.surjective_of x
    refine .trans (b := x ∈ consts B.F) (by simp) ?_
    simp [B.mem_consts, X.out.mem_consts, c.mem_consts, C.mem_consts, ← base, je, (Rescale.of (E := B.F) t⁻¹).injective.eq_iff]
  · change Rescale.of t⁻¹ (a : B.F) ∈ consts _; simp
  · obtain ⟨x, e⟩ := Rescale.surjective_of a.val
    exact ⟨.mk x (s.v_nonneg_iff.1 (e ▸ a.v_nonneg)), 𝒪.ext e⟩

namespace Compositum
variable {C : o₀.Completion} {B : o.Completion} (Q : Compositum C B) {Y : Shape o.D}

abbrev cover : C.S.Covering := ⟨Q.L, o.D, Q.T, Q.φ, Q.π, Q.covers⟩

theorem exists_near : ∃ (k : Q.N →ₒ Hat Q.L) (q : Scales 1⁻¹ k), (∀ a, k (Q.j a) = Hat.of _ a) ∧ Q.T.hat.NearQuot Q.S q.int (.id _) :=
  Scaling.exists_nearQuot Q.j.scales (fun x s _ p => (Q.dense x (s + 1)).imp fun _ l => (rks_eq_zero (l.trans_lt' (mod_cast lt_add_one s))).trans_lt p)
    (fun _ => Q.mem_consts.1) Q.equivariant

theorem same_field : Surjective (Hat.map Q.j fun a m => Q.mem_consts.2 ⟨a, m, rfl⟩) := by
  obtain ⟨k, q, e, -⟩ := Q.exists_near
  refine (Hat.spans Q.N).mem_range (ValuedFieldHom.id _).scales _ (fun a m => (Hat.mem_consts_of_le _ _ (fun _ => Q.mem_consts.1) a m).imp fun _ => And.right) fun a => ⟨k a, ?_⟩
  exact congr($(Q.dense.ext ((Hat.map Q.j fun a m => Q.mem_consts.2 ⟨a, m, rfl⟩).scales.comp q) (Hat.of _).scales (by simp [e])) a)

theorem green (Δ : Disc Q.T.hat) : ∃ k : 𝒪 Q.N →ᵣ 𝒪 (Hat Q.L), (∀ a, k (Q.j.int a) = (Hat.of _).int a) ∧
    ∀ {e : Const _ →ᵣ 𝒪 E} {e' : Const _ →ᵣ 𝒪 E} (x y : Point e) (x' y' : Point e'), (∀ a, x' (k a) = x a) → (∀ a, y' (k a) = y a) → x.depth ≠ ⊤ ∨ y.depth ≠ ⊤ →
      Q.disc.green x y = Δ.green x' y' := by
  obtain ⟨k, q, e, n⟩ := Q.exists_near
  refine ⟨q.int, fun a => 𝒪.ext (e a), fun x y x' y' a b d => ?_⟩
  rw [Q.disc.green_covers Δ n a b d, q.depth_int, show ⇑(ScaledHom.id o.D) = id from rfl]; simp

variable (y : B.disc.Obeys Y) (bot : Y.H = ⊥)
include y bot

theorem obeys : Q.disc.Obeys Y := y.pull bot Q.disc Q.same.nearQuot

theorem obeys_hat (Δ : Disc Q.T.hat) : Δ.Obeys Y := let ⟨_, _, _, n⟩ := Q.exists_near; (Q.obeys y bot).pull bot Δ n

theorem bot_hat (Δ : Disc Q.T.hat) (Y') (k : Δ.Obeys Y') : Y'.H = ⊥ := by
  obtain ⟨_, _, _, n⟩ := Q.exists_near
  obtain ⟨g, e⟩ := (Q.obeys y bot).pull_eq_conj k n bot
  simpa [bot] using congrArg (conjBy g⁻¹ ·.H) e.symm

variable [α.Integral]

include Q in
theorem exists_image (h : o₀.IsOver s) : ∃ g, Y.image (inertia _) = conjBy g (s.elim pin ⊤) := image_inertia C h Q.cover (Q.obeys_hat y bot (exists_obeys Q.cover).choose)

include Q in
theorem rigid : Y.Rigid := by
  obtain ⟨s, h⟩ := α.arithmetic.choose_spec.exists_spot o₀
  obtain ⟨g, e⟩ := Q.exists_image y bot h
  cases s; exacts [⟨bot, e ▸ span_pin⟩, ⟨bot, (e.trans (conjBy_normal (H := ⊤))).symm ▸ span_top⟩]

variable (h : o₀.IsOver none)
include h

omit y bot [α.Integral] in
theorem line (M : C.S.Covering) : Scaled.Line M.G := by simpa [Scaled.Line, comp_def] using (Spot.line h).comp M.covers.surjective

theorem isTop : IsTop Q.cover ∧ AlgClosed Q.L := by
  refine (and_iff_left_of_imp (Q.cover.algClosed ⟨o₀.pos_injective, Spot.line h⟩)).2 (isTop_iff_isMax.2 fun N l => ?_)
  obtain ⟨j, r, -, c, back⟩ := Scaling.Covering.exists_tower l
  obtain ⟨Δ, Y', k⟩ := exists_obeys N
  obtain ⟨g, e⟩ := image_inertia C h N k
  exact back ((injective_iff_map_eq_one r).2 fun σ z => k.eq_one (line h N) (e.trans_ne (conjBy_pin_ne g)) (by rw [← r.pos_map, z, pos_one])
    (Shape.rot_eq_one (image_ker c (Q.bot_hat y bot (exists_obeys Q.cover).choose) k) z ▸ one_mem _))

include Q in
theorem weilReal : ∃ g, (Y.conj g).image (inertia _) = pin ∧ ∃ w : o.D ≃ₜ* WeilReal, ∀ σ, (w σ).1.1 = (Y.conj g).u σ := by
  obtain ⟨g, e⟩ := Q.exists_image y bot h
  exact ⟨g⁻¹, by simp [e], (y.conj _).exists_weilReal (line h Q.cover) (by simp [bot]) (by simp [e])⟩

theorem configurations : (∃ f : (ι → (Quaternion ℝ)ˣ) → Pt (ConfigurationRing Q.N ι), Continuous f ∧ ∀ a, Q.disc.Places Y (fun i => (ConfigurationRing.var _ i).map (f a).hom) (a ·)) ∧
    ∀ {c : Const _ →ᵣ 𝒪 E} {x : ι → Point c} {a}, Q.disc.Places Y x a →
      (∀ i j, (Q.disc.green (x i) (x j)).restrict {σ | x i ≠ Q.S.move σ (x j)} = Y.measure (a i) (a j)) ∧
      ∀ {E' : Type} [VField E'] {c' : Const _ →ᵣ 𝒪 E'} {x' : ι → Point c'} {b}, Q.disc.Places Y x' b →
        ((ConfigurationRing.lift x).pt = (ConfigurationRing.lift x').pt ↔ ∃ g : S3, ∀ i, b i = g.1 * a i) := by
  obtain ⟨g, e⟩ := Q.exists_image y bot h
  have n := e.trans_ne (conjBy_pin_ne g)
  have l : Scaled.Line o.D := line h Q.cover
  have r := Q.rigid y bot
  have k := Q.obeys y bot
  exact ⟨k.exists_configuration_of_positions l n r ι, fun p => ⟨k.green_eq l n p, k.pt_eq_iff l n r p⟩⟩

end Compositum
end QuaternionForms.Text.Spins
