import Gln.GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Compositum
import Gln.GaussianModel.QuaternionForms.Cone.ComplexPlace

noncomputable section
namespace QuaternionForms.Text.Spins.Compositum
open GaussianFoundations.Laurent Set Function Filter Cone Translations Spin
open GaussianFoundations (Flow)
open GaussianFoundations.Lie.S3 (I J)
variable {K E : Type} [CField K] [VField E] {α : Translations K Flow.line} [α.Integral] {Z : Flow} {X : α.Extension Z} {o : X.β.Place} {o₀ : α.Place}
  {C : o₀.Completion} {B : o.Completion} (Q : Compositum C B) {Y : Shape o.D}

attribute [local instance] Position.hasConst_int

omit [α.Integral] in
theorem map_eq_one {σ} : Q.π σ = 1 ↔ pos σ = 0 := by rw [← Q.π.pos_map]; exact Subtype.ext_iff

omit [α.Integral] in
theorem exists_fixed {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {ψ : F →ᵥ Q.N} {π}
    (q : Q.S.IsQuot S ψ.int π) (const : ∀ a, ψ a ∈ consts Q.N ↔ a ∈ consts F) (near : ∀ᶠ σ in nhds 1, pos σ = 0 → π σ = 1) :
    ∃ i : F →ᵥ Q.L, (∀ σ a, Q.T σ (i a) = i (S (π σ) a)) ∧ ∀ a, a ∈ range i ↔ ∀ σ, π σ = 1 → Q.T σ a = a := by
  have comm (σ a) : Q.S σ (ψ a) = ψ (S (π σ) a) :=
    congr($(Half.ext_int (φ := (Q.S σ).comp ψ.toOpHom) (ψ := ψ.toOpHom.comp (S (π σ))) fun a => congrArg 𝒪.val (q.comm σ a)) a)
  have gal {σ} (e : π σ = 1) : Q.π σ = 1 := Q.map_eq_one.2 (by rw [← π.pos_map, e, pos_one])
  obtain ⟨M, mem⟩ : ∃ M : ConstSubfield Q.L, ∀ a, a ∈ M ↔ ∀ σ, π σ = 1 → Q.T σ a = a := (ConstSubfield.exists_of_isOpSubfield
    (.iInter fun σ => .iInter fun _ : π σ = 1 => .equalizer (Q.T σ) (.id _)) fun a m => mem_iInter₂.2 fun σ _ => Q.T.const σ m).imp
      fun M e a => (Set.ext_iff.1 e a).trans mem_iInter₂
  have base (a) : Q.φ a ∈ M := (mem _).2 fun σ e => by simp [Q.covers.apply_map, gal e]
  have : M.Small := .of_hom Q.φ base
  have inside {a : Q.N} (l : 0 ≤ v a) (f : ∀ σ, π σ = 1 → Q.S σ a = a) : a ∈ range ψ.toOpHom :=
    let ⟨b, e⟩ := q.fixed (a := .mk a l) fun σ m => 𝒪.ext (f σ m); ⟨b, congrArg 𝒪.val e⟩
  obtain ⟨f, e : ∀ a, ψ (f a) = Q.j (M.incl a)⟩ := OpHom.exists_factor (Q.j.comp M.vIncl).toOpHom ψ.toOpHom (QuaternionForms.Covering.mem_of_int (Q.j.comp M.vIncl)
    (K := ConstSubfield.ofRange ψ.toOpHom fun a m => inside (v_const_nonneg m) fun σ _ => Q.S.const σ m) fun a => inside (by rw [ValuedFieldHom.v_map]; exact a.v_nonneg)
      fun σ e => (Q.equivariant σ _).trans (congrArg Q.j ((mem (M.incl a)).1 (by simp) σ e)))
  obtain ⟨φ, b⟩ := OpHom.exists_factor Q.φ.toOpHom M.incl fun a => M.exists_incl (base a)
  replace b (a) : ψ (f (φ a)) = Q.j (Q.φ a) := (e _).trans (congrArg _ (b a))
  let ρ : OpAction Q.π.gal F := ⟨fun g => S (π g)⁻¹, by simp, by simp [S.mul_apply], fun a => ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
    (((show Continuous fun h : Q.π.gal => h.1 / g.1 by fun_prop).tendsto' g 1 (by simp)).eventually near).mono fun h k => by
      simp only [div_eq_one.1 ((map_div π ..).symm.trans (k (by simp)))]).continuous⟩
  have galois : ρ.Over (f.comp φ) := by
    refine ⟨fun {x} => ⟨?_, fun h => ?_⟩, sameConstants fun c m => ?_⟩
    · rintro ⟨a, rfl⟩ g
      exact ψ.injective (show ψ (S (π g)⁻¹ (f (φ a))) = ψ (f (φ a)) by rw [← map_inv, ← comm, b]; simp [Q.equivariant, Q.covers.apply_map])
    · exact (Q.covers.fixed_of_dense Q.dense Q.equivariant (x := ψ x) fun g m => (comm g x).trans (congrArg ψ (by simpa [ρ] using h (⟨g, m⟩ : Q.π.gal)⁻¹))).imp
        fun a k => ψ.injective ((b a).trans k)
    · obtain ⟨_, m, k⟩ := Q.mem_consts.1 ((const c).2 m)
      obtain ⟨a, -, rfl⟩ := Q.covers.mem_consts.1 m
      exact ⟨a, ψ.injective ((b a).trans k)⟩
  have onto (x) : x ∈ range f := galois.mem_of_fixing (.range f) (fun a => ⟨φ a, rfl⟩) fun g h => by
    suffices π g = 1 by simp [ρ, this]
    refine Q.covers.galois.mem_of_fixes Q.covers.faithful (H := π.gal.subgroupOf _) (π.isClosed_gal.preimage continuous_subtype_val) fun a k => ?_
    obtain ⟨a, rfl⟩ := M.exists_incl ((mem a).2 fun σ m => by simpa [Q.covers.action_apply] using k (⟨σ, gal m⟩ : Q.π.gal)⁻¹ (inv_mem m))
    exact Q.j.injective (show Q.j (Q.T g.1⁻¹ _) = Q.j _ by rw [← Q.equivariant, ← e, comm, map_inv]; exact congrArg ψ (h _ ⟨a, rfl⟩))
  obtain ⟨i, k : ∀ a, Q.j (i a) = ψ a⟩ := OpHom.exists_factor ψ.toOpHom Q.j.toOpHom fun x => let ⟨a, h⟩ := onto x; ⟨_, h ▸ (e a).symm⟩
  have eq (σ a) : Q.T σ (i a) = i (S (π σ) a) := Q.j.injective (show Q.j _ = Q.j _ by rw [← Q.equivariant, k, k, comm])
  refine ⟨⟨i, fun a => by rw [← Q.j.v_map, k, ψ.v_map]⟩, eq, fun a => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨a, rfl⟩ σ m; exact (eq σ a).trans (by rw [m, S.one_apply]; rfl)
  · obtain ⟨a, rfl⟩ := M.exists_incl ((mem a).2 h)
    exact ⟨f a, Q.j.injective ((k _).trans (e a))⟩

omit [α.Integral] in
theorem isQuot : Q.S.IsQuot C.S (Q.j.comp Q.φ).int Q.π :=
  ⟨⟨by simp [ValuedFieldHom.depth_int], by simp [ValuedFieldHom.depth_int], fun a => Q.mem_consts.2 ⟨_, Q.covers.map_const a.mem, rfl⟩, Q.covers.surjective,
    fun σ a => 𝒪.ext ((Q.equivariant σ _).trans (congrArg Q.j (Q.covers.apply_map σ a)))⟩, fun h =>
    let ⟨b, e⟩ := Q.covers.fixed_of_dense Q.dense Q.equivariant fun g z => congrArg 𝒪.val (h g z)
    ⟨.mk b (by rw [← Q.φ.v_map, ← Q.j.v_map, e]; simp), 𝒪.ext e⟩⟩

variable (y : B.disc.Obeys Y) (bot : Y.H = ⊥)
include y bot

omit [α.Integral] in
theorem obeys_base : C.disc.Obeys (Y.push Q.π Q.covers.surjective) := (Q.obeys y bot).push C.disc Q.isQuot

include Q in
theorem real : (Pt.ground C.F).algebra = ⊥ :=
  (Q.obeys y bot).real (Q.rigid y bot) (Q.j.comp Q.φ) fun γ m a => by simp [Q.equivariant, Q.covers.apply_map, Q.map_eq_one.2 m]

theorem quaternionic (ψ : Q.L →ᵥ E) : (Pt.ground (Completed E)).algebra = ⊤ := by
  obtain ⟨j, -⟩ := Q.dense.exists_hom ((Completed.of E).comp ψ)
  refine eq_top_iff.2 fun q _ => ?_
  obtain ⟨q, rfl⟩ := ((Pt.ground (Completed E)).rot j.int).surjective q
  exact Pt.rot_mem (y := .ground Q.N) (y' := .ground (Completed E)) (β := j.int) (j.pt_comp (.id _)) (((Q.obeys y bot).quaternionic (Q.rigid y bot)).1.ge trivial)

theorem complex (im : Y.image (inertia _) = pin) : ∃ (F D : Type) (_ : VField F) (_ : VComplete F) (_ : Group D) (_ : TopologicalSpace D) (_ : MeasurableSpace D) (_ : Scaled D)
    (S : Scaling F D) (π : ScaledHom o.D D) (i : F →ᵥ Q.L), (∀ σ a, Q.T σ (i a) = i (S (π σ) a)) ∧ (∀ σ, π σ = 1 ↔ pos σ = 0 ∧ Y.rot σ ∈ circle) ∧
      (∀ a, a ∈ range i ↔ ∀ σ, π σ = 1 → Q.T σ a = a) ∧ (∃ (Δ : Disc S) (Y' : Shape D), Δ.Obeys Y' ∧ Y'.H = circle) ∧ Nonempty ((Pt.ground F).algebra ≃ₐ[ℝ] ℂ) ∧
      ∃ θ : Quaternion ℝ ≃ₐ[ℝ] Quaternion ℝ, ∀ c ∈ (Pt.ground F).algebra, ((θ c).imJ = 0 ∧ (θ c).imK = 0) ∧
        ∀ γ ∈ inertia o.D, Y.rot γ = J → θ ((Pt.ground F).rot (S.int (π γ)) c) = star (θ c) := by
  let u := Y.hom bot
  have mem (σ) : u σ ∈ pin := normalizer_pin.le (im ▸ Y.mem_normalizer_image (Y.rot_mem σ))
  have onto := ((Y.image_of_bot bot _).symm.trans im).ge
  let N := inertia o.D ⊓ circle.comap u
  have : (circle.comap u).Normal := ⟨fun σ m g => by simpa using (Subgroup.mem_normalizer_iff.1 (mem g) _).1 m⟩
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isCompact_inertia.inter_right (IsClosed.preimage (Y.continuous_hom bot) isClosed_circle))
  let π := ScaledHom.quotient N
  have ker (σ) : π σ = 1 ↔ σ ∈ N := QuotientGroup.eq_one_iff σ
  obtain ⟨F, _, _, S, ψ, q, const⟩ := Q.disc.exists_quot (ScaledHom.surjective_quotient N)
  obtain ⟨Δ, -⟩ := Q.disc.exists_disc q fun a => (const a).1
  have c : Continuous fun σ => (u σ).1.re := Quaternion.continuous_re.comp (Y.continuous_hom bot).subtype_val
  obtain ⟨i, eq, fix⟩ := Q.exists_fixed q const (((c.tendsto 1).eventually_ne (b₂ := 0) (by simp)).mono fun σ n z =>
    (ker σ).2 ⟨z, mem_circle.2 ((mem_pin.1 (mem σ)).resolve_right (n ·.1))⟩)
  have image : Y.image (π : o.D →* o.D ⧸ N).ker = circle := by
    rw [Y.image_of_bot bot, show (π : o.D →* o.D ⧸ N).ker = N from Subgroup.ext ker]
    exact le_antisymm (Subgroup.map_le_iff_le_comap.2 inf_le_right) fun x m =>
      let ⟨σ, z, e⟩ := onto (circle_le_pin m); ⟨σ, ⟨z, show Y.hom bot σ ∈ circle from e ▸ m⟩, e⟩
  have k := Q.obeys y bot
  obtain ⟨-, θ, h⟩ := k.quaternionic (Q.rigid y bot)
  refine ⟨F, _, _, ‹_›, _, _, _, _, S, π, i, eq, ker, fix, ⟨Δ, _, k.push Δ q, (Y.map_H ..).trans image⟩, k.complex (Q.rigid y bot) Δ q image,
    ((Pt.ground Q.N).rot ψ.int).trans θ, fun c n => ?_⟩
  have key {γ} (m : γ ∈ inertia o.D) : θ ((Pt.ground Q.N).rot ψ.int ((Pt.ground F).rot (S.int (π γ)) c)) = (u γ).1⁻¹ * θ ((Pt.ground Q.N).rot ψ.int c) * u γ := by
    have e : (Pt.ground Q.N).comap ψ.int = .ground F := ψ.pt_comp (.id _)
    rw [← Pt.rot_comp (Position.ground_comap_int (S := S) (γ := π γ) ((π.pos_map γ).trans m)) e n, show ψ.int.comp (S.int (π γ)) = (Q.S.int γ).comp ψ.int from
      NHom.ext fun a => (q.comm γ a).symm, Pt.rot_comp e (Position.ground_comap_int m) n]
    exact h γ m _
  simp only [AlgEquiv.trans_apply]
  obtain ⟨γ, m, e : u γ = I⟩ := onto (circle_le_pin I_mem)
  have one := key m
  rw [(ker γ).2 ⟨m, show u γ ∈ circle from e ▸ I_mem⟩, show S.int 1 = .id _ from NHom.ext fun a => 𝒪.ext (S.one_apply a), Pt.rot_id, e, AlgEquiv.coe_refl, id] at one
  generalize θ ((Pt.ground Q.N).rot ψ.int c) = d at one key
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ (ne_zero_of_mem_unit_sphere _)] at one
  have z : d.imJ = 0 ∧ d.imK = 0 := by simp [Quaternion.ext_iff] at one; constructor <;> linarith
  refine ⟨z, fun γ m (e : u γ = J) => ?_⟩
  rw [key m, e, mul_assoc, inv_mul_eq_iff_eq_mul₀ (ne_zero_of_mem_unit_sphere _)]; ext <;> simp [z]

end QuaternionForms.Text.Spins.Compositum
