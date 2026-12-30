import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Forward
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Converse
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Rescaling.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function MeasureTheory

variable {F F' E D : Type} [VField F] [VField F'] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  {S : Scaling F D} {S' : Scaling F' D} {e : Const F →ᵣ 𝒪 E} {x y : Point e} {r : ℝ} {φ : F →ₒ F'}

theorem Scaling.exists_rescale (S : Scaling F D) (h : Scales r φ) (o : Surjective φ) (k : ∀ a, φ a ∈ consts F' ↔ a ∈ consts F) :
    ∃ S' : Scaling F' D, ∀ σ a, S' σ (φ a) = φ (S σ a) := by
  obtain ⟨ψ, i⟩ : ∃ ψ : F' →ₒ F, ∀ a, ψ (φ a) = a := by
    let ψ := RingEquiv.ofBijective φ ⟨φ.injective, o⟩
    have i a : ψ.symm (φ a) = a := ψ.symm_apply_apply a
    exact ⟨⟨ψ.symm, fun g => o.forall.2 fun a => by rw [← map_smul]; simp [-map_smul, i], o.forall.2 (by simp [i])⟩, i⟩
  refine ⟨⟨fun σ => φ.comp ((S σ).comp ψ), ?_, ?_, ?_, ?_, ?_, fun σ e => S.faithful σ fun a => φ.injective (by simpa [i] using e (φ a))⟩, by simp [i]⟩
  all_goals simp +contextual [o.forall, i, k, S.mul_apply, S.const, h.v_map, S.v_apply, mul_left_comm, h.tendstoM_iff, S.continuous]

variable [VComplete F] [VComplete F'] [VComplete E]

theorem DiscComparison.Disc.exists_disc (Δ : DiscComparison.Disc S) : ∃ Δ' : QuaternionForms.Disc S, Δ.Agrees Δ' := Δ.exists_matches.imp fun _ => Matches.agrees

theorem Disc.exists_disc_agrees (Δ : Disc S) : ∃ Δ' : DiscComparison.Disc S, Δ'.Agrees Δ :=
  (DiscComparison.exists_matches Δ (κ := .id _) bijective_id (y := .id F) bijective_id one_pos (NHom.depth_id.trans (by simp)) fun _ _ => rfl).imp
    fun _ h => DiscComparison.Disc.Matches.agrees (inv_one (G := ℝ) ▸ h)

theorem DiscComparison.Disc.Agrees.crossing {Δ : DiscComparison.Disc S} {Δ' : QuaternionForms.Disc S} (h : Δ.Agrees Δ') : Δ.crossing = Δ'.crossing := by
  rw [DiscComparison.Disc.crossing, h] <;> simp [Point.depth, PreDisc.crossing]

theorem DiscComparison.Disc.isGreen_iff (Δ : DiscComparison.Disc S) (h : x.depth ≠ 0) (k : y.depth ≠ 0) {μ : Measure D} : Δ.IsGreen x y μ ↔ μ = Δ.green x y :=
  have g := Δ.exists_matches.choose_spec.isGreen_id h k
  ⟨fun h => h.eq.symm, fun e => e ▸ g.eq ▸ g⟩

theorem DiscComparison.exists_rescale (Δ : QuaternionForms.Disc S) (h : Scales r φ) (o : Surjective φ) (k : ∀ a, φ a ∈ consts F' ↔ a ∈ consts F)
    (c : ∀ σ a, S' σ (φ a) = φ (S σ a)) : ∃ Δ' : DiscComparison.Disc S', Δ'.crossing = Δ.crossing := by
  let κ : Const F →ᵣ Const F' := ⟨φ.toRingHom.restrict (consts F) (consts F') fun a => (k a).2, fun g a => Const.ext (map_smul φ g (a : F))⟩
  let y : Point ((𝒪.ofConst F').comp κ) := ⟨h.int, fun _ => rfl⟩
  have d : h.int.depth ≠ 0 := by simpa using h.pos
  obtain ⟨Δ', m⟩ := exists_matches (S' := S') Δ (κ := κ) (y := y)
    ⟨fun _ _ e => Const.ext (φ.injective (Const.coe_inj.2 e)), fun b => let ⟨a, e⟩ := o b; ⟨.mk a ((k a).1 (e ▸ b.mem)), Const.ext e⟩⟩
    ⟨fun _ _ e => 𝒪.ext (φ.injective (𝒪.coe_inj.2 e)), fun b => let ⟨a, e⟩ := o b; ⟨.mk a (h.v_nonneg_iff.1 (e ▸ b.v_nonneg)), 𝒪.ext e⟩⟩
    h.pos h.depth_int fun σ a => 𝒪.ext (c σ a)
  refine ⟨Δ', ?_⟩
  rw [Disc.crossing, (m.isGreen (x := (Point.id F).map h.int) (z := (Point.id F).map h.int) (x' := .id F') (z' := .id F') (fun _ => rfl) (fun _ => rfl) d d).eq,
    Δ.green_map _ d (by simp), h.depth_int, smul_smul, ← ENNReal.ofReal_mul' h.pos.le, inv_mul_cancel₀ h.pos.ne']
  simp [PreDisc.crossing]

theorem Disc.exists_rescale (Δ : Disc S) (h : Scales r φ) (o : Surjective φ) (k : ∀ a, φ a ∈ consts F' ↔ a ∈ consts F)
    (c : ∀ σ a, S' σ (φ a) = φ (S σ a)) : ∃ Δ' : Disc S', Δ'.crossing = Δ.crossing :=
  let ⟨Δ', e⟩ := DiscComparison.exists_rescale Δ h o k c; let ⟨Δ'', a⟩ := Δ'.exists_disc; ⟨Δ'', a.crossing ▸ e⟩

theorem DiscComparison.Disc.exists_rescale (Δ : DiscComparison.Disc S) (h : Scales r φ) (o : Surjective φ) (k : ∀ a, φ a ∈ consts F' ↔ a ∈ consts F)
    (c : ∀ σ a, S' σ (φ a) = φ (S σ a)) : ∃ Δ' : DiscComparison.Disc S', Δ'.crossing = Δ.crossing :=
  let ⟨Δ', a⟩ := Δ.exists_disc; a.crossing ▸ DiscComparison.exists_rescale Δ' h o k c

end QuaternionForms
