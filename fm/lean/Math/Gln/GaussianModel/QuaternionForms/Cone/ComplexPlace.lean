import Gln.GaussianModel.QuaternionForms.Cone.Main
import Gln.GaussianModel.QuaternionForms.Position.Algebra.Main
import Gln.GaussianModel.QuaternionForms.Cone.StandardRepresentation.FramedLattices

namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Cone Spin
open GaussianFoundations (Flow)
open GaussianFoundations.Lie.S3 (J)
variable {K : Type} [CField K] {α : Translations K Flow.line} [α.Integral] {o₀ : α.Place}

theorem Largest.real {C : o₀.Completion} (T : Largest C) : (Pt.ground C.F).algebra = ⊥ := T.obeys.real T.rigid ((Hat.of _).comp T.M.φ) fun γ m a => by
  simp [T.M.covers.apply_map, show T.M.π γ = 1 from o₀.pos_injective (by simpa using m)]

theorem Largest.quaternionic {C : o₀.Completion} (T : Largest C) : (Pt.ground (Hat T.M.L)).algebra = ⊤ := (T.obeys.quaternionic T.rigid).1

theorem HasSpin.complex (k : α.HasSpin none) (C : o₀.Completion) (h : o₀.IsOver none) : ∃ (F : Type) (_ : VField F) (φ : C.F →ₒ F) (t : ℝ) (τ : F →ₒ F),
    Scales t φ ∧ Involutive τ ∧ τ ≠ .id F ∧ (∀ a, τ a = a ↔ a ∈ range φ) ∧ Nonempty ((Pt.ground F).algebra ≃ₐ[ℝ] ℂ) := by
  obtain ⟨Z, X, κ, _, _, A, form, w, bad⟩ := k
  obtain ⟨o, above⟩ := X.exists_above o₀
  obtain ⟨B⟩ := A.nonempty_completion o
  obtain ⟨Y, y, bot, im⟩ : ∃ Y, B.disc.Obeys Y ∧ Y.H = ⊥ ∧ Y.image (inertia _) = pin := by
    obtain ⟨Y, y, -⟩ := B.disc.exists_obeys
    obtain ⟨D, μ, S, -, e⟩ := A.exists_splits (above.isOver.2 h) B
    have l : Local none (μ none) _ _ := e ▸ B.local (above.isOver.2 h) y
    obtain ⟨g, im⟩ := l.image S A.full
    exact ⟨_, y.conj g⁻¹, by simp [l.bot S A.full A.crossing.choose_spec form w bad, im]⟩
  let u := Y.hom bot
  have mem (σ) : u σ ∈ pin := normalizer_pin.le (im ▸ Y.mem_normalizer_image (Y.rot_mem σ))
  have onto := ((Y.image_of_bot bot _).symm.trans im).ge
  let N := inertia o.D ⊓ circle.comap u
  have : (circle.comap u).Normal := ⟨fun σ ⟨x, m⟩ g => by
    obtain ⟨z, e | e⟩ := mem_pin'.1 (mem g) <;> simp only [Subgroup.mem_comap, u.map_mul, u.map_inv, e, ← m]
    · exact ⟨z * x * z⁻¹, by simp only [map_mul, map_inv]⟩
    · exact ⟨x⁻¹, eq_mul_inv_of_mul_eq (by rw [← mul_assoc, ofCircle_mul_J, inv_inv, mul_assoc, mul_assoc, ← map_mul, ← map_mul, mul_comm x])⟩⟩
  have : CompactSpace N := isCompact_iff_compactSpace.1 (isCompact_inertia.inter_right (IsClosed.preimage (Y.continuous_hom bot) (isCompact_range continuous_ofCircle).isClosed))
  let π := ScaledHom.quotient N
  have ker (σ) : π σ = 1 ↔ σ ∈ N := QuotientGroup.eq_one_iff σ
  obtain ⟨F, _, _, S, ψ, q, const⟩ := B.disc.exists_quot (ScaledHom.surjective_quotient N)
  obtain ⟨Δ, -⟩ := B.disc.exists_disc q fun a => (const a).1
  have comm (σ a) : B.S σ (ψ a) = ψ (S (π σ) a) :=
    congr($(Half.ext_int (φ := (B.S σ).comp ψ.toOpHom) (ψ := ψ.toOpHom.comp (S (π σ))) fun a => congrArg 𝒪.val (q.comm σ a)) a)
  obtain ⟨L, _, T, i, r, e, j, t, c, sc, je, -, eq⟩ := above.exists_covers C.toGerm B.toGerm
  have fix {σ : o.D} (z : pos σ = 0) (a) : B.S σ (j (i a)) = j (i a) := by rw [eq, c.apply_map, show r σ = 1 from o₀.pos_injective (by simpa)]; simp
  have inside {a : B.F} (l : 0 ≤ v a) (f : ∀ σ ∈ N, B.S σ a = a) : a ∈ range ψ.toOpHom :=
    let ⟨b, e⟩ := q.fixed (a := .mk a l) fun σ m => 𝒪.ext (f σ ((ker σ).1 m)); ⟨b, congrArg 𝒪.val e⟩
  obtain ⟨φ, f⟩ := OpHom.exists_factor (j.comp i.toOpHom) ψ.toOpHom (QuaternionForms.Covering.mem_of_int i
    (K := (ConstSubfield.ofRange ψ.toOpHom fun a m => inside (v_const_nonneg m) fun σ _ => B.S.const σ m).preimage j fun _ m => by
      obtain ⟨a, n, rfl⟩ := c.mem_consts.1 m
      exact inside (sc.v_nonneg_iff.2 (v_const_nonneg m)) fun σ m => fix m.1 a)
    fun a => inside (sc.v_nonneg_iff.2 (by simp)) fun σ m => fix m.1 a)
  replace f (a) : ψ (φ a) = j (i a) := f a
  obtain ⟨g, z : pos g = 0, ug : u g = J⟩ := onto (show J ∈ pin from mem_pin'.2 ⟨1, .inr (by simp)⟩)
  refine ⟨F, _, φ, t, S (π g), ⟨sc.pos, fun a => by rw [← ψ.v_map, f, sc.v_map, i.v_map]⟩, fun a => ?_, fun e => ?_, fun a => ⟨fun m => ?_, ?_⟩,
    y.complex ⟨bot, by simpa [im] using span_pin (g := 1)⟩ Δ q ?_⟩
  · rw [← S.mul_apply, ← map_mul, (ker _).2 ⟨mul_mem z z, -1, by simp [ug, GaussianFoundations.Lie.S3.ext_iff]⟩, S.one_apply]
  · obtain ⟨x, e⟩ := ((ker g).1 (S.faithful _ fun a => congr($e a))).2
    simp [ug, GaussianFoundations.Lie.S3.ext_iff] at e
  · have s := Rescale.scales B.F (inv_pos.2 sc.pos)
    obtain ⟨S', k⟩ := B.S.exists_rescale s Rescale.surjective_of (by simp)
    refine (c.fixed_of_dense (S'' := S') (j := sc.toRescale) (x := Rescale.of t⁻¹ (ψ a)) (Rescale.surjective_of.forall.2 fun x r => ?_)
      (fun σ a => (k σ (j a)).trans (congrArg _ (eq σ a))) fun σ one => (k ..).trans (congrArg _ ?_)).imp
        fun b e => ψ.injective ((f b).trans ((Rescale.of t⁻¹).injective e))
    · obtain ⟨a, l⟩ := B.dense x (r / t⁻¹)
      exact ⟨e a, by rwa [Scales.toRescale_apply, ← map_sub, s.le_v_iff, je]⟩
    have p : pos σ = 0 := by rw [← r.pos_map, one, pos_one]
    obtain ⟨x, e | e⟩ := mem_pin'.1 (mem σ)
    · rw [comm, (ker σ).2 ⟨p, x, e.symm⟩, S.one_apply]
    · rw [comm, ← show π g = π σ from QuotientGroup.eq.2 ⟨(inertia o.D).mul_mem ((inertia o.D).inv_mem z) p, x, by simp [ug, e]⟩, m]
  · rintro ⟨a, rfl⟩; exact ψ.injective ((comm ..).symm.trans (by rw [f, fix z]; exact (f a).symm))
  rw [Y.image_of_bot bot, show (π : o.D →* o.D ⧸ N).ker = N from Subgroup.ext ker]
  exact le_antisymm (Subgroup.map_le_iff_le_comap.2 inf_le_right) fun x m =>
    let ⟨σ, z, e⟩ := onto (circle_le_pin m); ⟨σ, ⟨z, show Y.hom bot σ ∈ circle from e ▸ m⟩, e⟩

end QuaternionForms.Translations
