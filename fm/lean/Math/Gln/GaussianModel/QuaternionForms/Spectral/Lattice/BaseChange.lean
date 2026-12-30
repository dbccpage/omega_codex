import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Measure

namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' R : Type} [VField E] [VField E'] [NRing R] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} {ρ τ : Act R (𝒪 E)} {c : ℝ}

@[simp] theorem measure_toAct (y : R →ᵣ 𝒪 E) : y.toAct.measure = .dirac y.pt := by
  simpa using Measure.map_congr (f := id) (g := fun _ => y.pt)
    (y.toAct.ae_mem_support.mono fun x m => comap_of_support (z := ()) (φ := .id R) m (by simp))

@[simp] theorem measure_smul (g : 𝔖) (ρ : Act R (𝒪 E)) : (g • ρ).measure = ρ.measure := by
  have H := ρ.envelope
  rw [H.agrees.measure_eq_map, Agrees.measure_eq_map (χ := g • H.χ) (φ := H.φ) (by simpa using H.agrees.smul g)]
  congr 1
  refine measure_eq_of_len inferInstance (ae_mem_above (z := g • H.χ) fun c p => ?_) (ae_mem_above H.base) (g • H.χ) fun a p => ?_
  · rw [smul_apply, ← map_smul H.ι, H.base _ (by simpa using p.smul g⁻¹)]; simp [smul_apply]
  · obtain ⟨a, rfl⟩ := MulAction.surjective g a
    simpa using len_pad (smul_apart_smul.1 p)

theorem measure_rescale {y : 𝒪 E →ᵣ 𝒪 E'} (p : 0 < c) (e : ∀ s a, rks s (y a : E') = rks (s / c) (a : E)) :
    (y.toAct.comp ρ).measure = ρ.measure.map (Pt.scale c) := by
  have H := ρ.envelope
  have q := inv_pos.2 p
  have m {R : Type} [NRing R] {c} (p : 0 < c) := (Pt.continuous_scale (R := R) p).measurable
  have t : y.pt.scale c⁻¹ = (NHom.id _).pt := Pt.ext_rks fun s a _ => by simp [Pt.rks_scale q, e, p.ne']
  have k : H.χ.measure = (y.toAct.comp H.χ).measure.map (Pt.scale c⁻¹) := by
    refine measure_eq_of_len (regular_map (Pt.continuous_scale q)) (ae_mem_above H.base) ?_ H.χ fun a p => ?_
    · refine (ae_map_iff (m q).aemeasurable (Pt.isClosed_above _).measurableSet).2 ((ae_mem_support _).mono fun x m => ?_)
      change Pt.comap _ _ = _
      rw [Pt.comap_scale q, comap_of_support (y := y) (z := H.χ) m fun c p => by simp [H.base c p], t]
    · simp only [lintegral_map (Pt.measurable_len a) (m q), Pt.len_scale q, lintegral_const_mul _ (Pt.measurable_len a)]
      rw [← len_pad (by apart)]
      simpa [Pt.len_scale q] using congrArg (·.len (H.χ.pad a)) t.symm
  rw [H.agrees.measure_eq_map, Agrees.measure_eq_map (χ := y.toAct.comp H.χ) (φ := H.φ) (H.agrees.comp_left y.toAct), k, Measure.map_map (by fun_prop) (m q),
    Measure.map_map (m p) ((Pt.measurable_comap _).comp (m q))]
  simp [comp_def, Pt.comap_scale q, Pt.scale_scale p q, p.ne']

@[simp] theorem measure_int_comp (j : E →ᵥ E') (ρ : Act R (𝒪 E)) : (j.int.toAct.comp ρ).measure = ρ.measure := by
  rw [measure_rescale one_pos (by simp), show Pt.scale (R := R) 1 = id from funext (by simp), Measure.map_id]

theorem measure_tensor {q : 𝒪 E} (i : q * q = q) (p : q ⫫ ρ) (e : ∀ a, a ⫫ z → τ a = ρ a * q) : τ.measure = ENNReal.ofReal ‖(q : E)‖ • ρ.measure := by
  obtain ⟨H, k⟩ := exists_envelope p.symm
  obtain ⟨χ, -, h⟩ := (preserves_img_of_apart k.symm).exists_sub i apart_unit apart_unit
  replace h (a) (p : a ⫫ (χ, H.χ, q)) : χ a = H.χ a * q := by
    rw [h (by apart!) (by apart!) (by apart!), (show q ⫫ H.χ a by apart!).comm.eq, mul_assoc, i]
  rw [H.agrees.measure_eq_map, ← Measure.map_smul _ (by fun_prop), measure_eq_map (ρ := χ) (φ := H.φ) (z := (z, ρ, χ, H.χ, q)) fun a p => by
    rw [e a (by apart!), h _ (by apart!), H.apply a (by apart!)]]
  congr 1
  refine measure_eq_of_len (.smul ENNReal.ofReal_ne_top) (ae_mem_above (z := (χ, H.χ, q)) fun c p => ?_)
    (Measure.ae_smul_measure (ae_mem_above H.base) _) (χ, H.χ, q) fun a p => ?_
  · rw [h _ (H.ι.apart p), h 1 one_apart, H.base c (by apart!), mul_assoc]
  · have t : q ⫫ H.χ.pad a := by apart!
    have : χ.pad a = q * H.χ.pad a + (1 - q) * 1 := by rw [t.comm.eq, pad, pad, h a p, h 1 one_apart]; noncomm_ring
    rw [this]; push_cast
    rw [len_mix (mod_cast i) (by simp) (by apart) (by apart), len_pad (by apart!)]; simp

end QuaternionForms.Act
