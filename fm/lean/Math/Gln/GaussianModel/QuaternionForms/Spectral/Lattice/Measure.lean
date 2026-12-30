import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Defs
import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Algebra
import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Results
import Gln.GaussianModel.QuaternionForms.Spectral.Baire.Main
import Gln.GaussianModel.QuaternionForms.Spectral.Potential.Main

noncomputable section
namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E E' R R' : Type} [VField E] [VField E'] [NRing R] [NRing R'] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ}
  {ρ τ : Act R (𝒪 E)} {x : Pt R} {a b : R} {ι : 𝒪 E →ᵣ R} {μ ν : Measure (Pt R)}

structure Represents (ρ : Act R (𝒪 E)) (ι : 𝒪 E →ᵣ R) (μ : Measure (Pt R)) : Prop where
  regular : μ.Regular
  above : ∀ᵐ x ∂μ, x ∈ Pt.above ι
  len (a : R) : a ⫫ ρ → len (ρ.pad a : E) = ∫⁻ x, x.len a ∂μ

theorem Represents.map {χ : Act R' (𝒪 E)} {φ : R →ᵣ R'} {ν} (h : χ.Represents (φ.comp ι) ν) (e : (χ.comp φ.toAct).Agrees ρ) :
    ρ.Represents ι (ν.map (Pt.comap φ)) where
  regular := have := h.regular; regular_map (Pt.continuous_comap φ)
  above := (ae_map_iff (by fun_prop) (Pt.isClosed_above ι).measurableSet).2 (h.above.mono fun _ => Pt.comap_mem_above.2)
  len a p := by
    obtain ⟨g, q, k⟩ := e.exists_pad p
    rw [lintegral_map (by fun_prop) (by fun_prop)]; simpa [k] using h.len _ q

theorem Represents.unique [HasConst R] (h : ρ.Represents ι μ) (k : ρ.Represents ι ν) : μ = ν :=
  have := h.regular; have := k.regular
  Pt.measure_ext_len (Pt.anchored_above ι) h.above k.above fun a _ _ =>
    let ⟨g, p⟩ := exists_apart_copy a ρ; by simpa using (h.len _ p).symm.trans (k.len _ p)

theorem Envelope.exists_represents (H : ρ.Envelope) : ∃ ν, H.χ.Represents H.ι ν ∧ ν univ = .ofReal ‖(ρ 1 : E)‖ ∧
    ∀ a, a ⫫ H.χ → ∀ s, lenTo s (H.χ.pad a : E) ≤ ∫ x, x.lenTo s a ∂ν := by
  obtain ⟨f, l⟩ := exists_frame H.χ
  obtain ⟨ν, r, u, a, h⟩ := H.χ.exists_eigenvalues H.serves fun c p => H.base c (l.of_frame p)
  exact ⟨ν, ⟨r, a, fun a p => (h a p).2⟩, H.one ▸ u, fun a p => (h a p).1⟩

theorem isMeasure_measure (ρ : Act R (𝒪 E)) : ρ.IsMeasure ρ.measure := by
  have H := ρ.envelope
  obtain ⟨ν, h, -⟩ := H.exists_represents
  obtain ⟨f, l⟩ := exists_frame (H.χ, ρ)
  exact Classical.epsilon_spec (p := ρ.IsMeasure) ⟨_, H.A, _, inferInstance, H.φ, H.ι, H.χ, ν, f, fun a p => (H.apply a (l.of_frame p)).symm,
    fun c p => H.one ▸ H.base c (apart_prod.1 (l.of_frame p)).1, h.regular, h.above, h.len, rfl⟩

theorem IsMeasure.eq_map (m : ρ.IsMeasure μ) (H : ρ.Envelope) {ν} (h : H.χ.Represents H.ι ν) : μ = ν.map (Pt.comap H.φ) := by
  obtain ⟨A, _, _, φ, ι, τ, ν', z, e, b, r, u, l, rfl⟩ := m
  have o : τ 1 = ρ 1 := by simpa using e 1 one_apart
  have c : ρ.Commutes τ := commutes_of_apart z fun a b p q _ => e a q ▸ (φ.apart p).comm.map τ
  obtain ⟨Q, _, χ, β, α, -, i, eβ, eα⟩ := exists_joint₂ H.χ τ (o.trans H.one.symm) (H.commutes c) apart_unit apart_unit
  have K := χ.envelope
  obtain ⟨κ, k, -⟩ := K.exists_represents
  have key {A : Type} [NRing A] [HasConst A] {τ : Act A (𝒪 E)} {α : A →ᵣ Q} {ι ν} (r : τ.Represents ι ν) (e : (χ.comp α.toAct).Agrees τ)
      (b : ∀ c, c ⫫ (z, τ) → τ (ι c) = c * τ 1) : ν = (κ.map (Pt.comap K.φ)).map (Pt.comap α) := by
    refine r.unique (.map (.map ?_ K.agrees) e)
    rwa [K.hom_eq (y := .id _) (z := (χ, z, τ)) fun c p => ?_]
    rw [NHom.comp_apply, e.apply_hom (by apart!) (by apart!), b c (apart_prod.1 p).2, ← e.one]; simp
  have t : α.comp φ = β.comp H.φ := hom_eq_of_agrees i <| agrees_of_apart (z, χ, τ, H.χ, ρ) fun a p => by
    change χ (α (φ a)) = χ (β (H.φ a))
    rw [eα.apply_hom (by apart!) (by apart!), eβ.apply_hom (by apart!) (by apart!), e a (by apart!), H.apply a (by apart!)]
  rw [key ⟨r, u, l⟩ eα fun c p => o ▸ b c (apart_prod.1 p).1, key h eβ fun c p => H.base c (apart_prod.1 p).2]
  generalize κ.map (Pt.comap K.φ) = κ
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]; simp [comp_def, t]

theorem IsMeasure.eq (m : ρ.IsMeasure μ) : ρ.measure = μ :=
  let ⟨_, h, _⟩ := ρ.envelope.exists_represents; (ρ.isMeasure_measure.eq_map _ h).trans (m.eq_map _ h).symm

instance regular_measure (ρ : Act R (𝒪 E)) : ρ.measure.Regular :=
  let ⟨_, h, _⟩ := ρ.envelope.exists_represents; have := h.regular
  ρ.isMeasure_measure.eq_map _ h ▸ regular_map (Pt.continuous_comap _)

theorem measure_univ (ρ : Act R (𝒪 E)) : ρ.measure univ = .ofReal ‖(ρ 1 : E)‖ := by
  obtain ⟨ν, h, u, -⟩ := ρ.envelope.exists_represents
  rwa [ρ.isMeasure_measure.eq_map _ h, Measure.map_apply (by fun_prop) .univ]

instance finite_measure (ρ : Act R (𝒪 E)) : IsFiniteMeasure ρ.measure := ⟨ρ.measure_univ ▸ ENNReal.ofReal_lt_top⟩
instance probability_measure (ρ : Act R (𝒪 E)) [ρ.Unital] : IsProbabilityMeasure ρ.measure := ⟨by simp [measure_univ]⟩

theorem len_pad (p : a ⫫ ρ) : len (ρ.pad a : E) = ∫⁻ x, x.len a ∂ρ.measure := by
  obtain ⟨ν, h, -⟩ := ρ.envelope.exists_represents
  obtain ⟨g, q, k⟩ := ρ.envelope.agrees.exists_pad p
  rw [ρ.isMeasure_measure.eq_map _ h, lintegral_map (by fun_prop) (by fun_prop)]; simpa [k] using h.len _ q

theorem len_apply [ρ.Unital] (p : a ⫫ ρ) : len (ρ a : E) = ∫⁻ x, x.len a ∂ρ.measure := by simpa using len_pad p

theorem lenTo_pad_le (p : a ⫫ ρ) (s : ℝ) : lenTo s (ρ.pad a : E) ≤ ∫ x, x.lenTo s a ∂ρ.measure := by
  obtain ⟨ν, h, -, l⟩ := ρ.envelope.exists_represents
  obtain ⟨g, q, k⟩ := ρ.envelope.agrees.exists_pad p
  rw [ρ.isMeasure_measure.eq_map _ h, integral_map (by fun_prop) (Pt.continuous_lenTo s a).aestronglyMeasurable]; simpa [k] using l _ q s

theorem measure_eq_map {τ : Act R' (𝒪 E)} {φ : R' →ᵣ R} (e : ∀ a, a ⫫ z → τ a = ρ (φ a)) : τ.measure = ρ.measure.map (Pt.comap φ) := by
  obtain ⟨A, _, c, ψ, ι, χ, ν, w, k, b, r, u, l, m⟩ := ρ.isMeasure_measure
  obtain ⟨f, t⟩ := exists_frame (z, w)
  refine IsMeasure.eq ⟨A, _, c, ψ.comp φ, ι, χ, ν, f, fun a p => ?_, fun c p => ?_, r, u, l, ?_⟩
  · have ⟨p, q⟩ := apart_prod.1 (t.of_frame p); exact e a p ▸ k _ (φ.apart q)
  · simpa [e 1 one_apart] using b c (apart_prod.1 (t.of_frame p)).2
  · rw [m, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

theorem measure_comp_toAct (ρ : Act R (𝒪 E)) (φ : R' →ᵣ R) : (ρ.comp φ.toAct).measure = ρ.measure.map (Pt.comap φ) :=
  measure_eq_map (z := ()) fun _ _ => rfl

theorem measure_congr (e : ∀ a, a ⫫ z → τ a = ρ a) : τ.measure = ρ.measure := (measure_eq_map (φ := .id R) e).trans Measure.map_id

theorem Agrees.measure_eq_map {χ : Act R' (𝒪 E)} {φ : R →ᵣ R'} (e : (χ.comp φ.toAct).Agrees ρ) : ρ.measure = χ.measure.map (Pt.comap φ) :=
  Act.measure_eq_map (z := (χ, ρ)) fun _ p => (e.apply_hom (apart_prod.1 p).1 (apart_prod.1 p).2).symm

theorem Agrees.exists_support {χ : Act R' (𝒪 E)} {φ : R →ᵣ R'} (e : (χ.comp φ.toAct).Agrees ρ) (m : x ∈ ρ.measure.support) :
    ∃ y ∈ χ.measure.support, y.comap φ = x := by rwa [e.measure_eq_map, support_map (by fun_prop)] at m

theorem comap_of_support {φ : R' →ᵣ R} {y : R' →ᵣ 𝒪 E} (m : x ∈ ρ.measure.support) (e : ∀ c, c ⫫ z → ρ (φ c) = y c * ρ 1) : x.comap φ = y.pt := by
  have H := ρ.envelope
  obtain ⟨ν, h, -⟩ := H.exists_represents
  have := h.regular
  rw [ρ.isMeasure_measure.eq_map _ h, support_map (by fun_prop)] at m
  obtain ⟨x, m, rfl⟩ := m
  rw [Pt.comap_comap, H.hom_eq e]
  exact congrArg (Pt.comap y) (ν.support_subset_of_isClosed (Pt.isClosed_above _) h.above m)

theorem support_subset_above {ι : 𝒪 E →ᵣ R} (e : ∀ c, c ⫫ z → ρ (ι c) = c * ρ 1) : ρ.measure.support ⊆ Pt.above ι :=
  fun _ m => comap_of_support (y := .id _) m e

theorem ae_mem_support (ρ : Act R (𝒪 E)) : ∀ᵐ x ∂ρ.measure, x ∈ ρ.measure.support := Measure.support_mem_ae_of_regular
theorem ae_mem_above (e : ∀ c, c ⫫ z → ρ (ι c) = c * ρ 1) : ∀ᵐ x ∂ρ.measure, x ∈ Pt.above ι := ρ.ae_mem_support.mono (support_subset_above e)

theorem measure_eq_of_len [HasConst R] (r : μ.Regular) (m : ∀ᵐ x ∂ρ.measure, x ∈ Pt.above ι) (n : ∀ᵐ x ∂μ, x ∈ Pt.above ι) (z : γ)
    (e : ∀ a, a ⫫ z → len (ρ.pad a : E) = ∫⁻ x, x.len a ∂μ) : ρ.measure = μ :=
  Pt.measure_ext_len (Pt.anchored_above ι) m n fun a _ _ =>
    let ⟨g, p⟩ := exists_apart_copy a (ρ, z); by simpa using (len_pad (apart_prod.1 p).1).symm.trans (e _ (apart_prod.1 p).2)

end QuaternionForms.Act
