import Gln.Motives.AbelianVarieties.ClassicalResults.Motives.HalfTwist.SchemeStatements

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.HalfTwist₂
open Matrix NumberField Filter Topology
open MainClauses.AbelianCuspForms (Rep GaloisGroup)

section
variable {k : Type} [Field k] {N n d : ℕ} (v : (Fin d → Fin n → k) →ₗ[k] (Fin N → k))

theorem open_ext (hd : 0 < d) (hv : Function.Injective v) {m m' : Matrix (Fin n) (Fin n) k}
    (h : ∀ x : Fin d → Fin n → k, v (fun a => m *ᵥ x a) = v fun a => m' *ᵥ x a) : m = m' :=
  toLin'.injective (LinearMap.ext fun y => congrFun (hv (h fun _ => y)) ⟨0, hd⟩)

theorem open_smul (c : k) (m : Matrix (Fin n) (Fin n) k) (x : Fin d → Fin n → k) :
    v (fun a => (c • m) *ᵥ x a) = c • v fun a => m *ᵥ x a := by
  rw [← map_smul]; congr 1; funext a; rw [smul_mulVec]; rfl

variable [TopologicalSpace k] [IsTopologicalRing k]

theorem open_continuous : Continuous v := by
  have h := (v.comp (LinearEquiv.curry k k (Fin d) (Fin n)).toLinearMap).continuous_on_pi
  have h' : Continuous fun (x : Fin d → Fin n → k) (p : Fin d × Fin n) => x p.1 p.2 := by fun_prop
  exact h.comp h'

theorem open_twist [T2Space k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : G →* Matrix (Fin N) (Fin N) k) (t : G →* Matrix (Fin n) (Fin n) k) (hr : Continuous r) (ht : Continuous t)
    (hd : 0 < d) (hn : 0 < n) (hv : Function.Injective v) (H : Subgroup G) [H.FiniteIndex]
    (h : ∀ δ ∈ H, ∃ c : k, ∀ x, r δ *ᵥ v x = c • v fun a => t δ *ᵥ x a) :
    ∃ c : G → k, Continuous c ∧ ∀ᶠ δ in 𝓝 (1 : G), c δ ≠ 0 ∧ ∀ x, r δ *ᵥ v x = c δ • v fun a => t δ *ᵥ x a := by
  have x0 : v (fun _ _ => 1) ≠ 0 := fun e =>
    one_ne_zero (congrFun (congrFun (hv (e.trans (map_zero v).symm)) ⟨0, hd⟩) ⟨0, hn⟩)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  replace hi : v (fun _ _ => 1) i ≠ 0 := hi
  have cancel (δ : G) (x : Fin d → Fin n → k) : (fun a => t δ *ᵥ t δ⁻¹ *ᵥ x a) = x := by
    funext a; rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  have back (δ : G) (y : Fin N → k) : r δ⁻¹ *ᵥ r δ *ᵥ y = y := by
    rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
  have ne (δ : G) (c : k) (e : ∀ x, r δ *ᵥ v x = c • v fun a => t δ *ᵥ x a) : c ≠ 0 := fun z => x0 (by
    rw [← back δ (v _), e, z, zero_smul, mulVec_zero])
  let c (δ : G) : k := (r δ *ᵥ v fun _ => t δ⁻¹ *ᵥ fun _ => 1) i * (v (fun _ _ => 1) i)⁻¹
  have hc : Continuous c :=
    ((continuous_apply i).comp (hr.matrix_mulVec ((open_continuous v).comp (continuous_pi fun _ =>
      (ht.comp continuous_inv).matrix_mulVec continuous_const)))).mul continuous_const
  let Z : Subgroup G :=
    { carrier := {δ | ∃ c : k, ∀ x, r δ *ᵥ v x = c • v fun a => t δ *ᵥ x a}
      one_mem' := ⟨1, fun x => by simp⟩
      mul_mem' := by
        rintro a b ⟨c, e⟩ ⟨c', e'⟩
        refine ⟨c' * c, fun x => ?_⟩
        simp only [map_mul, ← mulVec_mulVec]
        rw [e', mulVec_smul, e, smul_smul]
      inv_mem' := by
        rintro a ⟨c, e⟩
        refine ⟨c⁻¹, fun x => ?_⟩
        have := e fun j => t a⁻¹ *ᵥ x j
        rw [cancel] at this
        rw [← back a (v fun j => t a⁻¹ *ᵥ x j), this, mulVec_smul, smul_smul, inv_mul_cancel₀ (ne a c e), one_smul] }
  have eq : (Z : Set G) = ⋂ x, {δ | r δ *ᵥ v x = c δ • v fun a => t δ *ᵥ x a} := by
    ext δ
    rw [Set.mem_iInter]
    refine ⟨fun ⟨c', e⟩ x => ?_, fun e => ⟨c δ, e⟩⟩
    have : c δ = c' := by
      have := e fun _ => t δ⁻¹ *ᵥ fun _ => 1
      rw [cancel δ fun _ _ => 1] at this
      simp only [c]
      rw [this, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_right₀ hi]
    exact (e x).trans (by rw [this])
  have : Z.FiniteIndex := Subgroup.finiteIndex_of_le (show H ≤ Z from h)
  have o : IsOpen (Z : Set G) := Z.isOpen_of_isClosed_of_finiteIndex (eq ▸ isClosed_iInter fun x =>
    isClosed_eq (hr.matrix_mulVec continuous_const) (hc.smul ((open_continuous v).comp (continuous_pi fun _ =>
      ht.matrix_mulVec continuous_const))))
  refine ⟨c, hc, ?_⟩
  filter_upwards [o.mem_nhds Z.one_mem] with δ m
  rw [eq, Set.mem_iInter] at m
  exact ⟨ne δ _ m, m⟩
end

section
variable {K : Type} [Field K] {K' : IntermediateField K (AlgebraicClosure K)}
  (iso : AlgebraicClosure K ≃ₐ[K'] AlgebraicClosure K')

def openRes : GaloisGroup K' →* GaloisGroup K := (AlgEquiv.restrictScalarsHom K).comp iso.symm.autCongr.toMonoidHom

theorem openRes_apply (σ : GaloisGroup K') (x) : openRes iso σ x = iso.symm (σ (iso x)) := rfl

theorem openRes_continuous : Continuous (openRes iso) := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one] at hs
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hs
  let b := Module.finBasis K E
  have : ∀ᶠ σ : GaloisGroup K' in 𝓝 1, ∀ i, σ (iso (b i)) = iso (b i) :=
    eventually_all.2 fun i => (stabilizer_isOpen_of_isIntegral (K := K') (iso (b i))).mem_nhds (one_mem _)
  rw [mem_map]
  filter_upwards [this] with σ h
  refine hE ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_)
  have : (openRes iso σ).toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap :=
    b.ext fun i => (openRes_apply iso σ (b i)).trans (by rw [h, iso.symm_apply_apply]; rfl)
  exact LinearMap.congr_fun this ⟨x, hx⟩

theorem openRes_mem (σ : GaloisGroup K') : openRes iso σ ∈ K'.fixingSubgroup :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => (iso.symm.autCongr σ).commutes ⟨x, hx⟩

theorem openRes_onto (σ : K'.fixingSubgroup) : ∃ σ', openRes iso σ' = σ := by
  obtain ⟨σ', h⟩ := iso.symm.autCongr.surjective (K'.fixingSubgroupEquiv σ)
  exact ⟨σ', AlgEquiv.ext fun x => AlgEquiv.congr_fun h x⟩
end

theorem open_iso (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] (h : Algebra.IsAlgebraic L Ω) :
    Nonempty (Ω ≃ₐ[L] AlgebraicClosure L) :=
  have : IsAlgClosure L Ω := ⟨inferInstance, h⟩
  ⟨IsAlgClosure.equiv L _ _⟩

theorem stOpen : StOpen := by
  intro K _ _ K₁ N n d t ρ G v _ _ hd irr hv h
  let r : K₁.fixingSubgroup →* Matrix (Fin N) (Fin N) (PadicAlgCl 2) :=
    (algebraMap ℚ_[2] (PadicAlgCl 2)).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp ρ.toMonoidHom)
  let s : K₁.fixingSubgroup →* Matrix (Fin n) (Fin n) (PadicAlgCl 2) :=
    (Units.coeHom _).comp (t.toMonoidHom.comp K₁.fixingSubgroup.subtype)
  have hr : Continuous r := (Units.continuous_val.comp ρ.continuous).matrix_map (continuous_algebraMap ℚ_[2] (PadicAlgCl 2))
  have hs : Continuous s := Units.continuous_val.comp (t.continuous.comp continuous_subtype_val)
  obtain ⟨c, hc, near⟩ := open_twist v r s hr hs hd (irr ⊤).1 hv G h
  rw [nhds_subtype, eventually_comap] at near
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 near
  obtain ⟨K', _, le, le'⟩ : ∃ K' : IntermediateField K (AlgebraicClosure K), FiniteDimensional K K' ∧ K₁ ≤ K' ∧ E ≤ K' :=
    ⟨K₁ ⊔ E, inferInstance, le_sup_left, le_sup_right⟩
  have nf : NumberField K' := NumberField.of_module_finite K K'
  obtain ⟨iso⟩ := open_iso K' (AlgebraicClosure K) (Algebra.IsAlgebraic.tower_top (K := K) K')
  let q : GaloisGroup K' →* K₁.fixingSubgroup :=
    (openRes iso).codRestrict _ fun σ => IntermediateField.fixingSubgroup_le le (openRes_mem iso σ)
  have hq : Continuous q := (openRes_continuous iso).subtype_mk _
  have key (σ) : c (q σ) ≠ 0 ∧ ∀ x, r (q σ) *ᵥ v x = c (q σ) • v fun a => s (q σ) *ᵥ x a :=
    hE (IntermediateField.fixingSubgroup_le le' (openRes_mem iso σ)) (q σ) rfl
  have key' (σ) (x : Fin d → Fin n → PadicAlgCl 2) : v (fun a => (c (q σ) • s (q σ)) *ᵥ x a) = r (q σ) *ᵥ v x := by
    rw [open_smul, (key σ).2]
  let f : GaloisGroup K' →* Matrix (Fin n) (Fin n) (PadicAlgCl 2) :=
    { toFun σ := c (q σ) • s (q σ)
      map_one' := open_ext v hd hv fun x => by rw [key']; simp only [map_one, one_mulVec]
      map_mul' a b := open_ext v hd hv fun x => by
        simp only [← mulVec_mulVec]
        rw [key', key', key', map_mul, map_mul, mulVec_mulVec] }
  have hf : Continuous f := (hc.comp hq).smul (hs.comp hq)
  let t' : Rep K' 2 n := ⟨f.toHomUnits, Units.continuous_iff.2 ⟨hf, hf.comp continuous_inv⟩⟩
  refine ⟨K', nf, iso, t', fun σ => c (q σ), le, ⟨(irr ⊤).1, fun V hV => ?_⟩, fun σ' σ e => ?_,
    fun σ' => ⟨q σ', fun x => (iso.apply_symm_apply _).symm, key' σ'⟩⟩
  · refine (irr ⟨K'.fixingSubgroup, K'.fixingSubgroup_isOpen⟩).2 V fun σ x hx => ?_
    obtain ⟨σ', e⟩ := openRes_onto iso σ
    have m : (c (q σ') • (t (openRes iso σ')).val) *ᵥ x ∈ V := hV σ' x hx
    rw [smul_mulVec, e] at m
    exact (V.smul_mem_iff (key σ').1).1 m
  · obtain rfl : openRes iso σ' = σ := AlgEquiv.ext fun x => by rw [openRes_apply, e, iso.symm_apply_apply]
    rfl

end AbelianMotives.ClassicalResults₂.HalfTwist₂
