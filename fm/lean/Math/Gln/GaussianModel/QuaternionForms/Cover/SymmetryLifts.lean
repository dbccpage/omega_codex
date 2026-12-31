import Gln.GaussianModel.QuaternionForms.Cover.Defs
import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.ValuationTheorems
import Gln.GaussianModel.QuaternionForms.Galois.Correspondence
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology
set_option linter.unusedSectionVars false

variable {F L E D G : Type} [VField F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

section
variable [OpField L] {ρ : OpAction G L} {φ : F →ₒ L} (o : ρ.Over φ)

abbrev _root_.GaussianFoundations.Laurent.OpAction.Over.vField : VField L :=
  let _ := CField.along φ o.constants
  ⟨(o.exists_valuation rfl).choose, (o.exists_valuation rfl).choose_spec.1⟩

def _root_.GaussianFoundations.Laurent.OpAction.Over.vHom : letI := o.vField; F →ᵥ L :=
  letI := o.vField; ⟨φ, (o.exists_valuation rfl).choose_spec.2⟩

end

variable [VField L] {ρ : OpAction G L} {φ : F →ᵥ L} {S : Scaling F D}

theorem _root_.GaussianFoundations.Laurent.OpAction.Over.scales [VComplete F] (o : ρ.Over φ.toOpHom) {τ : L →ₒ E} {t : ℝ} (p : 0 < t)
    (h : ∀ a, v (τ (φ a)) = t * v a) : Scales t τ := ⟨p, fun a => by simpa using o.mul_v_eq τ (.id L) p one_pos h (by simp) a⟩

namespace Covering

theorem tendstoM_scales {α : Type*} {l : Filter α} {τ : α → L →ₒ E} {k : α → ℝ} {t : ℝ} (h : ∀ i, Scales (k i) (τ i)) (c : Tendsto k l (𝓝 t)) (p : 0 < t)
    {x : α → L} (z : TendstoM x l 0) : TendstoM (fun i => τ i (x i)) l 0 := fun s =>
  squeeze_zero' (.of_forall fun _ => rks_nonneg ..) (((tendsto_const_nhds.div c p.ne').eventually_le_const (lt_add_one (s / t))).mono fun i e => by
    simpa [(h i).rks_map] using rks_mono _ e) (z (s / t + 1))

variable (S ρ φ) in
structure Extensible : Prop where
  galois : ρ.Over φ.toOpHom
  exists_lift (σ) : ∃ τ : L →ₒ L, ∀ a, τ (φ a) = φ (S σ a)

@[ext] structure Lift (_ : Extensible ρ φ S) where
  base : D
  hom : L →ₒ L
  map (a) : hom (φ a) = φ (S base a)

namespace Lift
variable {h : Extensible ρ φ S}

theorem surjective (σ : Lift h) : Surjective σ.hom :=
  let ⟨τ, e⟩ := h.exists_lift σ.base⁻¹; h.galois.surjective_of_extends (τ' := τ) (by simp [e, σ.map])

instance instOne : One (Lift h) := ⟨1, .id L, by simp [S.one_apply]⟩
instance instMul : Mul (Lift h) := ⟨fun σ τ => ⟨σ.base * τ.base, τ.hom.comp σ.hom, by simp [map, S.mul_apply]⟩⟩

instance instInv : Inv (Lift h) := ⟨fun σ => ⟨σ.base⁻¹, (σ.hom.exists_inverse σ.surjective).choose, fun a => σ.hom.injective <|
  (DFunLike.congr_fun (σ.hom.exists_inverse σ.surjective).choose_spec.1 _).trans (by simp [map])⟩⟩

instance instGroup : Group (Lift h) := .ofLeftAxioms (fun _ _ _ => Lift.ext (mul_assoc ..) rfl) (fun _ => Lift.ext (one_mul _) rfl)
  fun σ => Lift.ext (inv_mul_cancel _) (σ.hom.exists_inverse σ.surjective).choose_spec.1

variable (σ τ : Lift h) (a : L)

theorem mul_hom : (σ * τ).hom a = τ.hom (σ.hom a) := rfl
@[simp] theorem hom_inv : σ.hom (σ⁻¹.hom a) = a := by rw [← mul_hom, inv_mul_cancel]; rfl
@[simp] theorem inv_hom : σ⁻¹.hom (σ.hom a) = a := by rw [← mul_hom, mul_inv_cancel]; rfl

variable (h) in
def proj : Lift h →* D := .mk' base fun _ _ => rfl

variable (h) in
def ofGal (g : G) : Lift h := ⟨1, ρ g, fun a => by simpa [S.one_apply] using h.galois.fixes g a⟩

theorem exists_ofGal (e : σ.base = 1) : ∃ g, ofGal h g = σ :=
  (h.galois.conjugate (.id L) σ.hom (by ext; simp [map, e, S.one_apply])).imp fun _ k => Lift.ext e.symm k.symm

theorem surjective_base : Surjective (base : Lift h → D) := fun σ => let ⟨τ, e⟩ := h.exists_lift σ; ⟨⟨σ, τ, e⟩, rfl⟩

instance instTopologicalSpace : TopologicalSpace (Lift h) := .induced (fun σ => (σ.base, fun a => toMeas (σ.hom a))) inferInstance

theorem tendsto_iff {α : Type*} {l : Filter α} {f : α → Lift h} {σ} :
    Tendsto f l (𝓝 σ) ↔ Tendsto (fun i => (f i).base) l (𝓝 σ.base) ∧ ∀ a, TendstoM (fun i => (f i).hom a) l (σ.hom a) := by
  rw [nhds_induced, tendsto_comap_iff, Prod.tendsto_iff, tendsto_pi_nhds]; simp only [tendstoM_iff]; rfl

theorem continuous_base : Continuous (base : Lift h → D) := continuous_iff_continuousAt.2 fun _ => (tendsto_iff.1 tendsto_id).1

instance instT2Space : T2Space (Lift h) := .of_injective_continuous (f := fun σ : Lift h => (σ.base, fun a => toMeas (σ.hom a)))
  (fun _ _ e => Lift.ext (congrArg Prod.fst e) (OpHom.ext fun a => toMeas.injective (congrFun (congrArg Prod.snd e) a))) continuous_induced_dom

theorem continuous_ofGal : Continuous (ofGal h) :=
  continuous_iff_continuousAt.2 fun g => tendsto_iff.2 ⟨tendsto_const_nhds, fun a => tendstoM_of_rank ((ρ.continuous a).tendsto g)⟩

variable [VComplete F]

theorem scales : Scales (expo σ.base) σ.hom := h.galois.scales (expPosition_pos _) (by simp [map, S.v_apply])

theorem tendstoM_zero {α : Type*} {l : Filter α} {f : α → Lift h} {d} (c : Tendsto (fun i => (f i).base) l (𝓝 d)) {x : α → L} {a} (k : TendstoM x l a) :
    TendstoM (fun i => (f i).hom (x i - a)) l 0 :=
  tendstoM_scales (fun i => (f i).scales) ((continuous_expMap₂.tendsto _).comp c) (expPosition_pos _) (tendstoM_sub_zero.2 k)

instance instIsTopologicalGroup : IsTopologicalGroup (Lift h) where
  continuous_mul := continuous_iff_continuousAt.2 fun p => by
    have s := tendsto_iff.1 (continuous_fst.tendsto p)
    have t := tendsto_iff.1 (continuous_snd.tendsto p)
    exact tendsto_iff.2 ⟨s.1.mul t.1, fun a => by simpa [mul_hom] using (tendstoM_zero t.1 (s.2 a)).add (t.2 (p.1.hom a))⟩
  continuous_inv := continuous_iff_continuousAt.2 fun σ => by
    have s := tendsto_iff.1 (tendsto_id (x := 𝓝 σ))
    exact tendsto_iff.2 ⟨s.1.inv, fun a => tendstoM_sub_zero.1 (by simpa using (tendstoM_zero (f := fun τ : Lift h => τ⁻¹) s.1.inv (s.2 (σ⁻¹.hom a))).neg)⟩

theorem isProperMap_base : IsProperMap (base : Lift h → D) := isProperMap_iff_ultrafilter.2 ⟨continuous_base, fun U d t => by
  obtain ⟨K, _, Λ, -⟩ := exists_lim U fun _ => L
  obtain ⟨ψ, -, e⟩ := Λ.exists_scales (fun σ : Lift h => σ.scales) ((continuous_expMap₂.tendsto _).comp t) (expPosition_pos _)
  have k a b : ψ a = Λ.emb (fun _ => .id L) b ↔ TendstoM (fun σ : Lift h => σ.hom a) U b := by rw [(e a).2]; exact Λ.eq_iff (e a).1 (.const b)
  obtain ⟨τ, rfl⟩ := surjective_base (h := h) d
  obtain ⟨g, q⟩ := h.galois.conjugate ((Λ.emb fun _ => .id L).toOpHom.comp τ.hom) ψ <| OpHom.ext fun a => (k ..).2 <| by
    simpa only [ValuedFieldHom.coe_toOpHom, OpHom.coe_toRingHom, map] using ((S.continuous a _).comp t).map φ
  exact ⟨ofGal h g * τ, one_mul _, tendsto_iff (f := id) |>.2 ⟨by rwa [← one_mul τ.base] at t, fun a => (k ..).1 (DFunLike.congr_fun q a)⟩⟩⟩

theorem secondCountable [SecondCountableTopology G] (f : ρ.Faithful) : SecondCountableTopology (Lift h) := by
  obtain ⟨T, c, e⟩ := TopologicalSpace.isOpen_iUnion_countable (fun a => {g | ρ g a ≠ a}) fun a => isOpen_ne_fun (ρ.continuous a) continuous_const
  have := c.to_subtype
  let j (σ : Lift h) := (σ.base, fun a : T => toMeas (σ.hom a))
  have k : Continuous j := continuous_base.prodMk (continuous_pi fun a => continuous_iff_continuousAt.2 fun _ => tendstoM_iff.1 ((tendsto_iff.1 tendsto_id).2 a.1))
  have i : Injective j := fun σ τ q => by
    obtain ⟨g, w⟩ := (σ * τ⁻¹).exists_ofGal (mul_inv_eq_one.2 (congrArg Prod.fst q))
    obtain rfl : g = 1 := f g fun a => by_contra fun n => by
      obtain ⟨b, m, n⟩ := mem_iUnion₂.1 (e.ge (mem_iUnion.2 ⟨a, n⟩))
      exact n (show (ofGal h g).hom b = b by rw [w, mul_hom, show σ.hom b = τ.hom b from toMeas.injective (congrFun (congrArg Prod.snd q) ⟨b, m⟩), inv_hom])
    exact mul_inv_eq_one.1 (w.symm.trans (Lift.ext rfl ρ.one_eq))
  have := (IsClosedEmbedding.of_continuous_injective_isClosedMap k i (isProperMap_of_comp_of_t2 k continuous_fst isProperMap_base).isClosedMap).metrizableSpace
  have : SigmaCompactSpace (Lift h) := ⟨fun n => base ⁻¹' compactCovering D n, fun n => isProperMap_base.isCompact_preimage (isCompact_compactCovering D n),
    by rw [← preimage_iUnion, iUnion_compactCovering]; rfl⟩
  let _ := TopologicalSpace.metrizableSpaceMetric (Lift h)
  infer_instance

end QuaternionForms.Covering.Lift
