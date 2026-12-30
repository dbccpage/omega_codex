import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.SectionCounts.ScalarSections
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.HermitianTwist
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Counts
open Matrix Module Topology
open scoped UpperHalfPlane
variable {S M X ι : Type} [Ring S] [Algebra ℂ S] [AddCommGroup M] [Module S M] [Module ℂ M] [IsScalarTower ℂ S M]

@[simps] def times (g : X → ℂ) : End S (X → M) where
  toFun Φ x := g x • Φ x
  map_add' _ _ := by ext; simp
  map_smul' r _ := by ext; simp [smul_comm r]

section
variable {g g' : X → ℂ} (z : ∀ x, g x ≠ 0 ∨ g' x ≠ 0) (U V : Submodule S (X → M))
include z

theorem koszul_injective : Function.Injective ((times g).prod (-times g') : (X → M) →ₗ[S] _) := (injective_iff_map_eq_zero _).2 fun Φ e =>
  funext fun x => (z x).elim (fun n => by simpa [n] using congr($(e).1 x)) fun n => by simpa [n] using congr($(e).2 x)

theorem koszul_ker : U.prod V ⊓ LinearMap.ker ((times g').coprod (times g)) =
    (U.comap (times g) ⊓ V.comap (times g')).map ((times g).prod (-times g')) := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.2 fun Φ m => ⟨⟨m.1, V.neg_mem m.2⟩, by ext x; simp [smul_comm (g x)]⟩)
  rintro ⟨u, v⟩ ⟨m, e⟩
  have h (x : X) : ∃ w, g x • w = u x ∧ g' x • w = -v x := by
    have e : g' x • u x = g x • -v x := by simpa [add_eq_zero_iff_eq_neg] using congrFun e x
    obtain n | n := z x
    · exact ⟨(g x)⁻¹ • u x, smul_inv_smul₀ n _, by rw [smul_comm, e, inv_smul_smul₀ n]⟩
    · exact ⟨(g' x)⁻¹ • -v x, by rw [smul_comm, ← e, inv_smul_smul₀ n], smul_inv_smul₀ n _⟩
  choose Φ p q using h
  have p : times (S := S) g Φ = u := funext p
  have q : times (S := S) g' Φ = -v := funext q
  exact ⟨Φ, by simpa [p, q] using m⟩

theorem realDim_koszul [HasDim S] [FinDim U] [FinDim V] :
    realDim (U.map (times g') ⊔ V.map (times g)) + realDim (U.comap (times g) ⊓ V.comap (times g')) = realDim U + realDim V := by
  rw [← realDim_prod U V, ← realDim_map_add_realDim_inf_ker ((times g').coprod (times g)) (U.prod V), koszul_ker z, LinearMap.map_coprod_prod,
    realDim_map_of_injective (koszul_injective z)]

theorem finrank_koszul (U V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] :
    finrank ℂ ↥(U.map (times g') ⊔ V.map (times g)) + finrank ℂ ↥(U.comap (times g) ⊓ V.comap (times g')) = finrank ℂ U + finrank ℂ V := by
  let i := U.subtype.prodMap V.subtype
  have r : LinearMap.range i = U.prod V := by simp [i]
  rw [← finrank_prod (M := U), ← ((times g').coprod (times g) ∘ₗ i).finrank_range_add_finrank_ker, LinearMap.range_comp, LinearMap.ker_comp,
    (Submodule.equivMapOfInjective i (U.injective_subtype.prodMap V.injective_subtype) _).finrank_eq, Submodule.map_comap_eq, r, koszul_ker z,
    LinearMap.map_coprod_prod, ← (Submodule.equivMapOfInjective _ (koszul_injective z) _).finrank_eq]

end
variable [Fintype ι] [DecidableEq ι] {K D : Matrix ι ι ℂ} {a a' : ι → ℂ} {g g' φ : (ι → ℂ) → ℂ}

theorem axial_div {τ : ι → ℍ} (h : g ∈ Axial τ K a) (m : g * φ ∈ Axial τ (D + K) a) {x} (n : g x ≠ 0) :
    DifferentiableAt ℂ φ x ∧ ∀ i p, φ (x + Pi.single i (period (τ i) p)) = axisFactor (τ i) (D i i) ((D *ᵥ x) i + 0) p * φ x := by
  refine ⟨((m.1 x).mul ((h.1 x).inv n)).congr_of_eventuallyEq (((h.1 x).continuousAt.eventually_ne n).mono fun y n => by simp [field]), fun i p => ?_⟩
  have e := m.2 i x p
  simp only [Pi.mul_apply, h.2, Matrix.add_apply, add_mulVec, Pi.add_apply, add_assoc, axisFactor_add] at e
  refine mul_left_cancel₀ (mul_ne_zero (axisFactor_ne_zero (τ := τ i) (K i i) ((K *ᵥ x) i + a i) p) n) (e.trans ?_)
  rw [add_zero]
  ring

theorem finiteDimensional_axial {τ : ι → ℍ} (p : IsPolarisation τ D) (c) : FiniteDimensional ℂ (Axial τ D c) :=
  Axial.finiteDimensional fun i => (p.exists_nat i).elim fun d e => ⟨d, e.2⟩

theorem finrank_products {τ : ι → ℍ} (h : g ∈ Axial τ K a) (h' : g' ∈ Axial τ K a') (z : ∀ x, g x ≠ 0 ∨ g' x ≠ 0) (p : IsPolarisation τ D)
    (q : IsPolarisation τ (D + K)) :
    2 * (D + K).det.re - D.det.re ≤ finrank ℂ ↥((Axial τ (D + K) a).map (times g') ⊔ (Axial τ (D + K) a').map (times g)) := by
  have := finiteDimensional_axial p
  have := finiteDimensional_axial q
  have l : (Axial τ (D + K) a).comap (times g) ⊓ (Axial τ (D + K) a').comap (times g') ≤ Axial τ D 0 := fun φ m =>
    have k x := (z x).elim (axial_div h m.1) (axial_div h' m.2)
    ⟨fun x => (k x).1, fun i x => (k x).2 i⟩
  have l := Submodule.finrank_mono l
  have k := finrank_koszul z (Axial τ (D + K) a) (Axial τ (D + K) a')
  rw [q.finrank_twist a, q.finrank_twist a'] at k
  rw [← p.finrank_eq 0, ← q.finrank_eq 0, sub_le_iff_le_add]
  norm_cast
  omega

theorem realDim_products [HasDim S] [FinMod S M] {τ : Bool → ℍ} {f} (h : IsScalar (τ f) K a g) (h' : IsScalar (τ f) K a' g') (z : ∀ x, g x ≠ 0 ∨ g' x ≠ 0)
    (F : Sheaf S M ι τ) (A c) : letI U := fun a => F.sections (A + Pi.single f K) (c + Pi.single f a)
    realDim ((U a).map (times fun x => g' (x f)) ⊔ (U a').map (times fun x => g (x f))) + realDim (F.sections A c) = realDim (U a) + realDim (U a') := by
  rw [← realDim_koszul (fun x => z (x f)) (F.sections ..)]
  congr 2
  exact Submodule.ext fun _ => Sheaf.mem_sections_iff h h' z
