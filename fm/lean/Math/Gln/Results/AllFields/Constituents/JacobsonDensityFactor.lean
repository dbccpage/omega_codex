import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.InducedEmbeddings
import Gln.Functoriality.Statements.PadicGroups.ParabolicInduction.Exactness

set_option autoImplicit false

open scoped TensorProduct

namespace SectionsAndComplements.Close.Gs.Factor
open PiTensorProduct

theorem sum_smul_tensor_eq_zero {ι : Type} [Fintype ι] {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    {H : ι → Type} [∀ i, Group (H i)] (π : ∀ i, Representation ℂ (H i) (Y i)) (hi : ∀ i, Nontrivial (Y i) ∧
      ∀ W : Submodule ℂ (Y i), (∀ h, ∀ ξ ∈ W, π i h ξ ∈ W) → W = ⊥ ∨ W = ⊤)
    (hs : ∀ i, ∀ T : Module.End ℂ (Y i), (∀ h x, T (π i h x) = π i h (T x)) → ∃ c : ℂ, ∀ x, T x = c • x)
    {κ : Type} (s : Finset κ) (Q : κ → (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ) (p : κ → ⨂[ℂ] i, Y i)
    (hp : ∀ l : ∀ i, H i, ∑ a ∈ s, Q a (map (fun i => π i (l i)) (p a)) = 0) (y) : ∑ a ∈ s, Q a y • p a = 0 := by
  classical
  have key : ∀ A : ∀ i, Module.End ℂ (Y i), ∑ a ∈ s, Q a (map A (p a)) = 0 := fun A => by
    choose S hS using fun a => AutomorphicRepresentationsGL.Lc.loc (p a)
    choose r hr hr' using fun i => SymplecticTransfer.GenericIrreducibility.dens (π i) (hi i).1 (hi i).2 (hs i) (A i) (s.biUnion fun a => S a i)
    rw [Finset.sum_congr rfl fun a ha => congrArg (Q a) (hS a A r fun i x e => hr' i x (Finset.mem_biUnion.2 ⟨a, ha, e⟩))]
    choose c hc using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (hr i)
    obtain rfl : r = _ := funext fun i => (hc i).symm
    have := (mapMultilinear ℂ Y Y).map_sum_finset (fun i a => c i a • π i a) fun i => (c i).support
    simp only [mapMultilinear_apply] at this
    simp only [Finsupp.sum, this, AutomorphicRepresentationsGL.Lc.map_smul', LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun l _ => by rw [← Finset.smul_sum, hp, smul_zero]
  let b := fun i => Module.Basis.ofVectorSpace ℂ (Y i)
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    refine (Basis.piTensorProduct b).forall_coord_eq_zero_iff.1 fun j => ?_
    have e : ∀ p, map (fun i => ((b i).coord (j i)).smulRight (x i)) p =
        (Basis.piTensorProduct b).coord j p • tprod ℂ x := fun p => by
      induction p using PiTensorProduct.induction_on with
      | smul_tprod c y => simp [MultilinearMap.map_smul_univ, smul_smul]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_smul]
    have k := key fun i => ((b i).coord (j i)).smulRight (x i)
    rw [map_sum, ← mul_zero c, ← k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [e, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy, add_zero]

variable {I M : Type} [AddCommGroup I] [Module ℂ I] [AddCommGroup M] [Module ℂ M]

theorem contract {κ : Type} (s : Finset κ) (Q : κ → I →ₗ[ℂ] ℂ) (z : κ → I) (h : ∀ y, ∑ a ∈ s, Q a y • z a = 0) :
    ∑ a ∈ s, Q a (z a) = 0 := by
  obtain ⟨n, l, y, e⟩ := InducedModule.Fsp.coords (s.finite_toSet.image z)
  rw [Finset.sum_congr rfl fun a ha => congrArg (Q a) (e (z a) ⟨a, ha, rfl⟩)]
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← map_zero (l t), ← h (y t), map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem fix_finite {S : Set I} (hS : S.Finite) : ∃ t : Module.End ℂ I, FiniteDimensional ℂ (LinearMap.range t) ∧ ∀ w ∈ S, t w = w := by
  obtain ⟨n, l, y, e⟩ := InducedModule.Fsp.coords hS
  refine ⟨∑ t, (l t).smulRight (y t), ?_, fun w hw => by simpa using (e w hw).symm⟩
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range y)) ?_
  rintro _ ⟨w, rfl⟩
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

def Gen (𝒜 : Set (I →ₗ[ℂ] M)) (f : M) : Prop := ∃ (s : Finset 𝒜) (F : 𝒜 → I), f = ∑ α ∈ s, α.1 (F α)

theorem gen_of_span {𝒜 : Set (I →ₗ[ℂ] M)} {f} (h : f ∈ Submodule.span ℂ {φ | ∃ α ∈ 𝒜, ∃ F, φ = α F}) : Gen 𝒜 f := by
  have : f ∈ LinearMap.range (Finsupp.lsum ℂ fun α : 𝒜 => α.1) := by
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨α, a, F, rfl⟩
    exact ⟨Finsupp.single ⟨α, a⟩ F, by simp⟩
  obtain ⟨x, rfl⟩ := this
  exact ⟨x.support, x, rfl⟩

theorem ext_gen {N : Type} [AddCommGroup N] [Module ℂ N] {𝒜 : Set (I →ₗ[ℂ] M)} (g : ∀ f, Gen 𝒜 f) {A B : M →ₗ[ℂ] N}
    (h : ∀ α ∈ 𝒜, ∀ F, A (α F) = B (α F)) : A = B := LinearMap.ext fun f => by
  obtain ⟨s, F, rfl⟩ := g f
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ => h _ α.2 _

theorem exists_alg (𝒜 : Set (I →ₗ[ℂ] M)) (g : ∀ f, Gen 𝒜 f)
    (w : ∀ (t : Module.End ℂ I) (s : Finset 𝒜) (F : 𝒜 → I), ∑ α ∈ s, α.1 (F α) = 0 → ∑ α ∈ s, α.1 (t (F α)) = 0) :
    ∃ H : Module.End ℂ I →ₐ[ℂ] Module.End ℂ M, ∀ t, ∀ α ∈ 𝒜, ∀ F, H t (α F) = α (t F) := by
  have : ∀ t : Module.End ℂ I, ∃ R : Module.End ℂ M, ∀ α ∈ 𝒜, ∀ F, R (α F) = α (t F) := fun t => by
    obtain ⟨R, hR⟩ := LocalHarmonicAnalysis.Jac.exists_fac (Finsupp.lsum ℂ fun α : 𝒜 => α.1) (Finsupp.lsum ℂ fun α : 𝒜 => α.1 ∘ₗ t)
      fun x hx => w t x.support x hx
    exact ⟨R, fun α a F => by simpa using hR (Finsupp.single ⟨α, a⟩ F)⟩
  choose R hR using this
  refine ⟨AlgHom.ofLinearMap ⟨⟨R, fun a b => ext_gen g fun α m F => ?_⟩, fun c a => ext_gen g fun α m F => ?_⟩
    (ext_gen g fun α m F => hR 1 α m F) (fun a b => ext_gen g fun α m F => ?_), hR⟩
  · simp [hR _ α m]
  · simp [hR _ α m]
  · simp [hR _ α m]

end SectionsAndComplements.Close.Gs.Factor
