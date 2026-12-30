import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Abel
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.Defs
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.StarShapedExhaustion
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.ClusterValuesTranslates
import Gln.Functoriality.SmallRank.Topology.AlexanderSpanier.EquivariantSection
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsBox)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace CompactCoboundaryClosure
open IntegralDuality.Top CompactSupportChains

section closure
variable {D : Type} [TopologicalSpace D] {A : Type} [AddCommGroup A] {V : Set D} {q : ℕ}

theorem isCompactCoboundary_sub {f g : AlexanderSpanierCochain₂ Unit D A q} (hf : IsCompactCoboundary V q f) (hg : IsCompactCoboundary V q g) : IsCompactCoboundary V q (f - g) :=
  (module_mem_coboundary_iff ℤ).1 (sub_mem ((module_mem_coboundary_iff ℤ).2 hf) ((module_mem_coboundary_iff ℤ).2 hg))

theorem isCompactCoboundary_add {f g : AlexanderSpanierCochain₂ Unit D A q} (hf : IsCompactCoboundary V q f) (hg : IsCompactCoboundary V q g) : IsCompactCoboundary V q (f + g) :=
  (module_mem_coboundary_iff ℤ).1 (add_mem ((module_mem_coboundary_iff ℤ).2 hf) ((module_mem_coboundary_iff ℤ).2 hg))

theorem isCompactCoboundary_zsmul (k : ℤ) {f : AlexanderSpanierCochain₂ Unit D A q} (hf : IsCompactCoboundary V q f) : IsCompactCoboundary V q (k • f) :=
  (module_mem_coboundary_iff ℤ).1 (Submodule.smul_mem _ k ((module_mem_coboundary_iff ℤ).2 hf))

theorem isCompactCoboundary_zero : IsCompactCoboundary V q (0 : AlexanderSpanierCochain₂ Unit D A q) := (module_mem_coboundary_iff ℤ).1 (zero_mem _)

theorem kCyc_sub {f g : AlexanderSpanierCochain₂ Unit D A q} (hf : IsCompactCocycle V q f) (hg : IsCompactCocycle V q g) : IsCompactCocycle V q (f - g) :=
  (module_mem_cocycle_iff ℤ).1 (sub_mem ((module_mem_cocycle_iff ℤ).2 hf) ((module_mem_cocycle_iff ℤ).2 hg))

theorem kCyc_mono {W : Set D} (h : V ⊆ W) {f : AlexanderSpanierCochain₂ Unit D A q} (hf : IsCompactCocycle V q f) : IsCompactCocycle W q f :=
  ⟨hasCompactSupportIn_mono h hf.1, hf.2⟩

theorem kCyc_univ {f : AlexanderSpanierCochain₂ Unit D A q} (hf : IsCompactCocycle V q f) : IsCompactCocycle Set.univ q f := kCyc_mono (Set.subset_univ V) hf

theorem isCompactCoboundary_univ {f : AlexanderSpanierCochain₂ Unit D A q} (hf : IsCompactCoboundary V q f) : IsCompactCoboundary Set.univ q f := isCompactCoboundary_mono (Set.subset_univ V) hf

theorem isCompactCoboundary_smul (Λ : Type) {N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (r : Λ) {f : AlexanderSpanierCochain₂ Unit D N q}
    (hf : IsCompactCoboundary V q f) : IsCompactCoboundary V q (r • f) :=
  (module_mem_coboundary_iff Λ).1 (Submodule.smul_mem _ r ((module_mem_coboundary_iff Λ).2 hf))

theorem kCyc_smul (Λ : Type) {N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] (r : Λ) {f : AlexanderSpanierCochain₂ Unit D N q}
    (hf : IsCompactCocycle V q f) : IsCompactCocycle V q (r • f) :=
  (module_mem_cocycle_iff Λ).1 (Submodule.smul_mem _ r ((module_mem_cocycle_iff Λ).2 hf))

variable {Λ : Type} [CommRing Λ] {n : ℕ}

def evalCocycleFunctional (I : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ) (c : AlexanderSpanierCochain₂ Unit D Λ n) : Λ :=
  if h : c ∈ ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains Λ (Set.univ : Set D)) n then I ⟨c, h⟩ else 0

variable {I : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains Λ (Set.univ : Set D)) n →ₗ[Λ] Λ} {c g : AlexanderSpanierCochain₂ Unit D Λ n}

theorem ev_eq (h : c ∈ ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains Λ (Set.univ : Set D)) n) : evalCocycleFunctional I c = I ⟨c, h⟩ := dif_pos h

theorem ev_sub (hc : IsCompactCocycle Set.univ n c) (hg : IsCompactCocycle Set.univ n g) : evalCocycleFunctional I (c - g) = evalCocycleFunctional I c - evalCocycleFunctional I g := by
  rw [ev_eq (ring_mem_cocycle_iff.2 (kCyc_sub hc hg)), ev_eq (ring_mem_cocycle_iff.2 hc), ev_eq (ring_mem_cocycle_iff.2 hg), ← map_sub]; rfl

theorem ev_smul (r : Λ) (hc : IsCompactCocycle Set.univ n c) : evalCocycleFunctional I (r • c) = r * evalCocycleFunctional I c := by
  rw [ev_eq (ring_mem_cocycle_iff.2 (kCyc_smul Λ r hc)), ev_eq (ring_mem_cocycle_iff.2 hc), ← smul_eq_mul, ← map_smul]; rfl

variable {e : D ≃ₜ (Fin n → ℝ)}

theorem evalI_eq_zero_of_isCompactCoboundary (hI : ArithmeticGroupCohomology.Top.IsOrientation e I) (hc : IsCompactCocycle Set.univ n c) (hb : IsCompactCoboundary Set.univ n c) : evalCocycleFunctional I c = 0 := by
  rw [ev_eq (ring_mem_cocycle_iff.2 hc)]; exact hI.coboundaryEqZero₂ c _ (ring_mem_coboundary_iff.2 hb)

theorem ev_inj (hI : ArithmeticGroupCohomology.Top.IsOrientation e I) (hV : IsBox e V) (hc : IsCompactCocycle V n c) (h0 : evalCocycleFunctional I c = 0) : IsCompactCoboundary V n c := by
  rw [ev_eq (ring_mem_cocycle_iff.2 (kCyc_univ hc))] at h0
  exact ring_mem_coboundary_iff.1 (hI.inj V hV c _ (ring_mem_compact_iff.2 hc.1) h0)

theorem ev_gen (hI : ArithmeticGroupCohomology.Top.IsOrientation e I) (hV : IsBox e V) : ∃ g : AlexanderSpanierCochain₂ Unit D Λ n, IsCompactCocycle V n g ∧ evalCocycleFunctional I g = 1 := by
  obtain ⟨c, hc, hcV, h1⟩ := hI.sur V hV
  exact ⟨c, ⟨ring_mem_compact_iff.1 hcV, (ring_mem_cocycle_iff.1 hc).2⟩, by rw [ev_eq hc]; exact h1⟩

theorem ev_dec (hI : ArithmeticGroupCohomology.Top.IsOrientation e I) (hV : IsBox e V) (hg : IsCompactCocycle V n g) (hg1 : evalCocycleFunctional I g = 1) (hc : IsCompactCocycle V n c) :
    IsCompactCoboundary V n (c - evalCocycleFunctional I c • g) := by
  refine ev_inj hI hV (kCyc_sub hc (kCyc_smul Λ _ hg)) ?_
  rw [ev_sub (kCyc_univ hc) (kCyc_univ (kCyc_smul Λ _ hg)), ev_smul _ (kCyc_univ hg), hg1, mul_one, sub_self]
end closure

section SquareZeroExtension
@[instance_reducible] def opMod (N : Type) [AddCommGroup N] : Module ℤᵐᵒᵖ N :=
  Module.compHom N (RingEquiv.toOpposite ℤ).symm.toRingHom
attribute [local instance] opMod
theorem opCen (N : Type) [AddCommGroup N] : IsCentralScalar ℤ N := ⟨fun _ _ => rfl⟩
attribute [local instance] opCen

abbrev IntSquareZeroExt (N : Type) [AddCommGroup N] : Type := TrivSqZeroExt ℤ N

variable {D : Type} [TopologicalSpace D] {N : Type} [AddCommGroup N] {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)} {V : Set D}

def squareZeroInl : ℤ →+ IntSquareZeroExt N := (TrivSqZeroExt.inlHom ℤ N).toAddMonoidHom
def squareZeroInr₂ : N →+ IntSquareZeroExt N := (TrivSqZeroExt.inrHom ℤ N).toAddMonoidHom
def squareZeroFst₂ : IntSquareZeroExt N →+ ℤ := ⟨⟨TrivSqZeroExt.fst, TrivSqZeroExt.fst_zero⟩, TrivSqZeroExt.fst_add⟩
def squareZeroSnd₂ : IntSquareZeroExt N →+ N := (TrivSqZeroExt.sndHom ℤ N).toAddMonoidHom
def intMultiplesHom (v : N) : ℤ →+ N := zmultiplesHom N v

theorem intMultiplesHom_apply (v : N) (k : ℤ) : intMultiplesHom v k = k • v := rfl

theorem snd_mul_inr (a : IntSquareZeroExt N) (y : N) : (a * TrivSqZeroExt.inr y).snd = a.fst • y := by
  rw [TrivSqZeroExt.snd_mul]; simp

theorem snd_mul_inl (b : IntSquareZeroExt N) (k : ℤ) : (b * TrivSqZeroExt.inl k).snd = k • b.snd := by
  rw [TrivSqZeroExt.snd_mul]; simp

theorem snd_inr_mul (v : N) (a : IntSquareZeroExt N) : (TrivSqZeroExt.inr v * a).snd = a.fst • v := by
  rw [TrivSqZeroExt.snd_mul]; simp

variable {IZ : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains ℤ (Set.univ : Set D)) n →ₗ[ℤ] ℤ}
  {IR : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains (IntSquareZeroExt N) (Set.univ : Set D)) n →ₗ[IntSquareZeroExt N] IntSquareZeroExt N}
  {cV : AlexanderSpanierCochain₂ Unit D ℤ n} {g : AlexanderSpanierCochain₂ Unit D (IntSquareZeroExt N) n}

def aGen (IR : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains (IntSquareZeroExt N) (Set.univ : Set D)) n →ₗ[IntSquareZeroExt N] IntSquareZeroExt N) (cV : AlexanderSpanierCochain₂ Unit D ℤ n) : IntSquareZeroExt N :=
  evalCocycleFunctional IR (cochainCoefficientMap (squareZeroInl (N := N)) cV)

theorem key_snd (a b : IntSquareZeroExt N) (haa : a.fst * a.fst = 1) (y : N) (z : IntSquareZeroExt N) (k : ℤ) :
    a.fst • (a * (TrivSqZeroExt.inr y - b * z) - b * (TrivSqZeroExt.inl k - a * z)).snd =
      y - k • (a.fst • b.snd) := by
  have r1 : a * (TrivSqZeroExt.inr y - b * z) - b * (TrivSqZeroExt.inl k - a * z) =
      a * TrivSqZeroExt.inr y - b * TrivSqZeroExt.inl k := by ring
  rw [r1, TrivSqZeroExt.snd_sub, snd_mul_inr, snd_mul_inl, smul_sub, smul_smul, haa, one_smul, smul_comm]

theorem generator_fst_mul_self_eq_one (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hV : IsBox e V) (hcV : IsCompactCocycle V n cV)
    (h1 : evalCocycleFunctional IZ cV = 1) (hg : IsCompactCocycle V n g) (hg1 : evalCocycleFunctional IR g = 1) : (aGen IR cV).fst * (aGen IR cV).fst = 1 := by
  have h := isCompactCoboundary_cochainCoefficientMap squareZeroFst₂ (ev_dec hR hV hg hg1 (kCyc_cmap squareZeroInl hcV))
  have e1 : cochainCoefficientMap squareZeroFst₂ (cochainCoefficientMap squareZeroInl cV - aGen IR cV • g) = cV - (aGen IR cV).fst • cochainCoefficientMap squareZeroFst₂ g := by
    funext σ x; simp [cochainCoefficientMap, squareZeroFst₂, squareZeroInl, aGen, TrivSqZeroExt.fst_mul]
  change IsCompactCoboundary V n (cochainCoefficientMap squareZeroFst₂ (cochainCoefficientMap squareZeroInl cV - aGen IR cV • g)) at h
  rw [e1] at h
  have hz : IsCompactCocycle V n (cV - (aGen IR cV).fst • cochainCoefficientMap squareZeroFst₂ g) := kCyc_sub hcV (kCyc_smul ℤ _ (kCyc_cmap squareZeroFst₂ hg))
  have h0 := evalI_eq_zero_of_isCompactCoboundary hZ (kCyc_univ hz) (isCompactCoboundary_univ h)
  rw [ev_sub (kCyc_univ hcV) (kCyc_univ (kCyc_smul ℤ _ (kCyc_cmap squareZeroFst₂ hg))), ev_smul _ (kCyc_univ (kCyc_cmap squareZeroFst₂ hg)), h1,
    sub_eq_zero] at h0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h0.symm with h2 | h2 <;> rw [h2] <;> norm_num

theorem decomp (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hV : IsBox e V) (hcV : IsCompactCocycle V n cV)
    (h1 : evalCocycleFunctional IZ cV = 1) (hg : IsCompactCocycle V n g) (hg1 : evalCocycleFunctional IR g = 1) {c : AlexanderSpanierCochain₂ Unit D N n} (hc : IsCompactCocycle V n c) :
    ∃ v : N, IsCompactCoboundary V n (c - cochainCoefficientMap (intMultiplesHom v) cV) := by
  have haa := generator_fst_mul_self_eq_one hZ hR hV hcV h1 hg hg1
  set a := aGen IR cV
  set b := evalCocycleFunctional IR (cochainCoefficientMap squareZeroInr₂ c)
  have hb := ev_dec hR hV hg hg1 (kCyc_cmap squareZeroInr₂ hc)
  have ha := ev_dec hR hV hg hg1 (kCyc_cmap (squareZeroInl (N := N)) hcV)
  have h3 := isCompactCoboundary_zsmul a.fst (isCompactCoboundary_cochainCoefficientMap squareZeroSnd₂ (isCompactCoboundary_sub (isCompactCoboundary_smul (IntSquareZeroExt N) a hb) (isCompactCoboundary_smul (IntSquareZeroExt N) b ha)))
  refine ⟨a.fst • b.snd, ?_⟩
  convert h3 using 1
  funext σ x
  exact (key_snd a b haa (c σ x) (g σ x) (cV σ x)).symm

theorem inr_zsmul (v : N) (k : ℤ) :
    (TrivSqZeroExt.inr (k • v) : IntSquareZeroExt N) = TrivSqZeroExt.inr v * TrivSqZeroExt.inl k := by
  ext
  · simp
  · rw [snd_inr_mul]; simp

theorem uniq (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hV : IsBox e V) (hcV : IsCompactCocycle V n cV)
    (h1 : evalCocycleFunctional IZ cV = 1) (hg : IsCompactCocycle V n g) (hg1 : evalCocycleFunctional IR g = 1) {v : N} (hv : IsCompactCoboundary Set.univ n (cochainCoefficientMap (intMultiplesHom v) cV)) :
    v = 0 := by
  have haa := generator_fst_mul_self_eq_one hZ hR hV hcV h1 hg hg1
  have hv' := isCompactCoboundary_cochainCoefficientMap squareZeroInr₂ hv
  have e1 : cochainCoefficientMap squareZeroInr₂ (cochainCoefficientMap (intMultiplesHom v) cV) = (TrivSqZeroExt.inr v : IntSquareZeroExt N) • cochainCoefficientMap (squareZeroInl (N := N)) cV := by
    funext σ x
    exact inr_zsmul v (cV σ x)
  rw [e1] at hv'
  have h0 := evalI_eq_zero_of_isCompactCoboundary hR (kCyc_smul (IntSquareZeroExt N) _ (kCyc_univ (kCyc_cmap (squareZeroInl (N := N)) hcV))) hv'
  rw [ev_smul _ (kCyc_univ (kCyc_cmap (squareZeroInl (N := N)) hcV))] at h0
  have h2 := congrArg TrivSqZeroExt.snd h0
  rw [snd_inr_mul, TrivSqZeroExt.snd_zero] at h2
  have h3 : v = (aGen IR cV).fst • (aGen IR cV).fst • v := by rw [smul_smul, haa, one_smul]
  rw [h3]; unfold aGen; rw [h2, smul_zero]
end SquareZeroExtension

end CompactCoboundaryClosure
end IntegralDuality
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsBox)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace ModuleOrientationFunctional
open IntegralDuality.Top CompactSupportChains CompactCoboundaryClosure
attribute [local instance] CompactCoboundaryClosure.opMod CompactCoboundaryClosure.opCen

section fun_def
variable {D : Type} [TopologicalSpace D] {N : Type} [AddCommGroup N] {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)}
  {IZ : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains ℤ (Set.univ : Set D)) n →ₗ[ℤ] ℤ}
  {IR : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains (IntSquareZeroExt N) (Set.univ : Set D)) n →ₗ[IntSquareZeroExt N] IntSquareZeroExt N}
  {cU : AlexanderSpanierCochain₂ Unit D ℤ n} {gU : AlexanderSpanierCochain₂ Unit D (IntSquareZeroExt N) n}

def OrientationCoefficient (cU : AlexanderSpanierCochain₂ Unit D ℤ n) (c : AlexanderSpanierCochain₂ Unit D N n) : N :=
  if h : ∃ v : N, IsCompactCoboundary Set.univ n (c - cochainCoefficientMap (intMultiplesHom v) cU) then Classical.choose h else 0

theorem sub_map_intMultiplesHom_sub (c : AlexanderSpanierCochain₂ Unit D N n) (v w : N) :
    (c - cochainCoefficientMap (intMultiplesHom w) cU) - (c - cochainCoefficientMap (intMultiplesHom v) cU) = cochainCoefficientMap (intMultiplesHom (v - w)) cU := by
  funext σ x; simp only [cochainCoefficientMap, Pi.sub_apply, intMultiplesHom_apply, smul_sub]; abel

theorem orientationCoefficient_eq (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1)
    (hg : IsCompactCocycle Set.univ n gU) (hg1 : evalCocycleFunctional IR gU = 1) {c : AlexanderSpanierCochain₂ Unit D N n} {v : N}
    (hv : IsCompactCoboundary Set.univ n (c - cochainCoefficientMap (intMultiplesHom v) cU)) : OrientationCoefficient cU c = v := by
  have hex : ∃ v : N, IsCompactCoboundary Set.univ n (c - cochainCoefficientMap (intMultiplesHom v) cU) := ⟨v, hv⟩
  rw [OrientationCoefficient, dif_pos hex]
  have hw := Classical.choose_spec hex
  have h2 := isCompactCoboundary_sub hw hv
  rw [sub_map_intMultiplesHom_sub] at h2
  have := uniq hZ hR (Or.inl rfl) hcU h1 hg hg1 h2
  exact (sub_eq_zero.1 this).symm

theorem orientationCoefficient_spec (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1)
    (hg : IsCompactCocycle Set.univ n gU) (hg1 : evalCocycleFunctional IR gU = 1) {c : AlexanderSpanierCochain₂ Unit D N n} (hc : IsCompactCocycle Set.univ n c) :
    IsCompactCoboundary Set.univ n (c - cochainCoefficientMap (intMultiplesHom (OrientationCoefficient cU c)) cU) := by
  obtain ⟨v, hv⟩ := decomp hZ hR (Or.inl rfl) hcU h1 hg hg1 hc
  rwa [orientationCoefficient_eq hZ hR hcU h1 hg hg1 hv]

variable {Λ : Type} [CommRing Λ] [Module Λ N]

def OrientationFunctional (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1)
    (hg : IsCompactCocycle Set.univ n gU) (hg1 : evalCocycleFunctional IR gU = 1) : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N where
  toFun c := OrientationCoefficient cU c.1
  map_add' c d := by
    refine orientationCoefficient_eq hZ hR hcU h1 hg hg1 ?_
    have h := isCompactCoboundary_add (orientationCoefficient_spec hZ hR hcU h1 hg hg1 ((module_mem_cocycle_iff Λ).1 c.2)) (orientationCoefficient_spec hZ hR hcU h1 hg hg1 ((module_mem_cocycle_iff Λ).1 d.2))
    convert h using 1
    funext σ x; simp only [cochainCoefficientMap, Submodule.coe_add, Pi.add_apply, Pi.sub_apply, intMultiplesHom_apply, smul_add]; abel
  map_smul' r c := by
    refine orientationCoefficient_eq hZ hR hcU h1 hg hg1 ?_
    have h := isCompactCoboundary_smul Λ r (orientationCoefficient_spec hZ hR hcU h1 hg hg1 ((module_mem_cocycle_iff Λ).1 c.2))
    convert h using 1
    funext σ x
    simp only [cochainCoefficientMap, Submodule.coe_smul, Pi.smul_apply, Pi.sub_apply, intMultiplesHom_apply, RingHom.id_apply, smul_sub]
    rw [smul_comm]

theorem Ifun_eq_orientationCoefficient (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1)
    (hg : IsCompactCocycle Set.univ n gU) (hg1 : evalCocycleFunctional IR gU = 1) (c : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) :
    OrientationFunctional hZ hR hcU h1 hg hg1 c = OrientationCoefficient cU c.1 := rfl
end fun_def

section OrientationNaturality
variable {D : Type} [TopologicalSpace D] {N : Type} [AddCommGroup N] {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)}
  {IZ : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains ℤ (Set.univ : Set D)) n →ₗ[ℤ] ℤ}
  {IR : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains (IntSquareZeroExt N) (Set.univ : Set D)) n →ₗ[IntSquareZeroExt N] IntSquareZeroExt N}
  {cU : AlexanderSpanierCochain₂ Unit D ℤ n} {gU : AlexanderSpanierCochain₂ Unit D (IntSquareZeroExt N) n} {Λ : Type} [CommRing Λ] [Module Λ N]

theorem cm_sub {A B : Type} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B) {q : ℕ} (f g : AlexanderSpanierCochain₂ Unit D A q) :
    cochainCoefficientMap φ (f - g) = cochainCoefficientMap φ f - cochainCoefficientMap φ g := by
  funext σ x; simp [cochainCoefficientMap]

theorem snd_inr_cm {q : ℕ} (c : AlexanderSpanierCochain₂ Unit D N q) : cochainCoefficientMap squareZeroSnd₂ (cochainCoefficientMap (squareZeroInr₂ (N := N)) c) = c := rfl

theorem sub_map_intMultiplesHom_zero (c : AlexanderSpanierCochain₂ Unit D N n) : c - cochainCoefficientMap (intMultiplesHom 0) cU = c := by
  funext σ x; simp [cochainCoefficientMap, intMultiplesHom_apply]

theorem isCompactCoboundary_of_squareZeroInr {V : Set D} {q : ℕ} {c : AlexanderSpanierCochain₂ Unit D N q} (h : IsCompactCoboundary V q (cochainCoefficientMap (squareZeroInr₂ (N := N)) c)) : IsCompactCoboundary V q c := by
  have := isCompactCoboundary_cochainCoefficientMap squareZeroSnd₂ h; rwa [snd_inr_cm] at this

theorem isOri_fun (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1)
    (hg : IsCompactCocycle Set.univ n gU) (hg1 : evalCocycleFunctional IR gU = 1) : IsBoxOrientation e (OrientationFunctional (Λ := Λ) hZ hR hcU h1 hg hg1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hv
    rw [Ifun_eq_orientationCoefficient]
    have hzc := (module_mem_cocycle_iff Λ).1 hc
    have hv' : cochainCoefficientMap (squareZeroInr₂ (N := N)) c ∈ ArithmeticGroupCohomology.Top.locallyZeroCochains (IntSquareZeroExt N) (Set.univ : Set D) n := fun p hp => by
      filter_upwards [hv p hp] with x h; simp [cochainCoefficientMap, h]
    have h0 := hR.vanish _ (ring_mem_cocycle_iff.2 (kCyc_cmap squareZeroInr₂ hzc)) hv'
    rw [← ev_eq] at h0
    refine orientationCoefficient_eq hZ hR hcU h1 hg hg1 ?_
    rw [sub_map_intMultiplesHom_zero]
    exact isCompactCoboundary_of_squareZeroInr (ev_inj hR (Or.inl rfl) (kCyc_cmap squareZeroInr₂ hzc) h0)
  · intro c hc hb
    rw [Ifun_eq_orientationCoefficient]
    refine orientationCoefficient_eq hZ hR hcU h1 hg hg1 ?_
    rw [sub_map_intMultiplesHom_zero]
    exact (module_mem_coboundary_iff Λ).1 hb
  · intro V hV q hq c hc
    have h := hR.other V hV q hq (ring_mem_cocycle_iff.2 (kCyc_cmap squareZeroInr₂ ((module_mem_cocycle_iff Λ).1 hc)))
    exact (module_mem_coboundary_iff Λ).2 (isCompactCoboundary_of_squareZeroInr (ring_mem_coboundary_iff.1 h))
  · intro V hV c hc hcV h0
    rw [Ifun_eq_orientationCoefficient] at h0
    obtain ⟨cV, hcV', hcV1⟩ := ev_gen hZ hV
    obtain ⟨gV, hgV, hgV1⟩ := ev_gen hR hV
    have hzc : IsCompactCocycle V n c := ⟨(module_mem_compact_iff Λ).1 hcV, ((module_mem_cocycle_iff Λ).1 hc).2⟩
    obtain ⟨w, hw⟩ := decomp hZ hR hV hcV' hcV1 hgV hgV1 hzc
    have hd : IsCompactCoboundary Set.univ n (cV - cU) := ev_inj hZ (Or.inl rfl) (kCyc_sub (kCyc_univ hcV') hcU)
      (by rw [ev_sub (kCyc_univ hcV') hcU, hcV1, h1, sub_self])
    have h2 : IsCompactCoboundary Set.univ n (c - cochainCoefficientMap (intMultiplesHom w) cU) := by
      have := isCompactCoboundary_add (isCompactCoboundary_univ hw) (isCompactCoboundary_cochainCoefficientMap (intMultiplesHom w) hd)
      convert this using 1
      rw [cm_sub]; abel
    rw [orientationCoefficient_eq hZ hR hcU h1 hg hg1 h2] at h0
    rw [h0] at hw
    rw [sub_map_intMultiplesHom_zero] at hw
    exact (module_mem_coboundary_iff Λ).2 hw
  · intro V hV v
    obtain ⟨cV, hcV', hcV1⟩ := ev_gen hZ hV
    have hz : IsCompactCocycle V n (cochainCoefficientMap (intMultiplesHom v) cV) := kCyc_cmap _ hcV'
    refine ⟨cochainCoefficientMap (intMultiplesHom v) cV, (module_mem_cocycle_iff Λ).2 (kCyc_univ hz), (module_mem_compact_iff Λ).2 hz.1, ?_⟩
    rw [Ifun_eq_orientationCoefficient]
    refine orientationCoefficient_eq hZ hR hcU h1 hg hg1 ?_
    have hd : IsCompactCoboundary Set.univ n (cV - cU) := ev_inj hZ (Or.inl rfl) (kCyc_sub (kCyc_univ hcV') hcU)
      (by rw [ev_sub (kCyc_univ hcV') hcU, hcV1, h1, sub_self])
    rw [← cm_sub]
    exact isCompactCoboundary_cochainCoefficientMap _ hd

theorem nat_fun (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1)
    (hg : IsCompactCocycle Set.univ n gU) (hg1 : evalCocycleFunctional IR gU = 1) (u : Module.End Λ N) (c c' : AlexanderSpanierCochain₂ Unit D N n)
    (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) (hc' : c' ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n)
    (hu : ∀ σ x, c' σ x = u (c σ x)) :
    OrientationFunctional hZ hR hcU h1 hg hg1 ⟨c', hc'⟩ = u (OrientationFunctional hZ hR hcU h1 hg hg1 ⟨c, hc⟩) := by
  rw [Ifun_eq_orientationCoefficient, Ifun_eq_orientationCoefficient]
  refine orientationCoefficient_eq hZ hR hcU h1 hg hg1 ?_
  have h := isCompactCoboundary_cochainCoefficientMap u.toAddMonoidHom (orientationCoefficient_spec hZ hR hcU h1 hg hg1 ((module_mem_cocycle_iff Λ).1 hc))
  convert h using 1
  funext σ x
  simp [cochainCoefficientMap, hu, intMultiplesHom_apply, map_sub, map_zsmul]
end OrientationNaturality

end ModuleOrientationFunctional
end IntegralDuality
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ConeContraction
variable {D D' Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]
variable (Λ) in
def dd (n : ℕ) (g : (Fin n → D) → N) : (Fin (n + 1) → D) → N :=
  fun x => ∑ i : Fin (n + 1), (-1 : Λ) ^ (i : ℕ) • g fun j => x (i.succAbove j)
def con {n : ℕ} (a : D) (g : (Fin (n + 1) → D) → N) : (Fin n → D) → N := fun y => g (Fin.cons a y)

theorem tupleCoboundary_cons (n : ℕ) (g : (Fin (n + 1) → D) → N) (a : D) (y : Fin (n + 1) → D) :
    dd Λ (n + 1) g (Fin.cons a y) = g y - dd Λ n (con a g) y := by
  unfold dd con
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (fun j => (Fin.cons a y : Fin (n + 2) → D) (i.succ.succAbove j)) =
        Fin.cons a fun j => y (i.succAbove j) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp [Fin.succ_succAbove_succ]
    rw [h]; simp [pow_succ]

theorem cone_tupleCoboundary (n : ℕ) (g : (Fin (n + 1) → D) → N) (a : D) :
    con a (dd Λ (n + 1) g) = g - dd Λ n (con a g) := by
  funext y; exact tupleCoboundary_cons n g a y

theorem tupleCoboundary_sub (n : ℕ) (g k : (Fin n → D) → N) : dd Λ n (g - k) = dd Λ n g - dd Λ n k := by
  funext x; simp [dd, smul_sub, Finset.sum_sub_distrib]

theorem tupleCoboundary_zero (n : ℕ) : dd Λ n (0 : (Fin n → D) → N) = 0 := by
  funext x; simp [dd]

theorem tupleCoboundary_degree_zero (k : (Fin 0 → D) → N) (w : Fin 1 → D) (z : Fin 0 → D) : dd Λ 0 k w = k z := by
  have h : ∀ y : Fin 0 → D, k y = k z := fun y => by rw [Subsingleton.elim y z]
  simp only [dd, Finset.univ_unique, Finset.sum_singleton]
  simp
  exact h _

def pullbackEntries {n : ℕ} (u : D' → D) (g : (Fin n → D) → N) : (Fin n → D') → N := fun x => g fun i => u (x i)
variable (Λ) in
def pr (u v : D' → D) (n : ℕ) (g : (Fin (n + 1) → D) → N) : (Fin n → D') → N :=
  fun x => ∑ i : Fin n, (-1 : Λ) ^ (i : ℕ) • g fun j =>
    if (j : ℕ) ≤ i then u (x (i.predAbove j)) else v (x (i.predAbove j))

theorem tupleCoboundary_pullback (n : ℕ) (u : D' → D) (g : (Fin n → D) → N) : dd Λ n (pullbackEntries u g) = pullbackEntries u (dd Λ n g) := rfl

theorem tuplePullback_cons {n : ℕ} (u : D' → D) (g : (Fin (n + 1) → D) → N) (a : D') (y : Fin n → D') :
    pullbackEntries u g (Fin.cons a y) = g (Fin.cons (u a) fun i => u (y i)) := by
  unfold pullbackEntries
  congr 1
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem prismOperator_cons (u v : D' → D) (n : ℕ) (g : (Fin (n + 2) → D) → N) (a : D') (y : Fin n → D') :
    pr Λ u v (n + 1) g (Fin.cons a y) =
      g (Fin.cons (u a) (Fin.cons (v a) fun i => v (y i))) - pr Λ u v n (con (u a) g) y := by
  unfold pr con
  rw [Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · simp only [Fin.val_zero, pow_zero, one_smul]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp
      · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : (fun j : Fin (n + 2) => if (j : ℕ) ≤ (i.succ : Fin (n + 1)) then
          u ((Fin.cons a y : Fin (n + 1) → D') (i.succ.predAbove j))
        else v ((Fin.cons a y : Fin (n + 1) → D') (i.succ.predAbove j))) =
        Fin.cons (u a) fun j : Fin (n + 1) => if (j : ℕ) ≤ i then u (y (i.predAbove j))
          else v (y (i.predAbove j)) := by
      funext j
      refine Fin.cases ?_ (fun j => ?_) j
      · have e : i.succ.predAbove 0 = 0 := by
          rw [Fin.predAbove_of_le_castSucc _ _ (Fin.zero_le _)]; rfl
        simp [e]
      · simp [Fin.succ_predAbove_succ]
    rw [h]; simp [pow_succ]

theorem prismOperator_degree_zero (u v : D' → D) (g : (Fin 1 → D) → N) : pr Λ u v 0 g = 0 := by
  funext x; simp [pr]

theorem prismOperator_sub (u v : D' → D) (n : ℕ) (g k : (Fin (n + 1) → D) → N) :
    pr Λ u v n (g - k) = pr Λ u v n g - pr Λ u v n k := by
  funext x; simp [pr, smul_sub, Finset.sum_sub_distrib]

theorem hom (u v : D' → D) (n : ℕ) (g : (Fin (n + 1) → D) → N) :
    pullbackEntries v g - pullbackEntries u g = dd Λ n (pr Λ u v n g) + pr Λ u v (n + 1) (dd Λ (n + 1) g) := by
  induction n with
  | zero =>
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    rw [Pi.sub_apply, Pi.add_apply, prismOperator_degree_zero, tupleCoboundary_zero, tuplePullback_cons, tuplePullback_cons, prismOperator_cons, prismOperator_degree_zero,
      tupleCoboundary_cons 0 g (u a), tupleCoboundary_degree_zero _ _ fun i => u (y i)]
    simp only [Pi.zero_apply, con]
    abel
  | succ m ih =>
    funext x
    rw [← Fin.cons_self_tail x]
    generalize x 0 = a
    generalize Fin.tail x = y
    have hA : con a (pr Λ u v (m + 1) g) = pullbackEntries v (con (v a) (con (u a) g)) - pr Λ u v m (con (u a) g) := by
      funext z
      simp only [con, Pi.sub_apply]
      rw [prismOperator_cons]
      rfl
    have hI := congrFun (ih (con (u a) g)) y
    simp only [Pi.sub_apply, Pi.add_apply] at hI
    generalize hk : con (u a) g = k at hI hA
    have h1 : pullbackEntries v k y = k fun i => v (y i) := rfl
    have h2 : pullbackEntries u k y = g (Fin.cons (u a) fun i => u (y i)) := by rw [← hk]; rfl
    have h3 : pullbackEntries v (dd Λ m (con (v a) k)) y = dd Λ m (con (v a) k) fun i => v (y i) := rfl
    rw [h1, h2] at hI
    rw [Pi.sub_apply, Pi.add_apply, tuplePullback_cons, tuplePullback_cons, tupleCoboundary_cons m _ a y, hA, tupleCoboundary_sub, tupleCoboundary_pullback, Pi.sub_apply, h3,
      prismOperator_cons u v (m + 1) (dd Λ (m + 2) g) a y, cone_tupleCoboundary, hk, prismOperator_sub, Pi.sub_apply, tupleCoboundary_cons (m + 1) g (u a), hk,
      tupleCoboundary_cons m k (v a)]
    rw [← sub_eq_zero] at hI ⊢
    rw [← hI]
    abel
end IntegralDuality.ConeContraction
end
end
section
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.RelativeExactnessAlgebra
open IntegralDuality.Top IntegralDuality.ConeContraction
variable {S D Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]

theorem dif_dif (q : ℕ) (f : AlexanderSpanierCochain₂ S D N q) : dif Λ (q + 1) (dif Λ q f) = 0 := by
  funext σ x
  exact congrFun (ArithmeticGroupCohomology.CoboundaryZigzag.cobd_cobd Λ q (f σ)) x

theorem differential_eq_zero_of_mem_coboundaries {P : Fam Λ S D N} {q : ℕ} {b : AlexanderSpanierCochain₂ S D N q} (hb : b ∈ coboundaryFamily P q) : dif Λ q b = 0 := by
  cases q with
  | zero =>
    have h0 : b = 0 := hb
    rw [h0, map_zero]
  | succ q =>
    obtain ⟨c, _, rfl⟩ := Submodule.mem_map.1 hb
    exact dif_dif q c

theorem coboundaries_mono {P Q : Fam Λ S D N} (h : ∀ q, Q q ≤ P q) (q : ℕ) : coboundaryFamily Q q ≤ coboundaryFamily P q := by
  cases q with
  | zero => exact bot_le
  | succ q => exact Submodule.map_mono (h q)

theorem isExactRelative_trans {P Q R : Fam Λ S D N} (hQP : ∀ q, Q q ≤ P q) (hRQ : ∀ q, R q ≤ Q q)
    (hPQ : IsExactRelative P Q) (hQR : IsExactRelative Q R) : IsExactRelative P R := by
  intro q f hf hdf
  obtain ⟨b, hb, g, hg, rfl⟩ := Submodule.mem_sup.1 (hPQ q f hf (hRQ _ hdf))
  rw [map_add, differential_eq_zero_of_mem_coboundaries hb, zero_add] at hdf
  obtain ⟨b', hb', r, hr, rfl⟩ := Submodule.mem_sup.1 (hQR q g hg hdf)
  exact Submodule.mem_sup.2 ⟨b + b', add_mem hb (coboundaries_mono hQP q hb'), r, hr, by abel⟩

theorem isExactRelative_cancel_left {P Q R : Fam Λ S D N} (hQP : ∀ q, Q q ≤ P q) (hRQ : ∀ q, R q ≤ Q q)
    (hPQ : IsExactRelative P Q) (hPR : IsExactRelative P R) : IsExactRelative Q R := by
  intro q f hf hdf
  obtain ⟨b, hb, r, hr, rfl⟩ := Submodule.mem_sup.1 (hPR q f (hQP q hf) hdf)
  cases q with
  | zero =>
    have h0 : b = 0 := hb
    exact Submodule.mem_sup.2 ⟨0, zero_mem _, r, hr, by rw [h0]⟩
  | succ q =>
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.1 hb
    have hcQ : dif Λ q c ∈ Q (q + 1) := by
      have := sub_mem hf (hRQ _ hr)
      simpa using this
    obtain ⟨b'', hb'', g, hg, hcg⟩ := Submodule.mem_sup.1 (hPQ q c hc hcQ)
    have e : dif Λ q c = dif Λ q g := by rw [← hcg, map_add, differential_eq_zero_of_mem_coboundaries hb'', zero_add]
    exact Submodule.mem_sup.2 ⟨dif Λ q g, Submodule.mem_map_of_mem hg, r, hr, by rw [e]⟩
end IntegralDuality.RelativeExactnessAlgebra

namespace IntegralDuality.Top
open IntegralDuality.ConeContraction IntegralDuality.RelativeExactnessAlgebra

theorem alg : Alg := by
  intro S S' D D' Λ N _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q f
    exact dif_dif q f
  · intro π q f
    rfl
  · intro u q f
    rfl
  · intro u v q f
    funext σ
    exact hom (u σ) (v σ) (q + 1) (f σ)
  · intro u v f
    funext σ
    have h₂ := hom (Λ := Λ) (u σ) (v σ) 0 (f σ)
    rw [prismOperator_degree_zero, tupleCoboundary_zero] at h₂
    exact h₂.trans (zero_add _)
  · intro φ q f hφ
    funext σ x
    have key : ∀ F : S' → N, ∑ᶠ τ, φ σ τ (F τ) = ∑ τ ∈ (hφ σ).toFinset, φ σ τ (F τ) := fun F =>
      finsum_eq_sum_of_support_subset _ fun τ hτ => by
        simp only [Function.mem_support] at hτ
        simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
        intro h0
        exact hτ (by rw [h0]; rfl)
    show ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • (∑ᶠ τ, φ σ τ (f τ fun j => x (i.succAbove j))) =
      ∑ᶠ τ, φ σ τ (∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • f τ fun j => x (i.succAbove j))
    simp only [key]
    simp only [map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
  · intro P Q R hQP hRQ _ _ _
    exact ⟨isExactRelative_trans hQP hRQ, isExactRelative_cancel_left hQP hRQ⟩
end IntegralDuality.Top
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsSec IsInvariantOpen)
open ArithmeticGroupCohomology.CoboundaryZigzag (cobd cobd_cobd cobd_sub cobd_cons cobd_low)
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.DoubleComplexZigzag
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N]

theorem dif_cobd {a b : ℕ} (F : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D N b) (g : Fin (a + 2) → Γ) :
    dif Λ b (cobd Λ a F g) = cobd Λ a (fun g' => dif Λ b (F g')) g := by
  simp [cobd, map_sum, map_smul]

variable [TopologicalSpace D]

theorem dif_van {U : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ van Λ N U q) :
    dif Λ q f ∈ van Λ N U (q + 1) := by
  intro p hp
  have h1 : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2),
      f p.1 (fun j => x (i.succAbove j)) = 0 := fun i => by
    have c : Continuous (fun x : Fin (q + 2) → D => fun j => x (i.succAbove j)) :=
      continuous_pi fun j => continuous_apply _
    exact (c.tendsto (fun _ => p.2)).eventually (hf p hp)
  filter_upwards [eventually_all.2 h1] with x hx
  change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • f p.1 (fun j => x (i.succAbove j)) = 0
  simp [hx]

variable [Group Γ] [MulAction Γ S] [MulAction Γ D]

theorem van_move [ContinuousConstSMul Γ D] {U : Set (S × D)} (hU : IsInvariantOpen Γ U) (γ : Γ) (L : N →ₗ[Λ] N) {b : ℕ}
    {f : AlexanderSpanierCochain₂ S D N b} (hf : f ∈ van Λ N U b) :
    (fun σ x => L (f (γ • σ) (fun i => γ • x i)) : AlexanderSpanierCochain₂ S D N b) ∈ van Λ N U b := by
  intro p hp
  have c : Continuous (fun x : Fin (b + 1) → D => fun i => γ • x i) :=
    continuous_pi fun i => (continuous_apply i).const_smul γ
  filter_upwards [(c.tendsto _).eventually (hf (γ • p) (hU.2 γ p hp))] with x hx
  change L (f (γ • p).1 (fun i => γ • x i)) = 0
  rw [hx, map_zero]

theorem dif_tw (γ : Γ) (L : N →ₗ[Λ] N) {b : ℕ} (f : AlexanderSpanierCochain₂ S D N b) :
    dif Λ b (fun σ x => L (f (γ • σ) (fun i => γ • x i)) : AlexanderSpanierCochain₂ S D N b) =
      fun σ x => L (dif Λ b f (γ • σ) (fun i => γ • x i)) := by
  funext σ x
  change ∑ i : Fin (b + 2), (-1 : Λ) ^ (i : ℕ) • L (f (γ • σ) (fun j => γ • x (i.succAbove j))) =
    L (∑ i : Fin (b + 2), (-1 : Λ) ^ (i : ℕ) • f (γ • σ) (fun j => γ • x (i.succAbove j)))
  simp [map_sum, map_smul]

variable (ρ : Representation Λ Γ N)

def Cell (U : Set (S × D)) (a b : ℕ) (F : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D N b) : Prop :=
  (∀ g, F g ∈ van Λ N U b) ∧
    ∀ (γ : Γ) g σ x, F (fun i => γ * g i) (γ • σ) (fun i => γ • x i) = ρ γ (F g σ x)

variable {ρ} {U : Set (S × D)} {a b : ℕ}

theorem cell_dif {F : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D N b} (h : Cell ρ U a b F) :
    Cell ρ U a (b + 1) fun g => dif Λ b (F g) := by
  refine ⟨fun g => dif_van (h.1 g), fun γ g σ x => ?_⟩
  change ∑ i : Fin (b + 2), (-1 : Λ) ^ (i : ℕ) • F _ (γ • σ) (fun j => γ • x (i.succAbove j)) =
    ρ γ (∑ i : Fin (b + 2), (-1 : Λ) ^ (i : ℕ) • F g σ (fun j => x (i.succAbove j)))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h.2 γ g σ _]

theorem cell_cobd {F : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D N b} (h : Cell ρ U a b F) :
    Cell ρ U (a + 1) b (cobd Λ a F) := by
  refine ⟨fun g => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h.1 _), fun γ g σ x => ?_⟩
  simp only [cobd, Finset.sum_apply, Pi.smul_apply]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, h.2 γ (fun j => g (i.succAbove j)) σ x]

theorem cell_sub {F F' : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D N b} (h : Cell ρ U a b F)
    (h' : Cell ρ U a b F') : Cell ρ U a b fun g => F g - F' g := by
  refine ⟨fun g => Submodule.sub_mem _ (h.1 g) (h'.1 g), fun γ g σ x => ?_⟩
  simp only [Pi.sub_apply, h.2, h'.2, map_sub]

def sectionContraction (s : S × D → Γ) (v : (Fin (a + 2) → Γ) → AlexanderSpanierCochain₂ S D N b) : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D N b :=
  fun g σ x => v (Fin.cons (s (σ, x 0)) g) σ x

theorem cell_sectionContraction {s : S × D → Γ} (hs : IsSec Γ s) {v : (Fin (a + 2) → Γ) → AlexanderSpanierCochain₂ S D N b}
    (h : Cell ρ U (a + 1) b v) : Cell ρ U a b (sectionContraction s v) := by
  refine ⟨fun g p hp => ?_, fun γ g σ x => ?_⟩
  · obtain ⟨A, hA, hy⟩ := hs.2 p.1 p.2
    have c : Continuous (fun x : Fin (b + 1) → D => x 0) := continuous_apply 0
    have h1 := (c.tendsto (fun _ => p.2)).eventually hy
    have h2 : ∀ᶠ x in 𝓝 (fun _ : Fin (b + 1) => p.2), ∀ t ∈ A, v (Fin.cons t g) p.1 x = 0 :=
      (eventually_all_finite hA).2 fun t _ => h.1 _ p hp
    filter_upwards [h1, h2] with x e1 e2
    exact e2 _ e1
  · have e : s (γ • σ, γ • x 0) = γ * s (σ, x 0) := hs.1 γ (σ, x 0)
    have e' : (Fin.cons (γ * s (σ, x 0)) (fun i => γ * g i) : Fin (a + 2) → Γ) =
        fun i => γ * (Fin.cons (s (σ, x 0)) g : Fin (a + 2) → Γ) i := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp
    simp only [sectionContraction, e, e']
    exact h.2 γ _ σ x

theorem coboundary_sectionContraction (s : S × D → Γ) {v : (Fin (a + 2) → Γ) → AlexanderSpanierCochain₂ S D N b}
    (hv : cobd Λ (a + 1) v = fun _ => 0) : cobd Λ a (sectionContraction s v) = v := by
  funext g σ x
  have h := cobd_cons Λ a v (s (σ, x 0)) g
  rw [hv] at h
  have h' := congrFun (congrFun h σ) x
  simp only [Pi.zero_apply, Pi.sub_apply] at h'
  have e : cobd Λ a (sectionContraction s v) g σ x = cobd Λ a (fun y => v (Fin.cons (s (σ, x 0)) y)) g σ x := by
    simp only [cobd, Finset.sum_apply, Pi.smul_apply, sectionContraction]
  rw [e]
  exact (sub_eq_zero.1 h'.symm).symm

variable [ContinuousConstSMul Γ D]

theorem low_zero (hE : IsExactFamily (van Λ N U)) {f : AlexanderSpanierCochain₂ S D N 0} (hf : f ∈ van Λ N U 0) (hd : dif Λ 0 f = 0) :
    f = 0 := by
  have : f ∈ coboundaryFamily (van Λ N U) 0 := hE 0 ⟨hf, hd⟩
  exact this

theorem col_exact (hU : IsInvariantOpen Γ U) (hE : IsExactFamily (van Λ N U)) {z : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D N (b + 1)}
    (hz : Cell ρ U a (b + 1) z) (hd : ∀ g, dif Λ (b + 1) (z g) = 0) :
    ∃ w, Cell ρ U a b w ∧ ∀ g, dif Λ b (w g) = z g := by
  have h0 : ∀ g, ∃ w₀ ∈ van Λ N U b, dif Λ b w₀ = z g := fun g => hE (b + 1) ⟨hz.1 g, hd g⟩
  choose w₀ hw₀ hdw using h0
  refine ⟨fun g σ x => ρ (g 0) (w₀ (fun i => (g 0)⁻¹ * g i) ((g 0)⁻¹ • σ) (fun i => (g 0)⁻¹ • x i)),
    ⟨fun g => van_move hU _ _ (hw₀ _), fun γ g σ x => ?_⟩, fun g => ?_⟩
  · have e : (γ * g 0)⁻¹ * γ = (g 0)⁻¹ := by group
    simp only [smul_smul, ← mul_assoc, e, map_mul, Module.End.mul_apply]
  · rw [dif_tw]
    funext σ x
    have h := congrFun (congrFun (hdw fun i => (g 0)⁻¹ * g i) ((g 0)⁻¹ • σ)) fun i => (g 0)⁻¹ • x i
    rw [hz.2] at h
    rw [h, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem zigzag {s : S × D → Γ} (hs : IsSec Γ s) (hU : IsInvariantOpen Γ U) (hE : IsExactFamily (van Λ N U)) (b : ℕ) :
    ∀ (a : ℕ) (z : (Fin (a + 1) → Γ) → AlexanderSpanierCochain₂ S D N (b + 1)), Cell ρ U a (b + 1) z →
      (∀ g, dif Λ (b + 1) (z g) = 0) → cobd Λ a z = (fun _ => 0) →
      ∃ w, Cell ρ U a b w ∧ cobd Λ a w = (fun _ => 0) ∧ ∀ g, dif Λ b (w g) = z g := by
  induction b with
  | zero =>
    intro a z hz hd hc
    obtain ⟨w, hw, hdw⟩ := col_exact hU hE hz hd
    refine ⟨w, hw, ?_, hdw⟩
    funext g
    refine low_zero hE ((cell_cobd hw).1 g) ?_
    rw [dif_cobd, funext hdw, hc]
  | succ b ih =>
    intro a z hz hd hc
    obtain ⟨w, hw, hdw⟩ := col_exact hU hE hz hd
    have hdc : ∀ g, dif Λ (b + 1) (cobd Λ a w g) = 0 := fun g => by
      rw [dif_cobd, funext hdw, hc]
    obtain ⟨v, hv, hcv, hdv⟩ := ih (a + 1) (cobd Λ a w) (cell_cobd hw) hdc (cobd_cobd Λ a w)
    have hu := cell_sectionContraction hs hv
    have hk := coboundary_sectionContraction s hcv
    refine ⟨fun g => w g - dif Λ b (sectionContraction s v g), cell_sub hw (cell_dif hu), ?_, fun g => ?_⟩
    · rw [cobd_sub]
      funext g
      rw [← dif_cobd, hk, hdv, sub_self]
    · rw [map_sub, hdw, IntegralDuality.RelativeExactnessAlgebra.dif_dif, sub_zero]

theorem exact_negligible_of_exact_vanishing {s : S × D → Γ} (hs : IsSec Γ s) (hU : IsInvariantOpen Γ U) (hE : IsExactFamily (van Λ N U)) :
    IsExactFamily (neg ρ U) := by
  intro q f hf
  obtain ⟨⟨hi, hv⟩, hd⟩ := hf
  cases q with
  | zero => exact low_zero hE hv hd
  | succ q =>
    have hz : Cell ρ U 0 (q + 1) fun _ => f := ⟨fun _ => hv, fun γ _ σ x => hi γ σ x⟩
    obtain ⟨w, hw, hc, hdw⟩ := zigzag hs hU hE q 0 (fun _ => f) hz (fun _ => hd)
      (by funext g; rw [cobd_low, sub_self])
    refine ⟨w fun _ => 1, ⟨fun γ σ x => ?_, hw.1 _⟩, hdw _⟩
    have h := hw.2 γ (fun _ => 1) σ x
    have h2 : w (fun _ => γ) = w (fun _ => 1) := by
      have := congrFun hc ![1, γ]
      rw [cobd_low] at this
      exact sub_eq_zero.1 this
    simp only [mul_one] at h
    rw [h2] at h
    exact h
end IntegralDuality.DoubleComplexZigzag
end
end
section
set_option linter.unusedSectionVars false
namespace IntegralDuality.Top

theorem eqv : Eqv := by
  intro S D Λ N Γ _ _ _ _ _ _ _ _ ρ s U hs hU hE
  exact IntegralDuality.DoubleComplexZigzag.exact_negligible_of_exact_vanishing hs hU hE

end IntegralDuality.Top
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsBox)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace HomeomorphPullback
open IntegralDuality.Top CompactSupportChains CompactCoboundaryClosure ModuleOrientationFunctional
attribute [local instance] CompactCoboundaryClosure.opMod CompactCoboundaryClosure.opCen

section homeo_int
variable {D : Type} [TopologicalSpace D] {N : Type} [AddCommGroup N] {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)}
  {IZ : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains ℤ (Set.univ : Set D)) n →ₗ[ℤ] ℤ}
  {IR : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains (IntSquareZeroExt N) (Set.univ : Set D)) n →ₗ[IntSquareZeroExt N] IntSquareZeroExt N}
  {cU : AlexanderSpanierCochain₂ Unit D ℤ n} {gU : AlexanderSpanierCochain₂ Unit D (IntSquareZeroExt N) n} {Λ : Type} [CommRing Λ] [Module Λ N]

abbrev ringChainHomeomorphPullback {R : Type} [CommRing R] (h : D ≃ₜ D) (f : AlexanderSpanierCochain₂ Unit D R n) : AlexanderSpanierCochain₂ Unit D R n :=
  ArithmeticGroupCohomology.Top.pmap (fun _ => (h : D → D)) n f

theorem isCompactCoboundary_homeomorphPullback {R : Type} [CommRing R] (h : D ≃ₜ D) {f : AlexanderSpanierCochain₂ Unit D R n} (hf : IsCompactCoboundary Set.univ n f) :
    IsCompactCoboundary Set.univ n (ringChainHomeomorphPullback h f) := by
  have := ArithmeticGroupCohomology.Top.SmallZeroCochains.pmap_mem_bnd_cpt0_preimage h ArithmeticGroupCohomology.Top.alg (ring_mem_coboundary_iff.2 hf)
  rw [Set.preimage_univ] at this
  exact ring_mem_coboundary_iff.1 this

theorem isCompactCocycle_homeomorphPullback {R : Type} [CommRing R] (h : D ≃ₜ D) {f : AlexanderSpanierCochain₂ Unit D R n} (hf : IsCompactCocycle Set.univ n f) :
    IsCompactCocycle Set.univ n (ringChainHomeomorphPullback h f) := by
  have := ArithmeticGroupCohomology.Top.SmallZeroCochains.pmap_mem_cyc_compactSupportCochains h ArithmeticGroupCohomology.Top.alg (ring_mem_cocycle_iff.2 hf)
  rw [Set.preimage_univ] at this
  exact ring_mem_cocycle_iff.1 this

def uInt (IZ : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains ℤ (Set.univ : Set D)) n →ₗ[ℤ] ℤ) (cU : AlexanderSpanierCochain₂ Unit D ℤ n) (h : D ≃ₜ D) : ℤ :=
  evalCocycleFunctional IZ (ringChainHomeomorphPullback h cU)

theorem orientationCharacter_spec (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1) (h : D ≃ₜ D) :
    IsCompactCoboundary Set.univ n (ringChainHomeomorphPullback h cU - uInt IZ cU h • cU) := by
  refine ev_inj hZ (Or.inl rfl) (kCyc_sub (isCompactCocycle_homeomorphPullback h hcU) (kCyc_smul ℤ _ hcU)) ?_
  rw [ev_sub (isCompactCocycle_homeomorphPullback h hcU) (kCyc_smul ℤ _ hcU), ev_smul _ hcU, h1, mul_one]
  exact sub_self _

theorem orientationCharacter_mul (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1) (h g : D ≃ₜ D) :
    uInt IZ cU (h * g) = uInt IZ cU h * uInt IZ cU g := by
  have hA := isCompactCoboundary_homeomorphPullback g (orientationCharacter_spec hZ hcU h1 h)
  have hB := isCompactCoboundary_zsmul (uInt IZ cU h) (orientationCharacter_spec hZ hcU h1 g)
  have hC := isCompactCoboundary_add hA hB
  have e1 : ringChainHomeomorphPullback g (ringChainHomeomorphPullback h cU - uInt IZ cU h • cU) + uInt IZ cU h • (ringChainHomeomorphPullback g cU - uInt IZ cU g • cU) =
      ringChainHomeomorphPullback (h * g) cU - (uInt IZ cU h * uInt IZ cU g) • cU := by
    funext σ x
    simp only [ringChainHomeomorphPullback, ArithmeticGroupCohomology.Top.pmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have : ∀ i, (h * g) (x i) = h (g (x i)) := fun i => rfl
    simp only [this]; ring
  rw [e1] at hC
  have hz : IsCompactCocycle Set.univ n (ringChainHomeomorphPullback (h * g) cU - (uInt IZ cU h * uInt IZ cU g) • cU) :=
    kCyc_sub (isCompactCocycle_homeomorphPullback _ hcU) (kCyc_smul ℤ _ hcU)
  have h0 := evalI_eq_zero_of_isCompactCoboundary hZ hz hC
  rw [ev_sub (isCompactCocycle_homeomorphPullback _ hcU) (kCyc_smul ℤ _ hcU), ev_smul _ hcU, h1, mul_one, sub_eq_zero] at h0
  exact h0

theorem orientationCharacter_one (h1 : evalCocycleFunctional IZ cU = 1) : uInt IZ cU 1 = 1 := h1

def uHom (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1) : (D ≃ₜ D) →* ℤ where
  toFun := uInt IZ cU
  map_one' := orientationCharacter_one h1
  map_mul' := orientationCharacter_mul hZ hcU h1

theorem orientationCharacter_eq_one_of_mem_closure_sq (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1) {h : D ≃ₜ D}
    (hh : h ∈ Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ 2)) : uInt IZ cU h = 1 := by
  have hle : Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ 2) ≤ (uHom hZ hcU h1).ker := by
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
    have hinv : uHom hZ hcU h1 g * uHom hZ hcU h1 g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hinv with h2 | h2 <;> rw [h2] <;> norm_num
  exact hle hh
end homeo_int

section homeo_mod
variable {D : Type} [TopologicalSpace D] {N : Type} [AddCommGroup N] {n : ℕ} {e : D ≃ₜ (Fin n → ℝ)}
  {IZ : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains ℤ (Set.univ : Set D)) n →ₗ[ℤ] ℤ}
  {IR : ArithmeticGroupCohomology.Top.cyc (ArithmeticGroupCohomology.Top.compactSupportCochains (IntSquareZeroExt N) (Set.univ : Set D)) n →ₗ[IntSquareZeroExt N] IntSquareZeroExt N}
  {cU : AlexanderSpanierCochain₂ Unit D ℤ n} {gU : AlexanderSpanierCochain₂ Unit D (IntSquareZeroExt N) n} {Λ : Type} [CommRing Λ] [Module Λ N]

theorem isCompactCoboundary_pullback_homeomorph (h : D ≃ₜ D) {f : AlexanderSpanierCochain₂ Unit D N n} (hf : IsCompactCoboundary Set.univ n f) :
    IsCompactCoboundary Set.univ n (pmap Λ (fun _ x => h x) n f) := by
  have := isCompactCoboundary_homeomorphPullback h (isCompactCoboundary_cochainCoefficientMap (squareZeroInr₂ (N := N)) hf)
  exact isCompactCoboundary_of_squareZeroInr this

theorem homeo (hZ : ArithmeticGroupCohomology.Top.IsOrientation e IZ) (hR : ArithmeticGroupCohomology.Top.IsOrientation e IR) (hcU : IsCompactCocycle Set.univ n cU) (h1 : evalCocycleFunctional IZ cU = 1)
    (hg : IsCompactCocycle Set.univ n gU) (hg1 : evalCocycleFunctional IR gU = 1) {h : D ≃ₜ D}
    (hh : h ∈ Subgroup.closure (Set.range fun h : D ≃ₜ D => h ^ 2)) (c c' : AlexanderSpanierCochain₂ Unit D N n)
    (hc : c ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) (hc' : c' ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n)
    (hcc : c' = pmap Λ (fun _ x => h x) n c) :
    OrientationFunctional hZ hR hcU h1 hg hg1 ⟨c', hc'⟩ = OrientationFunctional hZ hR hcU h1 hg hg1 ⟨c, hc⟩ := by
  subst hcc
  rw [Ifun_eq_orientationCoefficient, Ifun_eq_orientationCoefficient]
  refine orientationCoefficient_eq hZ hR hcU h1 hg hg1 ?_
  have hA := isCompactCoboundary_pullback_homeomorph (Λ := Λ) h (orientationCoefficient_spec hZ hR hcU h1 hg hg1 ((module_mem_cocycle_iff Λ).1 hc))
  have hB := isCompactCoboundary_cochainCoefficientMap (intMultiplesHom (OrientationCoefficient cU c)) (orientationCharacter_spec hZ hcU h1 h)
  have hu := orientationCharacter_eq_one_of_mem_closure_sq hZ hcU h1 hh
  have hC := isCompactCoboundary_add hA hB
  convert hC using 1
  rw [hu]
  funext σ x
  simp only [cochainCoefficientMap, IntegralDuality.Top.pmap, ringChainHomeomorphPullback, ArithmeticGroupCohomology.Top.pmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.sub_apply,
    intMultiplesHom_apply, one_smul, sub_smul]
  abel
end homeo_mod

end HomeomorphPullback
end IntegralDuality

namespace IntegralDuality.Top
open CompactSupportChains CompactCoboundaryClosure ModuleOrientationFunctional HomeomorphPullback
attribute [local instance] CompactCoboundaryClosure.opMod CompactCoboundaryClosure.opCen

theorem box : Box := by
  intro D Λ N _ _ _ _ n e
  obtain ⟨IZ, hZ, -⟩ := ArithmeticGroupCohomology.Top.box D ℤ n e
  obtain ⟨IR, hR, -⟩ := ArithmeticGroupCohomology.Top.box D (IntSquareZeroExt N) n e
  obtain ⟨cU, hcU, h1⟩ := ev_gen hZ (Or.inl rfl)
  obtain ⟨gU, hg, hg1⟩ := ev_gen hR (Or.inl rfl)
  exact ⟨OrientationFunctional hZ hR hcU h1 hg hg1, isOri_fun hZ hR hcU h1 hg hg1,
    fun u c c' hc hc' hu => nat_fun hZ hR hcU h1 hg hg1 u c c' hc hc' hu,
    fun h hh c c' hc hc' hcc => homeo hZ hR hcU h1 hg hg1 hh c c' hc hc' hcc⟩

end IntegralDuality.Top

end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ Cpc sat IsSec)
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_sub clAt_fin clAt_ev clOf_fin clOf_of)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.AveragingCompactCochains
open IntegralDuality.Top
section basic
variable {S D Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D]

def VanishesNearDiagonal {q : ℕ} (f : AlexanderSpanierCochain₂ S D N q) (p : S × D) : Prop := ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f p.1 x = 0

def cut {q : ℕ} (χ : S × D → Prop) (f : AlexanderSpanierCochain₂ S D N q) : AlexanderSpanierCochain₂ S D N q :=
  fun σ x => if χ (σ, x 0) then f σ x else 0

theorem vanishesNearDiagonal_cut {q : ℕ} {χ : S × D → Prop} {f : AlexanderSpanierCochain₂ S D N q} {p : S × D}
    (h : VanishesNearDiagonal f p ∨ ∀ᶠ y in 𝓝 p.2, ¬ χ (p.1, y)) : VanishesNearDiagonal (cut χ f) p := by
  rcases h with h | h
  · unfold VanishesNearDiagonal at h ⊢
    filter_upwards [h] with x hx
    simp [cut, hx]
  · have h2 := ((continuous_apply (0 : Fin (q + 1))).tendsto (fun _ => p.2)).eventually h
    unfold VanishesNearDiagonal
    filter_upwards [h2] with x hx
    simp [cut, hx]

theorem cut_add {q : ℕ} (χ : S × D → Prop) (f : AlexanderSpanierCochain₂ S D N q) :
    f = cut χ f + cut (fun p => ¬ χ p) f := by
  funext σ x
  by_cases h : χ (σ, x 0) <;> simp [cut, h]

theorem van_anti {U V : Set (S × D)} {q : ℕ} (h : V ⊆ U) : van Λ N U q ≤ van Λ N V q :=
  fun _ hf p hp => hf p (h hp)

theorem dif_van {U : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ van Λ N U q) :
    dif Λ q f ∈ van Λ N U (q + 1) := by
  intro p hp
  have h1 : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2),
      f p.1 (fun j => x (i.succAbove j)) = 0 := fun i => by
    have c : Continuous (fun x : Fin (q + 2) → D => fun j => x (i.succAbove j)) :=
      continuous_pi fun j => continuous_apply _
    exact (c.tendsto (fun _ => p.2)).eventually (hf p hp)
  filter_upwards [eventually_all.2 h1] with x hx
  change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • f p.1 (fun j => x (i.succAbove j)) = 0
  simp [hx]

end basic
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] (ρ : Representation Λ Γ N)

theorem neg_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : neg ρ V q ≤ neg ρ U q :=
  fun _ hf => ⟨hf.1, fun p hp => hf.2 p (h hp)⟩

def compactModGroupCochains (O : Set (S × D)) (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) where
  carrier := {f | ∃ C, Cpc C ∧ C ⊆ O ∧ f ∈ neg ρ (sat Γ C)ᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hCO, hf⟩ ⟨C', hC', hCO', hg⟩
    refine ⟨C ∪ C', ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_union₂ hC hC', Set.union_subset hCO hCO', Submodule.add_mem _ ?_ ?_⟩
    · exact neg_anti ρ (Set.compl_subset_compl.2 fun p (hp : ∃ γ : Γ, γ • p ∈ C) =>
        show ∃ γ : Γ, γ • p ∈ C ∪ C' from hp.elim fun γ h => ⟨γ, Or.inl h⟩) q hf
    · exact neg_anti ρ (Set.compl_subset_compl.2 fun p (hp : ∃ γ : Γ, γ • p ∈ C') =>
        show ∃ γ : Γ, γ • p ∈ C ∪ C' from hp.elim fun γ h => ⟨γ, Or.inr h⟩) q hg
  zero_mem' := ⟨∅, ArithmeticGroupCohomology.DiagonalVanishingSplitting.compactSupportSet_empty₂, Set.empty_subset _, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c f ⟨C, hC, hCO, hf⟩
    exact ⟨C, hC, hCO, Submodule.smul_mem _ c hf⟩

variable {ρ}

theorem mem_cpt {O : Set (S × D)} {q : ℕ} {f : AlexanderSpanierCochain₂ S D N q} :
    f ∈ cpt ρ O q ↔ ∃ C, Cpc C ∧ C ⊆ O ∧ f ∈ neg ρ (sat Γ C)ᶜ q := by
  constructor
  · intro hf
    have hle : cpt ρ O q ≤ compactModGroupCochains ρ O q := iSup₂_le fun C hC g hg => ⟨C, hC.1, hC.2, hg⟩
    exact hle hf
  · rintro ⟨C, hC, hCO, hf⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C | Cpc C ∧ C ⊆ O}) => neg ρ (sat Γ C)ᶜ q) C ⟨hC, hCO⟩
      le_rfl) hf

variable (ρ) in
def tm {q : ℕ} (c : AlexanderSpanierCochain₂ S D N q) (γ : Γ) (σ : S) (x : Fin (q + 1) → D) : N :=
  ρ γ⁻¹ (c (γ • σ) fun i => γ • x i)

theorem translateTerm_eventually_eq_zero [ContinuousConstSMul Γ D] {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)} (hc : c ∈ van Λ N Cᶜ q)
    {γ : Γ} {p : S × D} (hp : γ • p ∉ C) : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), tm ρ c γ p.1 x = 0 := by
  have hcont : Continuous fun x : Fin (q + 1) → D => (fun i => γ • x i) :=
    continuous_pi fun i => (continuous_const_smul γ).comp (continuous_apply i)
  filter_upwards [(hcont.tendsto (fun _ => p.2)).eventually (hc (γ • p) hp)] with x hx
  show ρ γ⁻¹ (c (γ • p).1 fun i => γ • x i) = 0
  rw [hx, map_zero]

theorem sum_canon {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q}
    {C : Set (S × D)} {A : Finset Γ} {p : S × D} {h : Γ}
    {x : Fin (q + 1) → D} (hx : ∀ δ ∈ A, (δ * h⁻¹) • p ∉ C → tm ρ c (δ * h⁻¹) p.1 x = 0) :
    ∑ δ ∈ A, tm ρ c (δ * h⁻¹) p.1 x =
      ∑ γ ∈ (A.image fun δ => δ * h⁻¹).filter (fun γ => γ • p ∈ C), tm ρ c γ p.1 x := by
  rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ e => mul_right_cancel e)]
  refine Finset.sum_congr rfl fun δ hδ => ?_
  split_ifs with h1
  · rfl
  · exact hx δ hδ h1

theorem mem_canon [ContinuousConstSMul Γ D] {s : S × D → Γ} (hs : IsSec Γ s) {C : Set (S × D)} {A : Finset Γ}
    (hA : clOf s C ⊆ A) {p : S × D} {h : Γ} (hh : h ∈ clAt s p) (γ : Γ) :
    γ ∈ (A.image fun δ => δ * h⁻¹).filter (fun γ => γ • p ∈ C) ↔ γ • p ∈ C := by
  simp only [Finset.mem_filter, Finset.mem_image]
  exact ⟨fun h' => h'.2, fun h' => ⟨⟨γ * h, hA (clOf_of hs hh h'), by simp⟩, h'⟩⟩

theorem germ_eq [ContinuousConstSMul Γ D] {s : S × D → Γ} (hs : IsSec Γ s) {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q}
    {C : Set (S × D)} (hc : c ∈ van Λ N Cᶜ q) {A A' : Finset Γ} (hA : clOf s C ⊆ A) (hA' : clOf s C ⊆ A')
    (p : S × D) : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), ∀ h ∈ clAt s p, ∀ h' ∈ clAt s p,
      ∑ δ ∈ A, tm ρ c (δ * h⁻¹) p.1 x = ∑ δ ∈ A', tm ρ c (δ * h'⁻¹) p.1 x := by
  have hH := clAt_fin hs p
  have hev : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), ∀ h ∈ clAt s p, ∀ δ ∈ A ∪ A',
      (δ * h⁻¹) • p ∉ C → tm ρ c (δ * h⁻¹) p.1 x = 0 := by
    refine (eventually_all_finite hH).2 fun h _ => (Filter.eventually_all_finset _).2 fun δ _ => ?_
    by_cases hm : (δ * h⁻¹) • p ∈ C
    · exact Eventually.of_forall fun _ h => (h hm).elim
    · filter_upwards [translateTerm_eventually_eq_zero hc hm] with x hx _ using hx
  filter_upwards [hev] with x hx h hh h' hh'
  rw [sum_canon fun δ hδ => hx h hh δ (Finset.mem_union_left _ hδ),
    sum_canon fun δ hδ => hx h' hh' δ (Finset.mem_union_right _ hδ)]
  congr 1
  ext γ
  rw [mem_canon hs hA hh, mem_canon hs hA' hh']

end IntegralDuality.AveragingCompactCochains
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ Cpc sat IsSec)
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_sub clAt_fin clAt_ev clOf_fin clOf_of cpc_preimage_inv_smul clOf_union)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_union₂ compactSupportSet_empty₂)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.AveragingCompactCochains
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] (ρ : Representation Λ Γ N)

def avA (s : S × D → Γ) {q : ℕ} (A : Finset Γ) (c : AlexanderSpanierCochain₂ S D N q) : AlexanderSpanierCochain₂ S D N q :=
  fun σ x => ∑ δ ∈ A, tm ρ c (δ * (s (σ, x 0))⁻¹) σ x

variable {ρ} {s : S × D → Γ} {q : ℕ}

theorem translate_eq_translateTerm (γ : Γ) (c : AlexanderSpanierCochain₂ S D N q) (σ : S) (x : Fin (q + 1) → D) :
    Top.trans ρ q γ c σ x = tm ρ c γ⁻¹ σ x := by
  simp [tm, Top.trans]

theorem finiteAverage_mem_invariants (hs : IsSec Γ s) (A : Finset Γ) (c : AlexanderSpanierCochain₂ S D N q) : avA ρ s A c ∈ invt ρ q := by
  intro γ σ x
  have e : s (γ • σ, γ • x 0) = γ * s (σ, x 0) := hs.1 γ (σ, x 0)
  simp only [avA, tm, e, map_sum, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul, map_mul, Module.End.mul_apply]

theorem finiteAverage_add (A : Finset Γ) (c c' : AlexanderSpanierCochain₂ S D N q) : avA ρ s A (c + c') = avA ρ s A c + avA ρ s A c' := by
  funext σ x; simp [avA, tm, Finset.sum_add_distrib]

theorem finiteAverage_smul (A : Finset Γ) (a : Λ) (c : AlexanderSpanierCochain₂ S D N q) : avA ρ s A (a • c) = a • avA ρ s A c := by
  funext σ x; simp [avA, tm, Finset.smul_sum]

theorem finiteAverage_translate (A : Finset Γ) (γ : Γ) (c : AlexanderSpanierCochain₂ S D N q) :
    avA ρ s A (Top.trans ρ q γ c) = avA ρ s (A.image (γ⁻¹ * ·)) c := by
  funext σ x
  simp only [avA]
  rw [Finset.sum_image (fun a _ b _ e => mul_left_cancel e)]
  refine Finset.sum_congr rfl fun δ _ => ?_
  simp [tm, Top.trans, mul_smul, map_mul, mul_inv_rev, Module.End.mul_apply]

theorem finiteAverage_eventually_eq [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)}
    (hc : c ∈ van Λ N Cᶜ q) {A A' : Finset Γ} (hA : clOf s C ⊆ A) (hA' : clOf s C ⊆ A') (p : S × D) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), avA ρ s A c p.1 x = avA ρ s A' c p.1 x := by
  have h0 : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), s (p.1, x 0) ∈ clAt s p :=
    ((continuous_apply 0).tendsto (fun _ : Fin (q + 1) => p.2)).eventually (clAt_ev hs p)
  filter_upwards [germ_eq (ρ := ρ) hs hc hA hA' p, h0] with x hx h0
  exact hx _ h0 _ h0

theorem finiteAverage_sub_mem_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} {C C' : Set (S × D)}
    {A A' : Finset Γ} (h1 : c ∈ van Λ N Cᶜ q) (h1A : clOf s C ⊆ A) (h2 : c ∈ van Λ N C'ᶜ q)
    (h2A : clOf s C' ⊆ A') : avA ρ s A c - avA ρ s A' c ∈ neg ρ Set.univ q := by
  refine ⟨Submodule.sub_mem _ (finiteAverage_mem_invariants hs _ _) (finiteAverage_mem_invariants hs _ _), fun p _ => ?_⟩
  have u1 : (A : Set Γ) ⊆ ↑(A ∪ A') := Finset.coe_subset.2 Finset.subset_union_left
  have u2 : (A' : Set Γ) ⊆ ↑(A ∪ A') := Finset.coe_subset.2 Finset.subset_union_right
  filter_upwards [finiteAverage_eventually_eq (ρ := ρ) hs h1 h1A (h1A.trans u1) p, finiteAverage_eventually_eq (ρ := ρ) hs h2 (h2A.trans u2) h2A p]
    with x e1 e2
  simp [e1, e2]

variable (Λ) in
def Adm (s : S × D → Γ) (c : AlexanderSpanierCochain₂ S D N q) (C : Set (S × D)) (A : Finset Γ) : Prop :=
  Cpc C ∧ c ∈ van Λ N Cᶜ q ∧ clOf s C ⊆ A

variable (ρ) in
def avS (s : S × D → Γ) (c : AlexanderSpanierCochain₂ S D N q) : AlexanderSpanierCochain₂ S D N q :=
  if h : ∃ C A, Adm Λ s c C A then avA ρ s (Classical.choose (Classical.choose_spec h)) c else 0

theorem average_spec {c : AlexanderSpanierCochain₂ S D N q} (h : ∃ C A, Adm Λ s c C A) :
    ∃ C A, Adm Λ s c C A ∧ avS ρ s c = avA ρ s A c := by
  refine ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    Classical.choose_spec (Classical.choose_spec h), ?_⟩
  rw [avS, dif_pos h]

theorem average_sub_finiteAverage_mem_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)} {A : Finset Γ}
    (h : Adm Λ s c C A) : avS ρ s c - avA ρ s A c ∈ neg ρ Set.univ q := by
  obtain ⟨C', A', h', e⟩ := average_spec (ρ := ρ) ⟨C, A, h⟩
  rw [e]
  exact finiteAverage_sub_mem_negligible hs h'.2.1 h'.2.2 h.2.1 h.2.2

variable (Λ N) in
def compactSupportCochains₂ (q : ℕ) : Submodule Λ (AlexanderSpanierCochain₂ S D N q) where
  carrier := {c | ∃ C, Cpc C ∧ c ∈ van Λ N Cᶜ q}
  add_mem' := by
    rintro f g ⟨C, hC, hf⟩ ⟨C', hC', hg⟩
    refine ⟨C ∪ C', compactSupportSet_union₂ hC hC', Submodule.add_mem _ (van_anti ?_ hf) (van_anti ?_ hg)⟩
    · exact Set.compl_subset_compl.2 Set.subset_union_left
    · exact Set.compl_subset_compl.2 Set.subset_union_right
  zero_mem' := ⟨∅, compactSupportSet_empty₂, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro a f ⟨C, hC, hf⟩
    exact ⟨C, hC, Submodule.smul_mem _ a hf⟩

theorem mem_compactCochains {c : AlexanderSpanierCochain₂ S D N q} : c ∈ compactSupportCochains₃ S D Λ N q ↔ ∃ C, Cpc C ∧ c ∈ van Λ N Cᶜ q := by
  constructor
  · intro h
    have hle : compactSupportCochains₃ S D Λ N q ≤ compactSupportCochains₂ Λ N q := iSup₂_le fun C hC g hg => ⟨C, hC, hg⟩
    exact hle h
  · rintro ⟨C, hC, h⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C}) => van Λ N Cᶜ q) C hC le_rfl) h

theorem adm_of (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) : ∃ C A, Adm Λ s c C A := by
  obtain ⟨C, hC, h⟩ := mem_compactCochains.1 hc
  exact ⟨C, (clOf_fin hs hC).toFinset, hC, h, by simp⟩

theorem adm_mono {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)} {A B : Finset Γ} (h : Adm Λ s c C A) (hAB : A ⊆ B) :
    Adm Λ s c C B := ⟨h.1, h.2.1, h.2.2.trans (Finset.coe_subset.2 hAB)⟩

theorem adm_add {c c' : AlexanderSpanierCochain₂ S D N q} {C C' : Set (S × D)} {A A' : Finset Γ} (h : Adm Λ s c C A)
    (h' : Adm Λ s c' C' A') : Adm Λ s (c + c') (C ∪ C') (A ∪ A') := by
  refine ⟨compactSupportSet_union₂ h.1 h'.1, Submodule.add_mem _ (van_anti ?_ h.2.1) (van_anti ?_ h'.2.1), ?_⟩
  · exact Set.compl_subset_compl.2 Set.subset_union_left
  · exact Set.compl_subset_compl.2 Set.subset_union_right
  · refine (clOf_union C C').trans ?_
    rw [Finset.coe_union]
    exact Set.union_subset_union h.2.2 h'.2.2

theorem average_add_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c c' : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q)
    (hc' : c' ∈ compactSupportCochains₃ S D Λ N q) : avS ρ s (c + c') - avS ρ s c - avS ρ s c' ∈ neg ρ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  obtain ⟨C', A', h'⟩ := adm_of hs hc'
  have e0 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs (adm_add h h')
  have e1 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs (adm_mono h (Finset.subset_union_left (s₂ := A')))
  have e2 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs (adm_mono h' (Finset.subset_union_right (s₁ := A)))
  rw [finiteAverage_add] at e0
  have := Submodule.sub_mem _ (Submodule.sub_mem _ e0 e1) e2
  convert this using 1
  abel

theorem average_smul_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (a : Λ) {c : AlexanderSpanierCochain₂ S D N q}
    (hc : c ∈ compactSupportCochains₃ S D Λ N q) : avS ρ s (a • c) - a • avS ρ s c ∈ neg ρ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  have e0 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs (⟨h.1, Submodule.smul_mem _ a h.2.1, h.2.2⟩ : Adm Λ s (a • c) C A)
  have e1 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs h
  rw [finiteAverage_smul] at e0
  have := Submodule.sub_mem _ e0 (Submodule.smul_mem _ a e1)
  convert this using 1
  rw [smul_sub]
  abel

theorem adm_trans [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)}
    {A : Finset Γ} (h : Adm Λ s c C A) (γ : Γ) :
    Adm Λ s (Top.trans ρ q γ c) {p : S × D | γ⁻¹ • p ∈ C} (A.image (γ * ·)) := by
  refine ⟨cpc_preimage_inv_smul h.1 γ, fun p hp => ?_, ?_⟩
  · filter_upwards [translateTerm_eventually_eq_zero (ρ := ρ) h.2.1 hp] with x hx
    rw [translate_eq_translateTerm, hx]
  · rintro g ⟨p, hp, hg⟩
    have := h.2.2 (clOf_of hs hg hp)
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨γ⁻¹ * g, this, by simp⟩

theorem average_translate_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q)
    (γ : Γ) : avS ρ s (Top.trans ρ q γ c) - avS ρ s c ∈ neg ρ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  have e1 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs (adm_trans (ρ := ρ) hs h γ)
  have e : (A.image (γ * ·)).image (γ⁻¹ * ·) = A := by
    rw [Finset.image_image]; simp [Function.comp_def]
  rw [finiteAverage_translate, e] at e1
  have e2 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs h
  have := Submodule.sub_mem _ e1 e2
  convert this using 1
  abel

end IntegralDuality.AveragingCompactCochains
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ Cpc sat IsSec)
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_fin clAt_ev clOf_fin clOf_of clAt_ne cpc_setOf_exists_smul_mem)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.AveragingCompactCochains
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {s : S × D → Γ} {q : ℕ}

theorem finiteAverage_eventually_eq_sum [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)}
    (hc : c ∈ van Λ N Cᶜ q) {A : Finset Γ} (hA : clOf s C ⊆ A) (p : S × D) :
    ∃ T : Finset Γ, (∀ γ, γ ∈ T ↔ γ • p ∈ C) ∧
      ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), avA ρ s A c p.1 x = ∑ γ ∈ T, tm ρ c γ p.1 x := by
  obtain ⟨h0, hh0⟩ := clAt_ne hs p
  refine ⟨(A.image fun δ => δ * h0⁻¹).filter (fun γ => γ • p ∈ C), mem_canon hs hA hh0, ?_⟩
  have hev : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), ∀ h ∈ clAt s p, ∀ δ ∈ A,
      (δ * h⁻¹) • p ∉ C → tm ρ c (δ * h⁻¹) p.1 x = 0 := by
    refine (eventually_all_finite (clAt_fin hs p)).2 fun h _ =>
      (Filter.eventually_all_finset _).2 fun δ _ => ?_
    by_cases hm : (δ * h⁻¹) • p ∈ C
    · exact Eventually.of_forall fun _ h => (h hm).elim
    · filter_upwards [translateTerm_eventually_eq_zero hc hm] with x hx _ using hx
  have h0' : ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), s (p.1, x 0) ∈ clAt s p :=
    ((continuous_apply 0).tendsto (fun _ : Fin (q + 1) => p.2)).eventually (clAt_ev hs p)
  filter_upwards [hev, h0'] with x hx hx0
  show ∑ δ ∈ A, tm ρ c (δ * (s (p.1, x 0))⁻¹) p.1 x = _
  rw [sum_canon (hx _ hx0)]
  congr 1
  ext γ
  rw [mem_canon hs hA hx0, mem_canon hs hA hh0]

theorem finiteAverage_mem_negligible_compl [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)}
    {A : Finset Γ} (h : Adm Λ s c C A) : avA ρ s A c ∈ neg ρ (sat Γ C)ᶜ q := by
  refine ⟨finiteAverage_mem_invariants hs A c, fun p hp => ?_⟩
  obtain ⟨T, hT, hev⟩ := finiteAverage_eventually_eq_sum (ρ := ρ) hs h.2.1 h.2.2 p
  filter_upwards [hev] with x hx
  rw [hx]
  exact Finset.sum_eq_zero fun γ hγ => (hp ⟨γ, (hT γ).1 hγ⟩).elim

theorem average_mem_compactModGroup [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) :
    avS ρ s c ∈ cpt ρ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  refine mem_cpt.2 ⟨C, h.1, Set.subset_univ _, ?_⟩
  have e := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs h
  have := Submodule.add_mem _ (neg_anti ρ (Set.subset_univ _) q e) (finiteAverage_mem_negligible_compl hs h)
  simpa using this

theorem average_surjective_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ cpt ρ Set.univ q) :
    ∃ c ∈ compactSupportCochains₃ S D Λ N q, avS ρ s c - f ∈ neg ρ Set.univ q := by
  obtain ⟨C, hC, -, hfC⟩ := mem_cpt.1 hf
  have hC2 := cpc_setOf_exists_smul_mem (clOf_fin hs hC) hC
  set C2 : Set (S × D) := {p | ∃ γ ∈ clOf s C, γ • p ∈ C} with hC2d
  set c := cut (fun p => s p = 1) f with hcd
  have hc2 : c ∈ van Λ N C2ᶜ q := by
    intro p hp
    by_cases hps : p ∈ sat Γ C
    · refine vanishesNearDiagonal_cut (Or.inr ?_)
      obtain ⟨γ, hγ⟩ := hps
      have h1 : (1 : Γ) ∉ clAt s p := fun h1 => hp ⟨γ, by simpa using clOf_of hs h1 hγ, hγ⟩
      exact Filter.not_frequently.1 h1
    · exact vanishesNearDiagonal_cut (Or.inl (hfC.2 p hps))
  set A := (clOf_fin hs hC2).toFinset ∪ {1} with hAd
  have hAdm : Adm Λ s c C2 A := ⟨hC2, hc2, by simp [A]⟩
  refine ⟨c, mem_compactCochains.2 ⟨C2, hC2, hc2⟩, ?_⟩
  have e : avA ρ s A c = f := by
    funext σ x
    have ht : ∀ δ, tm ρ c (δ * (s (σ, x 0))⁻¹) σ x = if δ = 1 then f σ x else 0 := by
      intro δ
      have e1 : s ((δ * (s (σ, x 0))⁻¹) • σ, (δ * (s (σ, x 0))⁻¹) • x 0) = δ := by
        have := hs.1 (δ * (s (σ, x 0))⁻¹) (σ, x 0)
        rw [show ((δ * (s (σ, x 0))⁻¹) • σ, (δ * (s (σ, x 0))⁻¹) • x 0) =
          (δ * (s (σ, x 0))⁻¹) • (σ, x 0) from rfl, this]
        simp
      simp only [tm, hcd, cut, e1]
      split_ifs with hδ
      · subst hδ
        have := hfC.1 (s (σ, x 0)) ((s (σ, x 0))⁻¹ • σ) fun i => (s (σ, x 0))⁻¹ • x i
        simp only [smul_inv_smul] at this
        simp only [one_mul, inv_inv]
        exact this.symm
      · exact map_zero _
    show ∑ δ ∈ A, tm ρ c (δ * (s (σ, x 0))⁻¹) σ x = f σ x
    rw [Finset.sum_congr rfl fun δ _ => ht δ, Finset.sum_ite_eq']
    simp [A]
  have := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs hAdm
  rwa [e] at this

end IntegralDuality.AveragingCompactCochains
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ Cpc sat IsSec)
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_ev)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_empty₂)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.AveragingCompactCochains
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {s : S × D → Γ} {q : ℕ}

theorem average_mem_negligible_of_vanishing [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q}
    (hc : c ∈ van Λ N Set.univ q) : avS ρ s c ∈ neg ρ Set.univ q := by
  have h : Adm Λ s c ∅ ∅ := ⟨compactSupportSet_empty₂, by simpa using hc, fun h ⟨p, hp, _⟩ => hp.elim⟩
  have e := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs h
  have z : avA ρ s (∅ : Finset Γ) c = 0 := by funext σ x; simp [avA]
  rwa [z, sub_zero] at e

theorem average_sub_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c c' : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q)
    (hc' : c' ∈ compactSupportCochains₃ S D Λ N q) : avS ρ s (c - c') - (avS ρ s c - avS ρ s c') ∈ neg ρ Set.univ q := by
  have e1 := average_add_mod_negligible (ρ := ρ) hs (Submodule.sub_mem _ hc hc') hc'
  rw [sub_add_cancel] at e1
  have := Submodule.neg_mem _ e1
  convert this using 1
  abel

theorem translate_mem_compactCochains [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q)
    (γ : Γ) : Top.trans ρ q γ c ∈ compactSupportCochains₃ S D Λ N q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  exact mem_compactCochains.2 ⟨_, (adm_trans (ρ := ρ) hs h γ).1, (adm_trans (ρ := ρ) hs h γ).2.1⟩

theorem average_mem_negligible_of_mem_span [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {u : AlexanderSpanierCochain₂ S D N q}
    (hu : u ∈ Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCochains₃ S D Λ N q, f = Top.trans ρ q γ c' - c'}) :
    u ∈ compactSupportCochains₃ S D Λ N q ∧ avS ρ s u ∈ neg ρ Set.univ q := by
  induction hu using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨γ, c', hc', rfl⟩ := hf
    have h1 := translate_mem_compactCochains (ρ := ρ) hs hc' γ
    refine ⟨Submodule.sub_mem _ h1 hc', ?_⟩
    have := Submodule.add_mem _ (average_sub_mod_negligible (ρ := ρ) hs h1 hc') (average_translate_mod_negligible hs hc' γ)
    simpa using this
  | zero => exact ⟨Submodule.zero_mem _, average_mem_negligible_of_vanishing hs (Submodule.zero_mem _)⟩
  | add x y _ _ hx hy =>
    refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
    have := Submodule.add_mem _ (average_add_mod_negligible (ρ := ρ) hs hx.1 hy.1) (Submodule.add_mem _ hx.2 hy.2)
    convert this using 1
    abel
  | smul a x _ hx =>
    refine ⟨Submodule.smul_mem _ a hx.1, ?_⟩
    have := Submodule.add_mem _ (average_smul_mod_negligible (ρ := ρ) hs a hx.1) (Submodule.smul_mem _ a hx.2)
    simpa using this

theorem sum_trans_cut (hs : IsSec Γ s) (A : Finset Γ) (c : AlexanderSpanierCochain₂ S D N q) :
    ∑ δ ∈ A, Top.trans ρ q δ (cut (fun p => s p = 1) (Top.trans ρ q δ⁻¹ c)) = cut (fun p => s p ∈ A) c := by
  funext σ x
  have e : ∀ δ : Γ, s (δ⁻¹ • σ, δ⁻¹ • x 0) = δ⁻¹ * s (σ, x 0) := fun δ => hs.1 δ⁻¹ (σ, x 0)
  simp only [Finset.sum_apply, cut, Top.trans, LinearMap.coe_mk, AddHom.coe_mk, e, inv_mul_eq_one, inv_inv,
    smul_inv_smul, apply_ite (ρ _), map_zero, Representation.self_inv_apply]
  rw [Finset.sum_ite_eq']
  congr 1

theorem sum_cut (A : Finset Γ) (c : AlexanderSpanierCochain₂ S D N q) :
    ∑ δ ∈ A, cut (fun p => s p = 1) (Top.trans ρ q δ⁻¹ c) = cut (fun p => s p = 1) (avA ρ s A c) := by
  funext σ x
  simp only [Finset.sum_apply]
  by_cases h1 : s (σ, x 0) = 1 <;> simp [cut, h1, avA, tm, Top.trans]

theorem average_mem_negligible_iff [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) :
    avS ρ s c ∈ neg ρ Set.univ q ↔
      c ∈ (Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCochains₃ S D Λ N q, f = Top.trans ρ q γ c' - c'}) ⊔
        van Λ N Set.univ q := by
  constructor
  · intro hn
    obtain ⟨C, A, h⟩ := adm_of hs hc
    have hA : avA ρ s A c ∈ neg ρ Set.univ q := by
      have := Submodule.sub_mem _ hn (average_sub_finiteAverage_mem_negligible (ρ := ρ) hs h)
      simpa using this
    have hk : ∀ δ : Γ, cut (fun p => s p = 1) (Top.trans ρ q δ⁻¹ c) ∈ compactSupportCochains₃ S D Λ N q := fun δ =>
      mem_compactCochains.2 ⟨_, (adm_trans (ρ := ρ) hs h δ⁻¹).1,
        fun p hp => vanishesNearDiagonal_cut (Or.inl ((adm_trans (ρ := ρ) hs h δ⁻¹).2.1 p hp))⟩
    have hspan : ∑ δ ∈ A, (Top.trans ρ q δ (cut (fun p => s p = 1) (Top.trans ρ q δ⁻¹ c)) -
        cut (fun p => s p = 1) (Top.trans ρ q δ⁻¹ c)) ∈
        Submodule.span Λ {f | ∃ γ, ∃ c' ∈ compactSupportCochains₃ S D Λ N q, f = Top.trans ρ q γ c' - c'} :=
      Submodule.sum_mem _ fun δ _ => Submodule.subset_span ⟨δ, _, hk δ, rfl⟩
    have hv1 : cut (fun p => s p = 1) (avA ρ s A c) ∈ van Λ N Set.univ q := fun p _ =>
      vanishesNearDiagonal_cut (Or.inl (hA.2 p trivial))
    have e3 : c - cut (fun p => s p ∈ A) c = cut (fun p => ¬ s p ∈ A) c := by
      funext σ x; by_cases h' : s (σ, x 0) ∈ A <;> simp [cut, h']
    have hv2 : c - cut (fun p => s p ∈ A) c ∈ van Λ N Set.univ q := by
      rw [e3]
      intro p _
      by_cases hp : p ∈ C
      · refine vanishesNearDiagonal_cut (Or.inr ?_)
        filter_upwards [clAt_ev hs p] with y hy
        exact not_not.2 (h.2.2 ⟨p, hp, hy⟩)
      · exact vanishesNearDiagonal_cut (Or.inl (h.2.1 p hp))
    refine Submodule.mem_sup.2 ⟨_, hspan, _, Submodule.add_mem _ hv1 hv2, ?_⟩
    rw [Finset.sum_sub_distrib, sum_trans_cut hs, sum_cut]
    abel
  · intro hm
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hm
    have h1 := average_mem_negligible_of_mem_span (ρ := ρ) hs hu
    have hvc : v ∈ compactSupportCochains₃ S D Λ N q := mem_compactCochains.2 ⟨∅, compactSupportSet_empty₂, by simpa using hv⟩
    have := Submodule.add_mem _ (average_add_mod_negligible (ρ := ρ) hs h1.1 hvc)
      (Submodule.add_mem _ h1.2 (average_mem_negligible_of_vanishing (ρ := ρ) hs hv))
    convert this using 1
    abel

theorem dif_invt {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ invt ρ q) : dif Λ q f ∈ invt ρ (q + 1) := by
  intro γ σ x
  change ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • f (γ • σ) (fun j => γ • x (i.succAbove j)) =
    ρ γ (∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • f σ (fun j => x (i.succAbove j)))
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact congrArg _ (hf γ σ _)

theorem finiteAverage_differential_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)}
    {A : Finset Γ} (hc : c ∈ van Λ N Cᶜ q) (hA : clOf s C ⊆ A) :
    avA ρ s A (dif Λ q c) - dif Λ q (avA ρ s A c) ∈ neg ρ Set.univ (q + 1) := by
  refine ⟨Submodule.sub_mem _ (finiteAverage_mem_invariants hs _ _) (dif_invt (finiteAverage_mem_invariants hs _ _)), fun p _ => ?_⟩
  obtain ⟨T, hT, hev⟩ := finiteAverage_eventually_eq_sum (ρ := ρ) hs hc hA p
  obtain ⟨T', hT', hev'⟩ := finiteAverage_eventually_eq_sum (ρ := ρ) hs (dif_van hc) hA p
  have eT : T' = T := Finset.ext fun γ => by rw [hT, hT']
  rw [eT] at hev'
  have hfaces : ∀ i : Fin (q + 2), ∀ᶠ x in 𝓝 (fun _ : Fin (q + 2) => p.2),
      avA ρ s A c p.1 (fun j => x (i.succAbove j)) = ∑ γ ∈ T, tm ρ c γ p.1 (fun j => x (i.succAbove j)) := by
    intro i
    have hcont : Continuous fun x : Fin (q + 2) → D => fun j => x (i.succAbove j) :=
      continuous_pi fun j => continuous_apply _
    exact (hcont.tendsto (fun _ => p.2)).eventually hev
  filter_upwards [hev', eventually_all.2 hfaces] with x h1 h2
  rw [Pi.sub_apply, Pi.sub_apply, h1, sub_eq_zero]
  change _ = ∑ i : Fin (q + 2), (-1 : Λ) ^ (i : ℕ) • avA ρ s A c p.1 (fun j => x (i.succAbove j))
  simp only [h2]
  simp only [tm, dif, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum]
  exact Finset.sum_comm

theorem average_differential_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) :
    avS ρ s (dif Λ q c) - dif Λ q (avS ρ s c) ∈ neg ρ Set.univ (q + 1) := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  have h' : Adm Λ s (dif Λ q c) C A := ⟨h.1, dif_van h.2.1, h.2.2⟩
  have e1 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs h'
  have e2 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs h
  have e3 : dif Λ q (avS ρ s c - avA ρ s A c) ∈ neg ρ Set.univ (q + 1) := ⟨dif_invt e2.1, dif_van e2.2⟩
  have := Submodule.add_mem _ (Submodule.sub_mem _ e1 e3) (finiteAverage_differential_mod_negligible hs h.2.1 h.2.2)
  convert this using 1
  rw [map_sub]
  abel

end IntegralDuality.AveragingCompactCochains
end
end
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ Cpc sat IsSec)
open ArithmeticGroupCohomology.QuotientChainShortExact (clOf clOf_fin)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.AveragingCompactCochains
open IntegralDuality.Top
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {s : S × D → Γ} {q : ℕ} {φ : S → S → Module.End Λ N}

theorem kernelOp_eq_sum (hφ : IsKer ρ φ) (f : AlexanderSpanierCochain₂ S D N q) (σ : S) (x : Fin (q + 1) → D) :
    kernelOp φ f σ x = ∑ τ ∈ (hφ.row σ).toFinset, φ σ τ (f τ x) := by
  unfold kernelOp
  apply finsum_eq_sum_of_support_subset
  intro τ hτ
  simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
  intro h0
  apply hτ
  simp [h0]

theorem kernelOp_support_finite (hφ : IsKer ρ φ) (f : AlexanderSpanierCochain₂ S D N q) (σ : S) (x : Fin (q + 1) → D) :
    (Function.support fun τ => φ σ τ (f τ x)).Finite :=
  (hφ.row σ).subset fun τ hτ => show φ σ τ ≠ 0 from fun h0 => hτ (by simp [h0])

theorem ker_conj (hφ : IsKer ρ φ) (γ : Γ) (σ τ : S) (v : N) :
    ρ γ⁻¹ (φ (γ • σ) (γ • τ) v) = φ σ τ (ρ γ⁻¹ v) := by
  have := congrArg (fun F : Module.End Λ N => F (ρ γ⁻¹ v)) (hφ.inv γ σ τ)
  simp only [Module.End.mul_apply, Representation.self_inv_apply] at this
  rw [this, Representation.inv_self_apply]

theorem kernelOp_sub (hφ : IsKer ρ φ) (f g : AlexanderSpanierCochain₂ S D N q) : kernelOp φ (f - g) = kernelOp φ f - kernelOp φ g := by
  funext σ x
  rw [Pi.sub_apply, Pi.sub_apply, kernelOp_eq_sum hφ, kernelOp_eq_sum hφ, kernelOp_eq_sum hφ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, map_sub]

theorem kernelOp_mem_invariants_of_isKer (hφ : IsKer ρ φ) {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ invt ρ q) : kernelOp φ f ∈ invt ρ q := by
  intro γ σ x
  simp only [kernelOp]
  rw [map_finsum (ρ γ) (kernelOp_support_finite hφ f σ x)]
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
  congr 1
  funext τ
  simp only [MulAction.toPerm_apply]
  rw [hf γ τ x, ← Module.End.mul_apply, hφ.inv, Module.End.mul_apply]

theorem kernelOp_mem_vanishing_of_isKer (hφ : IsKer ρ φ) {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ van Λ N Set.univ q) :
    kernelOp φ f ∈ van Λ N Set.univ q := by
  intro p _
  have h : ∀ τ ∈ (hφ.row p.1).toFinset, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), f τ x = 0 :=
    fun τ _ => hf (τ, p.2) trivial
  filter_upwards [(Filter.eventually_all_finset _).2 h] with x hx
  rw [kernelOp_eq_sum hφ]
  exact Finset.sum_eq_zero fun τ hτ => by rw [hx τ hτ, map_zero]

def kernelPreimageSet (φ : S → S → Module.End Λ N) (C : Set (S × D)) : Set (S × D) :=
  {p | ∃ τ, φ p.1 τ ≠ 0 ∧ (τ, p.2) ∈ C}

theorem compact_kernelPreimageSet (hφ : IsKer ρ φ) {C : Set (S × D)} (hC : Cpc C) : Cpc (kernelPreimageSet φ C) := by
  refine ⟨(hC.1.biUnion fun τ _ => hφ.col τ).subset ?_, fun σ => ?_⟩
  · rintro σ ⟨p, ⟨τ, hτ, hp⟩, rfl⟩
    exact Set.mem_iUnion₂.2 ⟨τ, ⟨_, hp, rfl⟩, hτ⟩
  · have e : {x | (σ, x) ∈ kernelPreimageSet φ C} = ⋃ τ ∈ {τ | φ σ τ ≠ 0}, {x | (τ, x) ∈ C} := by
      ext x; simp [kernelPreimageSet]
    rw [e]
    exact (hφ.row σ).isCompact_biUnion fun τ _ => hC.2 τ

theorem kernelOp_mem_vanishing_compl (hφ : IsKer ρ φ) {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)} (hc : c ∈ van Λ N Cᶜ q) :
    kernelOp φ c ∈ van Λ N (kernelPreimageSet φ C)ᶜ q := by
  intro p hp
  have h : ∀ τ ∈ (hφ.row p.1).toFinset, ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), c τ x = 0 := by
    intro τ hτ
    exact hc (τ, p.2) fun hm => hp ⟨τ, by simpa using hτ, hm⟩
  filter_upwards [(Filter.eventually_all_finset _).2 h] with x hx
  rw [kernelOp_eq_sum hφ]
  exact Finset.sum_eq_zero fun τ hτ => by rw [hx τ hτ, map_zero]

theorem translateTerm_kernelOp (hφ : IsKer ρ φ) (c : AlexanderSpanierCochain₂ S D N q) (γ : Γ) (σ : S) (x : Fin (q + 1) → D) :
    tm ρ (kernelOp φ c) γ σ x = ∑ τ ∈ (hφ.row σ).toFinset, φ σ τ (tm ρ c γ τ x) := by
  have hfin : (Function.support fun τ => φ (γ • σ) (γ • τ) (c (γ • τ) fun i => γ • x i)).Finite :=
    ((hφ.row (γ • σ)).preimage (MulAction.injective γ).injOn).subset fun τ hτ =>
      show φ (γ • σ) (γ • τ) ≠ 0 from fun h0 => hτ (by simp [h0])
  simp only [tm, kernelOp]
  rw [← finsum_comp_equiv (MulAction.toPerm γ : Equiv.Perm S)]
  simp only [MulAction.toPerm_apply]
  rw [map_finsum (ρ γ⁻¹) hfin]
  simp only [ker_conj hφ]
  apply finsum_eq_sum_of_support_subset
  intro τ hτ
  simp only [Set.Finite.coe_toFinset, Set.mem_setOf_eq]
  intro h0
  apply hτ
  simp [h0]

theorem finiteAverage_kernelOp_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hφ : IsKer ρ φ) {c : AlexanderSpanierCochain₂ S D N q}
    {C : Set (S × D)} {A B : Finset Γ} (hc : c ∈ van Λ N Cᶜ q) (hA : clOf s C ⊆ A)
    (hB : clOf s (kernelPreimageSet φ C) ⊆ B) : avA ρ s B (kernelOp φ c) - kernelOp φ (avA ρ s A c) ∈ neg ρ Set.univ q := by
  refine ⟨Submodule.sub_mem _ (finiteAverage_mem_invariants hs _ _) (kernelOp_mem_invariants_of_isKer hφ (finiteAverage_mem_invariants hs _ _)), fun p _ => ?_⟩
  obtain ⟨T', hT', hev'⟩ := finiteAverage_eventually_eq_sum (ρ := ρ) hs (kernelOp_mem_vanishing_compl hφ hc) hB p
  have hcan : ∀ τ ∈ (hφ.row p.1).toFinset, ∃ T : Finset Γ, (∀ γ, γ ∈ T ↔ γ • (τ, p.2) ∈ C) ∧
      ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), avA ρ s A c τ x = ∑ γ ∈ T, tm ρ c γ τ x :=
    fun τ _ => finiteAverage_eventually_eq_sum hs hc hA (τ, p.2)
  choose! T hT hevT using hcan
  have hsub : ∀ τ ∈ (hφ.row p.1).toFinset, T τ ⊆ T' := by
    intro τ hτ γ hγ
    refine (hT' γ).2 ⟨γ • τ, ?_, (hT τ hτ γ).1 hγ⟩
    have h1 : φ p.1 τ ≠ 0 := by simpa using hτ
    show φ (γ • p.1) (γ • τ) ≠ 0
    intro h0
    apply h1
    have := hφ.inv γ p.1 τ
    rw [h0, zero_mul] at this
    ext v
    have := congrArg (fun F : Module.End Λ N => ρ γ⁻¹ (F v)) this
    simpa [Representation.inv_self_apply] using this.symm
  have hz : ∀ τ ∈ (hφ.row p.1).toFinset, ∀ γ ∈ T', ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2),
      γ ∉ T τ → tm ρ c γ τ x = 0 := by
    intro τ hτ γ _
    by_cases hm : γ ∈ T τ
    · exact Eventually.of_forall fun _ h => (h hm).elim
    · filter_upwards [translateTerm_eventually_eq_zero (ρ := ρ) (p := (τ, p.2)) hc fun h => hm ((hT τ hτ γ).2 h)] with x hx _ using hx
  filter_upwards [hev', (Filter.eventually_all_finset _).2 fun τ hτ => hevT τ hτ,
    (Filter.eventually_all_finset _).2 fun τ hτ => (Filter.eventually_all_finset T').2 (hz τ hτ)]
    with x h1 h2 h3
  rw [Pi.sub_apply, Pi.sub_apply, h1, kernelOp_eq_sum hφ, sub_eq_zero]
  simp only [translateTerm_kernelOp hφ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ hτ => ?_
  rw [h2 τ hτ, map_sum]
  symm
  refine Finset.sum_subset (hsub τ hτ) fun γ hγ hn => ?_
  rw [h3 τ hτ γ hγ hn, map_zero]

theorem average_kernelOp_mod_negligible [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hφ : IsKer ρ φ) {c : AlexanderSpanierCochain₂ S D N q}
    (hc : c ∈ compactSupportCochains₃ S D Λ N q) : avS ρ s (kernelOp φ c) - kernelOp φ (avS ρ s c) ∈ neg ρ Set.univ q := by
  obtain ⟨C, A, h⟩ := adm_of hs hc
  have hK : Adm Λ s (kernelOp φ c) (kernelPreimageSet φ C) (clOf_fin hs (compact_kernelPreimageSet hφ h.1)).toFinset :=
    ⟨compact_kernelPreimageSet hφ h.1, kernelOp_mem_vanishing_compl hφ h.2.1, by simp⟩
  have e1 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs hK
  have e2 := average_sub_finiteAverage_mem_negligible (ρ := ρ) hs h
  have e3 : kernelOp φ (avS ρ s c - avA ρ s A c) ∈ neg ρ Set.univ q := ⟨kernelOp_mem_invariants_of_isKer hφ e2.1, kernelOp_mem_vanishing_of_isKer hφ e2.2⟩
  have := Submodule.add_mem _ (Submodule.sub_mem _ e1 e3) (finiteAverage_kernelOp_mod_negligible hs hφ h.2.1 h.2.2 hK.2.2)
  convert this using 1
  rw [kernelOp_sub hφ]
  abel

end IntegralDuality.AveragingCompactCochains
end
end
section
open Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.Top
open IntegralDuality.AveragingCompactCochains

theorem indA : CompactCochainAveraging := by
  intro S D Λ N Γ _ _ _ _ _ _ _ ρ n hN
  obtain ⟨s, hs⟩ := ArithmeticGroupCohomology.Top.secEx S D Γ n hN
  have := hN.cts
  exact ⟨fun q => avS ρ s, fun q => ⟨fun c hc c' hc' => average_add_mod_negligible hs hc hc', fun x c hc => average_smul_mod_negligible hs x hc,
    fun c hc => average_mem_compactModGroup hs hc, fun c hc γ => average_translate_mod_negligible hs hc γ, fun c hc => average_mem_negligible_iff hs hc,
    fun f hf => average_surjective_mod_negligible hs hf, fun c hc => average_differential_mod_negligible hs hc, fun φ hφ c hc => average_kernelOp_mod_negligible hs hφ hc⟩⟩

end IntegralDuality.Top
end
end
section
open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactCochainsAcyclic
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂)
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {q : ℕ}

theorem qRep_mk (Pm Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) (hP : Stab ρ Pm) (hQ : Stab ρ Q) (γ : Γ) (f : Pm) :
    (qRep ρ Pm Q hP hQ).ρ γ (Submodule.mkQ (Q.comap Pm.subtype) f) =
      Submodule.mkQ (Q.comap Pm.subtype) ⟨trans ρ q γ f.1, hP γ f.1 f.2⟩ := rfl

def quotientOperator (Pm Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) (K : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q) (hKP : ∀ f ∈ Pm, K f ∈ Pm)
    (hKQ : ∀ f ∈ Q, K f ∈ Q) : (Pm ⧸ Q.comap Pm.subtype) →ₗ[Λ] (Pm ⧸ Q.comap Pm.subtype) :=
  Submodule.mapQ _ _ (K.restrict hKP) fun _ hf => hKQ _ hf

theorem quotientOperator_mk₂ (Pm Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) (K : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q) (hKP : ∀ f ∈ Pm, K f ∈ Pm)
    (hKQ : ∀ f ∈ Q, K f ∈ Q) (f : Pm) :
    quotientOperator Pm Q K hKP hKQ (Submodule.mkQ (Q.comap Pm.subtype) f) =
      Submodule.mkQ (Q.comap Pm.subtype) ⟨K f.1, hKP f.1 f.2⟩ := rfl

theorem acyc_q (Pm Q : Submodule Λ (AlexanderSpanierCochain₂ S D N q)) (hP : Stab ρ Pm) (hQ : Stab ρ Q)
    (K : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q) (hKP : ∀ f ∈ Pm, K f ∈ Pm) (hKQ : ∀ f ∈ Q, K f ∈ Q)
    (k1 : ∀ f ∈ Pm, K (K f) - K f ∈ Q)
    (k2 : ∀ γ : Γ, γ ≠ 1 → ∀ f ∈ Pm, K (trans ρ q γ (K f)) ∈ Q)
    (k3 : ∀ f ∈ Pm, ∃ F : Finset Γ, (∀ γ ∉ F, K (trans ρ q γ⁻¹ f) ∈ Q) ∧
      f - ∑ γ ∈ F, trans ρ q γ (K (trans ρ q γ⁻¹ f)) ∈ Q) (j : ℕ) :
    Subsingleton (groupHomology (qRep ρ Pm Q hP hQ) (j + 1)) := by
  let ρ₀ : Representation Λ Γ (Pm ⧸ Q.comap Pm.subtype) := (qRep ρ Pm Q hP hQ).ρ
  have hρ : ∀ (γ : Γ) (f : Pm), ρ₀ γ (Submodule.mkQ (Q.comap Pm.subtype) f) =
      Submodule.mkQ (Q.comap Pm.subtype) ⟨trans ρ q γ f.1, hP γ f.1 f.2⟩ := fun _ _ => rfl
  have key : Subsingleton (groupHomology (Rep.of ρ₀) (j + 1)) := by
    refine ArithmeticGroupCohomology.QuotientChainShortExact.acyc_of_proj (P := quotientOperator Pm Q K hKP hKQ) ?_ ?_ ?_ j
    · intro v
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ v
      rw [quotientOperator_mk₂, quotientOperator_mk₂]
      exact (Submodule.Quotient.eq _).2 (k1 f.1 f.2)
    · intro γ hγ v
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ v
      rw [quotientOperator_mk₂, hρ, quotientOperator_mk₂]
      exact (Submodule.Quotient.mk_eq_zero _).2 (k2 γ hγ f.1 f.2)
    · intro v
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ v
      obtain ⟨F, hF, hs⟩ := k3 f.1 f.2
      refine ⟨F, fun γ hγ => ?_, ?_⟩
      · rw [hρ, quotientOperator_mk₂]
        exact (Submodule.Quotient.mk_eq_zero _).2 (hF γ hγ)
      · have e : ∀ γ ∈ F, ρ₀ γ (quotientOperator Pm Q K hKP hKQ (ρ₀ γ⁻¹ (Submodule.mkQ (Q.comap Pm.subtype) f))) =
            Submodule.mkQ (Q.comap Pm.subtype) ⟨trans ρ q γ (K (trans ρ q γ⁻¹ f.1)),
              hP γ _ (hKP _ (hP γ⁻¹ f.1 f.2))⟩ := fun γ _ => by
          rw [hρ, quotientOperator_mk₂, hρ]
        rw [Finset.sum_congr rfl e, ← map_sum]
        refine (Submodule.Quotient.eq _).2 ?_
        show (f - ∑ γ ∈ F, _ : Pm).1 ∈ Q
        rw [Submodule.coe_sub, Submodule.coe_sum]
        exact hs
  exact key

end IntegralDuality.CompactCochainsAcyclic

open Topology Filter CategoryTheory
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactCochainsAcyclic
open IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat IsInvariantOpen Nice IsSec Small)
open IntegralDuality.AveragingCompactCochains
open ArithmeticGroupCohomology.QuotientChainShortExact (clAt clOf clAt_ev clOf_of clOf_fin cpc_preimage_inv_smul)
open ArithmeticGroupCohomology.DiagonalVanishingSplitting (compactSupportSet_union₂ compactSupportSet_empty₂)
variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ]
  [MulAction Γ S] [MulAction Γ D] {ρ : Representation Λ Γ N}
variable {s : S × D → Γ} {q : ℕ}

def cutLinear (χ : S × D → Prop) (q : ℕ) : AlexanderSpanierCochain₂ S D N q →ₗ[Λ] AlexanderSpanierCochain₂ S D N q where
  toFun := cut χ
  map_add' f g := by
    funext σ x
    by_cases h : χ (σ, x 0) <;> simp [cut, h]
  map_smul' a f := by
    funext σ x
    by_cases h : χ (σ, x 0) <;> simp [cut, h]

theorem cutLinear_apply (χ : S × D → Prop) (f : AlexanderSpanierCochain₂ S D N q) : cutLinear (Λ := Λ) χ q f = cut χ f := rfl

theorem stab_van [ContinuousConstSMul Γ D] : Stab ρ (van Λ N (Set.univ : Set (S × D)) q) := by
  intro γ f hf
  have hc : f ∈ van Λ N (∅ : Set (S × D))ᶜ q := by simpa using hf
  intro p _
  filter_upwards [translateTerm_eventually_eq_zero (ρ := ρ) hc (γ := γ⁻¹) (p := p) (by simp)] with x hx
  simpa [tm, IntegralDuality.Top.trans] using hx

theorem trans_ev [ContinuousConstSMul Γ D] {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)} (hc : c ∈ van Λ N Cᶜ q)
    {γ : Γ} {p : S × D} (hp : γ⁻¹ • p ∉ C) :
    ∀ᶠ x in 𝓝 (fun _ : Fin (q + 1) => p.2), trans ρ q γ c p.1 x = 0 := by
  filter_upwards [translateTerm_eventually_eq_zero (ρ := ρ) hc hp] with x hx
  simpa [tm, IntegralDuality.Top.trans] using hx

theorem dif_trans (γ : Γ) (f : AlexanderSpanierCochain₂ S D N q) :
    dif Λ q (trans ρ q γ f) = trans ρ (q + 1) γ (dif Λ q f) := by
  funext σ x
  simp only [dif, IntegralDuality.Top.trans, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]

theorem stable_cocyclesModGerms [ContinuousConstSMul Γ D] (hs : IsSec Γ s) : Stab ρ (compactSupportCocycles S D Λ N q) := by
  intro γ f hf
  refine ⟨translate_mem_compactCochains hs hf.1 γ, ?_⟩
  show dif Λ q (trans ρ q γ f) ∈ van Λ N Set.univ (q + 1)
  rw [dif_trans]
  exact stab_van γ _ hf.2

theorem cut_van {χ : S × D → Prop} {f : AlexanderSpanierCochain₂ S D N q} {U : Set (S × D)} (hf : f ∈ van Λ N U q) :
    cut χ f ∈ van Λ N U q := fun p hp => vanishesNearDiagonal_cut (Or.inl (hf p hp))

theorem cut_mem_compactCochains {χ : S × D → Prop} {f : AlexanderSpanierCochain₂ S D N q} (hf : f ∈ compactSupportCochains₃ S D Λ N q) : cut χ f ∈ compactSupportCochains₃ S D Λ N q := by
  obtain ⟨C, hC, h⟩ := mem_compactCochains.1 hf
  exact mem_compactCochains.2 ⟨C, hC, cut_van h⟩

theorem cut_one_idem (f : AlexanderSpanierCochain₂ S D N q) (χ : S × D → Prop) : cut χ (cut χ f) = cut χ f := by
  funext σ x
  by_cases h : χ (σ, x 0) <;> simp [cut, h]

theorem cut_trans_cut (hs : IsSec Γ s) {γ : Γ} (hγ : γ ≠ 1) (f : AlexanderSpanierCochain₂ S D N q) :
    cut (fun p => s p = 1) (trans ρ q γ (cut (fun p => s p = 1) f)) = 0 := by
  funext σ x
  have e : s (γ⁻¹ • σ, γ⁻¹ • x 0) = γ⁻¹ * s (σ, x 0) := hs.1 γ⁻¹ (σ, x 0)
  by_cases h : s (σ, x 0) = 1
  · simp [cut, h, Top.trans, e, hγ]
  · simp [cut, h]

theorem sub_cut_van (hs : IsSec Γ s) {f : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)} {A : Finset Γ}
    (h : Adm Λ s f C A) : f - cut (fun p => s p ∈ A) f ∈ van Λ N Set.univ q := by
  have e3 : f - cut (fun p => s p ∈ A) f = cut (fun p => ¬ s p ∈ A) f := by
    funext σ x; by_cases h' : s (σ, x 0) ∈ A <;> simp [cut, h']
  rw [e3]
  intro p _
  by_cases hp : p ∈ C
  · refine vanishesNearDiagonal_cut (Or.inr ?_)
    filter_upwards [clAt_ev hs p] with y hy
    exact not_not.2 (h.2.2 ⟨p, hp, hy⟩)
  · exact vanishesNearDiagonal_cut (Or.inl (h.2.1 p hp))

theorem acyclic_compactCochains_quotient [ContinuousConstSMul Γ D] (hs : IsSec Γ s) (hP : Stab ρ (compactSupportCochains₃ S D Λ N q))
    (hQ : Stab ρ (van Λ N (Set.univ : Set (S × D)) q)) (j : ℕ) :
    Subsingleton (groupHomology (qRep ρ (compactSupportCochains₃ S D Λ N q) (van Λ N Set.univ q) hP hQ) (j + 1)) := by
  refine acyc_q _ _ hP hQ (cutLinear (fun p => s p = 1) q) (fun f hf => by rw [cutLinear_apply]; exact cut_mem_compactCochains hf)
    (fun f hf => by rw [cutLinear_apply]; exact cut_van hf)
    ?_ ?_ ?_ j
  · intro f _
    rw [cutLinear_apply, cutLinear_apply, cut_one_idem, sub_self]
    exact Submodule.zero_mem _
  · intro γ hγ f _
    rw [cutLinear_apply, cutLinear_apply, cut_trans_cut hs hγ]
    exact Submodule.zero_mem _
  · intro f hf
    obtain ⟨C, A, h⟩ := adm_of hs hf
    refine ⟨A, fun γ hγ p _ => ?_, ?_⟩
    · rw [cutLinear_apply]
      by_cases hp : γ⁻¹⁻¹ • p ∈ C
      · refine vanishesNearDiagonal_cut (Or.inr ?_)
        refine Filter.not_frequently.1 fun h1 => hγ ?_
        have := h.2.2 (clOf_of hs h1 hp)
        simpa using this
      · exact vanishesNearDiagonal_cut (Or.inl ((adm_trans hs h γ⁻¹).2.1 p hp))
    · have e := sum_trans_cut (ρ := ρ) hs A f
      simp only [cutLinear_apply]
      rw [e]
      exact sub_cut_van hs h

end IntegralDuality.CompactCochainsAcyclic
end
end
end
