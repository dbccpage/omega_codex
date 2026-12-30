import Gln.Results.AllFields.NonSemisimple.Steps
import Gln.Results.AllFields.Constituents.TensorFactors
import Gln.Results.AllFields.Constituents.FiniteGeneration
import Gln.Results.AllFields.Constituents.LocalComponents

set_option autoImplicit false

open NumberField
open scoped Classical

namespace SectionsAndComplements.Close.Gs
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (GK Pl)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepComparison (Fa Fin' IsAdelicLieCompactSubmodule)
open InducedModule

namespace Con
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

inductive IsStabilityOperator : (Fa K n → Fa K n) → Prop
  | re (w X) : IsStabilityOperator (lieDerivativeAlong (jR w) X)
  | co (w X) : IsStabilityOperator (lieDerivativeAlong (jC w) X)
  | cj (w X) : IsStabilityOperator (lieDerivativeAlong ((jC w).comp (RamanujanSelberg.cj n)) X)
  | inf (k) : k ∈ LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanMaximalCompactGL K n → IsStabilityOperator (rt ((k, 1) : GK K n))
  | fin (g) : IsStabilityOperator (rt ((1, g) : GK K n))

theorem stable_iff_forall_operator_mem₂ {V : Submodule ℂ (Fa K n)} : IsAdelicLieCompactSubmodule V ↔ ∀ o, IsStabilityOperator o → ∀ φ ∈ V, o φ ∈ V := by
  refine ⟨fun s o a φ m => ?_, fun s φ m => ⟨⟨fun w X => s _ (.re w X) φ m, fun w => ⟨fun X => s _ (.co w X) φ m, fun X => s _ (.cj w X) φ m⟩⟩,
    fun k c => s _ (.inf k c) φ m, fun g => s _ (.fin g) φ m⟩⟩
  cases a with
  | re w X => exact (s φ m).1.1 w X
  | co w X => exact ((s φ m).1.2 w).1 X
  | cj w X => exact ((s φ m).1.2 w).2 X
  | inf k c => exact (s φ m).2.1 k c
  | fin g => exact (s φ m).2.2 g

variable {M : Submodule ℂ (Fa K n)}

def ops (M : Submodule ℂ (Fa K n)) : Set (Module.End ℂ M) := {D | ∃ o, IsStabilityOperator o ∧ ∀ f, (D f).1 = o f.1}

theorem st_comap {V} (s : IsAdelicLieCompactSubmodule V) : St (ops M) (V.comap M.subtype) := fun D ⟨o, a, e⟩ x m =>
  show (D x).1 ∈ V from (e x).symm ▸ stable_iff_forall_operator_mem₂.1 s o a _ m

variable (s : IsAdelicLieCompactSubmodule M) (fin : ∀ φ ∈ M, Fin' φ)
include s fin

theorem exists_op {o} (a : IsStabilityOperator o) : ∃ D : Module.End ℂ M, ∀ f, (D f).1 = o f.1 := by
  obtain ⟨D, e⟩ : ∃ D : Fa K n →ₗ[ℂ] Fa K n, ∀ φ ∈ M, D φ = o φ := by
    have d (φ m) := ((finC K n).2.2.1 φ (fin φ m)).2.2.2.2.2
    cases a with
    | re w X => exact TypeSpaceFiniteDim.exists_linearMap_eq_lieDeriv _ X M fun φ m => ((d φ m).1 w X).2
    | co w X => exact TypeSpaceFiniteDim.exists_linearMap_eq_lieDeriv _ X M fun φ m => (((d φ m).2 w).1 X).2
    | cj w X => exact TypeSpaceFiniteDim.exists_linearMap_eq_lieDeriv _ X M fun φ m => (((d φ m).2 w).2 X).2
    | inf k c => exact ⟨SymplecticTransfer.rtL _, fun _ _ => rfl⟩
    | fin g => exact ⟨SymplecticTransfer.rtL _, fun _ _ => rfl⟩
  exact ⟨D.restrict fun φ m => (e φ m).symm ▸ stable_iff_forall_operator_mem₂.1 s o a φ m, fun f => e _ f.2⟩

theorem stable_map_subtype {N} (t : St (ops M) N) : IsAdelicLieCompactSubmodule (N.map M.subtype) := stable_iff_forall_operator_mem₂.2 fun o a => by
  rintro _ ⟨f, m, rfl⟩
  obtain ⟨D, e⟩ := exists_op s fin a
  exact ⟨D f, t D ⟨o, a, e⟩ f m, e f⟩
end Con

open SectionsAndComplements.Close.Gs.Con in
theorem st_constituent : St_factor → St_constituent := by
  intro factor sch K _ _ r m h π y hy anti S τ hτ
  obtain ⟨H, act, away, com, fin⟩ := factor K r m h π
  have sM : IsAdelicLieCompactSubmodule (globalInducedModule π) := indSt K r m h π
  have fM (φ) (a : φ ∈ globalInducedModule π) : Fin' φ := (((ind0 K r m h π).1 φ).1 a).1
  let σ (v : Pl K) : Representation ℂ _ (localInducedModule π h v) := LocalHarmonicAnalysis.Jac.sub (IsotypicModuleQuotient.rightRegularFunctionRep₂ _ _) _ IsotypicModuleQuotient.invariant_smoothInduction
  have hσ (v g f) : (H v (σ v g) f).1 = rt (finitePlaceEmbeddingGL v g) f.1 := act v g _ (fun _ => rfl) f
  have cm {D : Module.End ℂ (globalInducedModule π)} {o : Fa K _ → Fa K _} {v} (e : ∀ f, (D f).1 = o f.1) (c : ∀ t (f f' : globalInducedModule π), f'.1 = o f.1 → (H v t f').1 = o (H v t f).1) (t) :
      Commute D (H v t) := LinearMap.ext fun f => Subtype.ext ((e _).trans (c t f _ (e f)).symm)
  have dec : ∀ D ∈ ops (globalInducedModule π), ∀ v, ∃ g, D * H v (σ v g) ∈ ops (globalInducedModule π) ∧ ∀ t, Commute (D * H v (σ v g)) (H v t) := by
    rintro D ⟨o, a, e⟩ v
    have one (c : ∀ t, Commute D (H v t)) : ∃ g, D * H v (σ v g) ∈ ops (globalInducedModule π) ∧ ∀ t, Commute (D * H v (σ v g)) (H v t) :=
      ⟨1, by rw [map_one, map_one, mul_one]; exact ⟨⟨o, a, e⟩, c⟩⟩
    cases a with
    | re w X => exact one (cm e fun t f f' => (away v t f f').1.1 w X)
    | co w X => exact one (cm e fun t f f' => ((away v t f f').1.2 w).1 X)
    | cj w X => exact one (cm e fun t f f' => ((away v t f f').1.2 w).2 X)
    | inf k c => exact one (cm e fun t f f' => (away v t f f').2.1 k c)
    | fin g =>
      obtain ⟨b, hb⟩ : ∃ b, b = (finitePlaceProjection v ((1, g) : GK K (∑ i, m i)))⁻¹ := ⟨_, rfl⟩
      have u : ((1, g) : GK K (∑ i, m i)) * finitePlaceEmbeddingGL v b = (1, g * (finitePlaceEmbeddingGL v b).2) := Prod.ext (by simp [AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst]) rfl
      have e' (f) : ((D * H v (σ v b)) f).1 = rt ((1, g * (finitePlaceEmbeddingGL v b).2) : GK K _) f.1 := by
        rw [Module.End.mul_apply, e, hσ, ← u]
        exact funext fun x => congrArg f.1 (mul_assoc _ _ _)
      refine ⟨b, ⟨_, .fin _, e'⟩, cm e' fun t f f' => (away v t f f').2.2 _ ?_⟩
      rw [← u, map_mul, show finitePlaceProjection v (finitePlaceEmbeddingGL v b) = b from ((placeStructure_holds K).2 v).sec _ b, hb, mul_inv_cancel]
  obtain ⟨U, UM, fd, gen⟩ := ind_fg sch h π y hy anti
  choose A AI inv q top eqv using fun v : S => (hτ v v.2).2
  have : Nontrivial (globalInducedModule π) := Submodule.nontrivial_iff_ne_bot.2 (InducedIrreducibleQuotient.inducedModule_ne_bot ind0 IsobaricSumTheory.a2I h π)
  have inj := (globalInducedModule π).injective_subtype
  obtain ⟨N₀, N, s₀, s₁, lt, max, loc, e, eN, ⟨z, ez⟩, ce⟩ := exists_constituent (ι := S) (fun v => H v)
    (fun v w s t c => com v w s t fun a => c (Subtype.ext a)) (fun v => σ v) (fun D d v => dec D d v) (fun v => fin v)
    (fun v g => ⟨_, .fin (finitePlaceEmbeddingGL v.1 g).2, hσ v g⟩) (U := U.comap (globalInducedModule π).subtype)
    ((Submodule.fg_iff_finiteDimensional _).2 (Submodule.comapSubtypeEquivOfLe UM).symm.finiteDimensional)
    (fun V s l => Submodule.map_injective_of_injective inj ((gen _ (stable_map_subtype sM fM s) (Submodule.map_subtype_le _ _)
      fun x a => ⟨⟨x, UM a⟩, l a, rfl⟩).trans (Submodule.map_subtype_top _).symm))
    (fun v => (τ v).π) (fun v => (hτ v v.2).1.2) (fun v => (A v).comap (localInducedModule π h v).subtype) (fun v => q v ∘ₗ (localInducedModule π h v).subtype)
    fun v => ⟨by rw [Submodule.map_comp, Submodule.map_comap_subtype, inf_eq_right.2 (AI v), top], fun g x a => ⟨inv v g _ a, eqv v g _ a⟩⟩
  have mem {V : Submodule ℂ (globalInducedModule π)} {f : globalInducedModule π} : f.1 ∈ V.map (globalInducedModule π).subtype ↔ f ∈ V :=
    ⟨fun ⟨_, a, b⟩ => inj b ▸ a, fun a => ⟨f, a, rfl⟩⟩
  have le := Submodule.map_subtype_le (globalInducedModule π) N
  have irr : AutomorphicRepComparison.IsIrreducibleAdelicSubquotient (N₀.map (globalInducedModule π).subtype) (N.map (globalInducedModule π).subtype) := by
    refine ⟨stable_map_subtype sM fM s₀, stable_map_subtype sM fM s₁, Submodule.map_strictMono_of_injective inj lt, fun V s a b => ?_⟩
    have back : (V.comap (globalInducedModule π).subtype).map (globalInducedModule π).subtype = V := by rw [Submodule.map_comap_subtype, inf_eq_right.2 (b.trans le)]
    have two := max _ (st_comap s) (Submodule.map_le_iff_le_comap.1 a) fun x c => mem.1 (b c)
    exact two.imp (fun c => back.symm.trans (congrArg _ c)) fun c => back.symm.trans (congrArg _ c)
  obtain ⟨p, hp⟩ := LinearMap.exists_extend ((globalInducedModule π).subtype ∘ₗ e)
  have pe (f : globalInducedModule π) : p f.1 = (e f).1 := LinearMap.congr_fun hp f
  have pN (a) (b : a ∈ globalInducedModule π) : p a ∈ N.map (globalInducedModule π).subtype := (pe ⟨a, b⟩).symm ▸ mem.2 (eN _)
  have plt : globalInducedModule π ⊓ (N₀.map (globalInducedModule π).subtype).comap p < globalInducedModule π :=
    inf_lt_left.2 fun c => ez (mem.1 (pe z ▸ c z.2))
  have pc {D : Module.End ℂ (globalInducedModule π)} {o : Fa K _ → Fa K _} (d : ∀ f, (D f).1 = o f.1) (c : ∀ v : S, ∀ t, Commute D (H v t)) (a) (b : a ∈ globalInducedModule π) : p (o a) = o (p a) := by
    rw [← d ⟨a, b⟩, pe, pe ⟨a, b⟩, ← d]
    exact congrArg Subtype.val (LinearMap.congr_fun (ce D c).eq _).symm
  have po {o} (a : IsStabilityOperator o) (c : ∀ v t (f f' : globalInducedModule π), f'.1 = o f.1 → (H v t f').1 = o (H v t f).1) : ∀ a ∈ globalInducedModule π, p (o a) = o (p a) :=
    let ⟨_, d⟩ := exists_op sM fM a
    pc d fun v => cm d (c v)
  refine ⟨_, _, irr, le, fun v hv => ?_, fun v hv => loc_move h π irr p pN plt le v fun g => pc (hσ v g) fun w t => com v w _ t fun c => hv (c ▸ w.2),
    inf_move h π irr p pN plt y hy anti ⟨fun w X => po (.re w X) fun v t f f' => (away v t f f').1.1 w X,
      fun w => ⟨fun X => po (.co w X) fun v t f f' => ((away v t f f').1.2 w).1 X, fun X => po (.cj w X) fun v t f f' => ((away v t f f').1.2 w).2 X⟩⟩
      fun k c => po (.inf k c) fun v t f f' => (away v t f f').2.1 k c⟩
  obtain ⟨T, ⟨u, hu⟩, hT⟩ := loc ⟨v, hv⟩
  exact ⟨(globalInducedModule π).subtype ∘ₗ T, ⟨u, fun c => hu (mem.1 c)⟩, fun u => ⟨mem.2 (hT u).1, fun g => ⟨_, (hT u).2 g, congrArg ((T _).1 - ·) (hσ v g _)⟩⟩⟩

end SectionsAndComplements.Close.Gs
