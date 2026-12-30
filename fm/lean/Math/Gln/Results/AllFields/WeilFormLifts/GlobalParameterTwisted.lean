import Gln.Results.AllFields.WeilFormLifts.GlobalParameterConjugates
import Gln.Results.AllFields.Lifts.NormalMatrices
import Gln.Results.AllFields.WeilForm.Parameters
import Gln.Results.AllFields.BlockLifts.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr.Glob
open MainClauses.ArithmeticGeometry FunctorialLifts Lin
open Model (Has)
open CharactersWithLocalConditions (Fld Gal Qb)
open AutomorphicTensorProduct (Isob)
open AutomorphicRepresentation (Fam)
open LocalLanglandsTheory (Datum inc)
open WeilDeligneTheory (WW ptV)
open Transfer (Grp)
open AllSums (Rep Given mat)
open AllSums.Core (mat_coe)
open FunctorialOperations (characterAt)
open FunctorialOperations (ComplexLGroup)

variable {D : Datum} {pos : D.Z → ℝ} (g : Given D pos) {k : Fld} [NumberField k] {s : ℕ} {K : Fin s → Fld} [∀ i, NumberField (K i)] {m : ℕ} {Y : Isob k} {ρ : Rep D k m}

def twisted {n : Fin s → ℕ} (x : Fin s → ℝ) (φ : Grp D k →* LocalLanglandsTheory.LGroup k K n) : Grp D k →* ComplexLGroup k K n :=
  FunctorialOperations.Std.twist x φ (fun z => pos z) fun a b => (congrArg ofReal (g.2.2.2.1.add a b)).trans (ofReal_add ..)

section
variable {f : ∀ i, Isob (K i)} (hf : ∀ i, k ≤ K i ∧ AutomorphicTensorProduct.Unit (f i)) (x : Fin s → ℝ) {φ : Grp D k →* Lift.L k f} (h : Transfer.IsGlobal D k f φ)
include hf h

theorem trace_twisted (i) {p y a σ} {z : Grp D k} (w : σ ∈ WW (K i) (D.prime p y)) (e : z = D.loc p y σ a) :
    ((twisted g x φ z).left i (1 : Gal k)).val.trace = characterAt ((f i).map (normTwist (x i))) (D.prime p y) σ a := by
  have cA := (LocalLanglandsTheory.localGlobal.2 D g.2.2.1).1
  obtain ⟨R, t, v⟩ := Transfer.Global.entry (Pairs.base g.2.2.1) cA hf h i
  have := v z 1 1 (map_one _) (by
    rw [OneMemClass.coe_one, inv_one, one_mul, mul_one, e]
    exact loc_mem g w a)
  rw [inv_one, one_mul, mul_one, e, (cA _ _ _ _ t).fin p y a σ w] at this
  rw [FunctorialOperations.characterAt_twist, FunctorialOperations.characterAt_tempered _ _ _ (cA _ _ _ _ t).temperedFin, ← this, ← g.2.2.2.1.finite _ p y a _ σ w, ← e, mul_comm (x i : ℂ)]
  exact (congrArg trace (FunctorialOperations.mul_central ..)).trans (trace_smul ..)

theorem galois_lift {r : ComplexLGroup k K _ →* GL (Fin m) ℂ} (hol : FunctorialOperations.IsHolomorphic r) (y : FunctorialOperations.IsComplexLift f x r Y) (e : ∀ z, ρ z = r (twisted g x φ z)) :
    AllSums.IsParameter Y ρ := by
  obtain ⟨l⟩ := (grand_riemann_langlands_lFunctions_holds.2 k s K f hf).2.1
  refine of_local g ((congrArg IsSemisimple (MonoidHom.ext e : ρ.toMonoidHom = r.comp (twisted g x φ))).mpr (Normal.normal hol fun z => ⟨φ z, pos z, rfl⟩)) fun v p u q a z σ w j => ?_
  have H : ∀ P, (ptV k v).P = P → ∀ l₀, Lift.IsFin k f P l₀ → ∀ b (t : ℝ), (∀ c : ℝ, exp (c * t) = WeilDeligneTheory.nrm k P c b.1) →
      (r (FunctorialOperations.compact (l₀ b) * FunctorialOperations.central x t)).val.trace = characterAt Y P b.1 b.2 := by
    rintro _ rfl l₀ h₀ b t c
    obtain ⟨d, -, i⟩ := Lift.fin_conj Lift.s_unitary (l.isFin v) h₀
    have z : (FunctorialOperations.central x t : ComplexLGroup k K fun i => AutomorphicTensorProduct.rank (f i)) = FunctorialOperations.central x (WeilDeligneTheory.deg k (ptV k v).P b.1 * Real.log (ptV k v).q) :=
      SemidirectProduct.ext (funext₂ fun i _ => Units.ext (by
        rw [FunctorialOperations.central_val, FunctorialOperations.central_val, mul_comm, c]
        exact congrArg (· • _) (FunctorialOperations.exp_deg (ptV k v) b.1 (x i)).symm)) rfl
    rw [← (y l).1 v b, FunctorialOperations.normTwistFinite, ← z, i, map_mul FunctorialOperations.compact, map_mul FunctorialOperations.compact, map_inv, mul_assoc, ← FunctorialOperations.central_comm, ← mul_assoc, mul_assoc (FunctorialOperations.compact d),
      map_mul r, map_mul r, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]
  obtain ⟨l₀, h₀, b⟩ := h.fin p u
  obtain ⟨z', b, c⟩ := b (⟨σ, w⟩, a)
  obtain rfl : z' = z := Subtype.ext (b.trans j.symm)
  have := H _ q.symm l₀ h₀ (⟨σ, w⟩, a) (pos z') fun c => j ▸ g.2.2.2.1.finite k p u a c σ w
  rw [c] at this
  rw [e]
  exact this

omit hf h in
include g in
theorem weil_lift {𝒲} {Φ : Grp D k →* WeilForm.L 𝒲 k f} (h : WeilForm.IsGlobal D Φ) {R} (y : WeilForm.IsLift R Y) (ss : IsSemisimple ρ.toMonoidHom) (e : ∀ z, (ρ z).val = R (Φ z)) :
    AllSums.IsParameter Y ρ := of_local g ss fun _ p u _ a z σ w j => by
  obtain ⟨l₀, h₀, b⟩ := h.1.fin p u
  obtain ⟨z', b, c⟩ := b (⟨σ, w⟩, a)
  obtain rfl : z' = z := Subtype.ext (b.trans j.symm)
  obtain ⟨ι, i, v⟩ := h.2.fin p u
  obtain ⟨l, rfl, q⟩ := WeilForm.Core.exists_over l₀ (ι.comp (MonoidHom.fst _ _)) fun b => Subtype.ext ((i.gal b.1).trans (h₀ b).1.symm)
  have q' (b) : (l b).right = ι b.1 := DFunLike.congr_fun q b
  rw [e, show Φ z' = l (⟨σ, w⟩, a) from SemidirectProduct.ext (congrArg SemidirectProduct.left c.symm :) ((v ⟨σ, w⟩ a z' j).trans (q' (⟨σ, w⟩, a)).symm)]
  exact y.fin _ l _ ((Pairs.base g.2.2.1).weil.max p u).1 ⟨h₀, ι, i, q'⟩
end

variable {A : ∀ i, Isob (K i)} {n : Fin s → ℕ} (S : BlockLifts.Splitting k A n) {φ : Grp D k →* Lift.L k S.f} (h : Transfer.IsGlobal D k S.f φ)

omit [NumberField k] in
theorem val_base (z i) (u : Gal k) : ((S.β (twisted g S.x φ z)).left i u).val = reindex (S.isBlockEmbedding.choose i) (S.isBlockEmbedding.choose i)
    (blockDiagonal' fun j : {j // S.p j = i} => exp (pos z * S.x j) • ((φ z).left j u).val) :=
  ((S.isBlockEmbedding.choose_spec _).2 i u).trans (congrArg (fun Z => reindex _ _ (blockDiagonal' Z)) (funext fun _ => FunctorialOperations.mul_central ..))

include h

omit [NumberField k] in
theorem right_base (z) : (S.β (twisted g S.x φ z)).right.1 = D.gal z := (congrArg Subtype.val ((S.isBlockEmbedding.right _).trans (mul_one _))).trans (h.galois z)

omit [NumberField k] in
theorem continuous_base : Continuous fun z => (S.β (twisted g S.x φ z)).left := continuous_pi fun i => continuous_pi fun u => by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective u
  have c : Continuous fun z : Grp D k => pos z := g.2.2.2.1.cont.comp continuous_subtype_val
  have d (j : {j // S.p j = i}) : Continuous fun z => (φ z).left j u := continuous_pi_iff.1 (continuous_pi_iff.1 h.cont j) u
  refine FunctorialOperations.Std.continuous_of_val ?_
  rw [funext fun z => val_base g S z i u]
  exact continuous_blocks _ c (fun j : {j // S.p j = i} => S.x j) d

theorem entry_base (le : ∀ i, k ≤ K i) (i) : ∃ R : Rep D (K i) (n i), AllSums.IsParameter (A i) R ∧
    ∀ z' (z : Grp D k), z'.val = z.val → R z' = (S.β (twisted g S.x φ z)).left i (1 : Gal k) := by
  let c : Grp D (K i) →* Grp D k := Subgroup.inclusion (Subgroup.comap_mono (k.fixingSubgroup_le (le i)))
  let R : Rep D (K i) (n i) := ⟨.mk' (fun z => (S.β (twisted g S.x φ (c z))).left i (1 : Gal k)) fun a b => by
    rw [map_mul, map_mul, map_mul]
    refine congrArg (fun y => _ * (S.β (twisted g S.x φ (c b))).left i y) ((LocalLanglandsTheory.FunctorialityConsequences.fix_iff _ 1 1).2 ?_)
    rw [OneMemClass.coe_one, inv_one, one_mul, mul_one, right_base g S h]
    exact a.2, (continuous_apply _).comp ((continuous_apply i).comp ((continuous_base g S h).comp (continuous_subtype_val.subtype_mk _)))⟩
  refine ⟨R, of_local g (Normal.semisimple 1 fun z => ⟨_, (mul_one _).trans (one_mul _).symm, normal_blocks _ _ _ (val_base g S (c z) i 1)⟩) fun _ p y _ a z σ w e => ?_,
    fun z' z e => by rw [show z = c z' from Subtype.ext e.symm]; rfl⟩
  refine (S.isBlockEmbedding.trace_block _ i 1).trans ?_
  rw [S.isSplitting.sum (fun _ B => characterAt B (D.prime p y) σ a) (fun _ => FunctorialOperations.characterAt_zero ..) fun _ _ _ => FunctorialOperations.characterAt_add ..]
  exact Finset.sum_congr rfl fun j q => trace_twisted g (fun j => ⟨le _, S.isSplitting.1 j⟩) S.x h j ((Finset.mem_filter.1 q).2 ▸ w) e

end SectionsAndComplements.Close.Gr.Glob
