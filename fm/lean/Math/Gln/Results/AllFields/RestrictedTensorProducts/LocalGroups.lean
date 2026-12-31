import Gln.Results.AllFields.RestrictedTensorProducts.Steps
import Gln.Functoriality.Statements.CentreFiniteness.PlaceLocalGroups
import Gln.Functoriality.Statements.AutomorphicForms.IrreducibleQuotient.OpenSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators

set_option autoImplicit false

open NumberField Filter Matrix NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicRepComparison.Z.P (iR iC iJ realPlaceInclusion_apply₂ iC_eq_zero_single iJ_eq_zero_single_conj)
open RamanujanSelberg.AdelicModelIsomorphism (map_emb_one map_emb_self jInf_conj)

namespace Groups
section general
variable {H : Type} [Group H]
theorem rightTranslate_one₂ (φ : H → ℂ) : rt 1 φ = φ := funext fun g => congrArg φ (mul_one g)
theorem rightTranslate_mul (a b : H) (φ : H → ℂ) : rt (a * b) φ = rt a (rt b φ) := funext fun g => congrArg φ (mul_assoc g a b).symm
def keeps (R : (H → ℂ) → (H → ℂ) → Prop) : Submonoid H where
  carrier := {x | ∀ φ ψ, R φ ψ → R (rt x φ) (rt x ψ)}
  one_mem' := fun φ ψ h => by rw [rightTranslate_one₂, rightTranslate_one₂]; exact h
  mul_mem' := fun {a b} ha hb φ ψ h => by rw [rightTranslate_mul, rightTranslate_mul]; exact ha _ _ (hb _ _ h)
theorem keeps_prod {R : (H → ℂ) → (H → ℂ) → Prop} {I : Type} (x : I → H) (h : ∀ i, x i ∈ keeps R) (l : List I) :
    (l.map x).prod ∈ keeps R := list_prod_mem fun y hy => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact h i
theorem comp_prod {I B : Type} [Monoid B] (x : I → H) (p : H →* B) (w : I) (h : ∀ i, w ≠ i → p (x i) = 1) (l : List I) (hl : l.Nodup) :
    (w ∈ l → p (l.map x).prod = p (x w)) ∧ (w ∉ l → p (l.map x).prod = 1) := by
  induction l with
  | nil => exact ⟨fun m => absurd m List.not_mem_nil, fun _ => map_one p⟩
  | cons i l ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 hl
    obtain ⟨a, b⟩ := ih n2
    rw [List.map_cons, List.prod_cons, map_mul]
    by_cases e : w = i
    · subst e
      exact ⟨fun _ => by rw [b n1, mul_one], fun m => absurd List.mem_cons_self m⟩
    · rw [h i e, one_mul]
      exact ⟨fun m => a ((List.mem_cons.1 m).resolve_left e), fun m => b fun q => m (List.mem_cons_of_mem _ q)⟩
theorem act_mem {𝕜 : Type} [RCLike 𝕜] {n : ℕ} (j : GL (Fin n) 𝕜 →* H) (U : Submodule ℂ (H → ℂ)) (φ : H → ℂ)
    (hk : ∀ k ∈ UnitaryMatrices n 𝕜, rt (j k) φ ∈ U) (hX : ∀ X, lie j X φ ∈ U) (o : UnitaryMatrices n 𝕜 ⊕ Matrix (Fin n) (Fin n) 𝕜) : act j o φ ∈ U := by
  rcases o with k | X
  · exact hk k.1 k.2
  · exact hX X
end general

section unitary
variable {A B : Type} [CommRing A] [CommRing B] [StarRing A] [StarRing B] {n : ℕ}
theorem emb_mem (ι : A →ₙ+* B) (hι : ∀ x, ι (star x) = star (ι x)) {k : GL (Fin n) A} (hk : k ∈ UnitaryMatrices n A) : emb ι k ∈ UnitaryMatrices n B := by
  have e : (k⁻¹).val = star k.val := Units.inv_eq_of_mul_eq_one_right (mem_unitaryGroup_iff.1 hk)
  have s : star (emb ι k).val = (emb ι k⁻¹).val := by
    show star (1 + (k.val - 1).map ι : Matrix (Fin n) (Fin n) B) = 1 + ((k⁻¹).val - 1).map ι
    have t : star k.val - 1 = star (k.val - 1) := by rw [star_sub, star_one]
    have u : star ((k.val - 1).map ι) = (star (k.val - 1)).map ι := Matrix.ext fun a b => (hι ((k.val - 1) b a)).symm
    rw [e, star_add, star_one, t, u]
  show (emb ι k).val ∈ unitaryGroup (Fin n) B
  rw [mem_unitaryGroup_iff, s, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
theorem map_mem (p : A →+* B) (hp : ∀ x, p (star x) = star (p x)) {k : GL (Fin n) A} (hk : k ∈ UnitaryMatrices n A) :
    GeneralLinearGroup.map p k ∈ UnitaryMatrices n B := by
  show k.val.map p ∈ unitaryGroup (Fin n) B
  have s : star (k.val.map p) = (star k.val).map p := Matrix.ext fun a b => (hp (k.val b a)).symm
  have t : k.val * star k.val = 1 := mem_unitaryGroup_iff.1 hk
  rw [mem_unitaryGroup_iff, s, ← Matrix.map_mul, t, Matrix.map_one _ (map_zero p) (map_one p)]
end unitary

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def finiteAdeleSingle (v : Pl F) : v.adicCompletion F →ₙ+* FiniteAdeleRingOf F where
  toFun x := RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v x
  map_zero' := RestrictedProduct.single_zero ..
  map_add' _ _ := RestrictedProduct.single_add ..
  map_mul' x y := by
    refine Eq.trans ?_ (RestrictedProduct.single_mul ..); rw [RestrictedProduct.single_eq_same]
def finiteAdelicEmbedding (v : Pl F) : GL (Fin n) (v.adicCompletion F) →* GL (Fin n) (FiniteAdeleRingOf F) := emb (finiteAdeleSingle v)
theorem adelicInclusion_finiteAdelicEmbedding (v : Pl F) (g : GL (Fin n) (v.adicCompletion F)) : finiteAdelicInclusion (finiteAdelicEmbedding v g) = finitePlaceEmbedding v g :=
  AutomorphicRepComparison.Z.P.emb_emb _ (finiteAdeleSingle v) _ (fun _ => rfl) g
theorem component_finiteAdelicEmbedding_self (v : Pl F) (g : GL (Fin n) (v.adicCompletion F)) : cp v (finiteAdelicEmbedding v g) = g :=
  map_emb_self (finiteAdeleSingle v) (AutomorphicRepresentationsGL.ev v) (fun x => RestrictedProduct.single_eq_same (fun w : Pl F => w.adicCompletionIntegers F) v x) g
theorem component_finiteAdelicEmbedding_of_ne {v w : Pl F} (e : w ≠ v) (g : GL (Fin n) (v.adicCompletion F)) : cp w (finiteAdelicEmbedding v g) = 1 :=
  map_emb_one (finiteAdeleSingle v) (AutomorphicRepresentationsGL.ev w) (fun x => RestrictedProduct.single_eq_of_ne (fun w : Pl F => w.adicCompletionIntegers F) x e) g
theorem parts_iff {h : GL (Fin n) (FiniteAdeleRingOf F)} {g : ∀ v : Pl F, GL (Fin n) (v.adicCompletion F)} : Parts h g ↔ ∀ v, g v = cp v h :=
  ⟨fun H v => Units.ext (Matrix.ext fun a b => H v a b), fun H v a b => congrArg (fun x : GL (Fin n) (v.adicCompletion F) => x.val a b) (H v)⟩
theorem eventually_component_mem_integral (h : GL (Fin n) (FiniteAdeleRingOf F)) : ∀ᶠ v in cofinite, cp v h ∈ KO v n :=
  (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ h).mono fun v m => (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL (v := v) (n := n)).ge m
def stab (φ : AdelicFunction F n) : Subgroup (GL (Fin n) (FiniteAdeleRingOf F)) where
  carrier := {k | rt (finiteAdelicInclusion k) φ = φ}
  one_mem' := (congrArg (rt · φ) (map_one finiteAdelicInclusion)).trans (rightTranslate_one₂ φ)
  mul_mem' := fun {a b} ha hb => by
    show rt (finiteAdelicInclusion (a * b)) φ = φ
    rw [map_mul, rightTranslate_mul, show rt (finiteAdelicInclusion b) φ = φ from hb, show rt (finiteAdelicInclusion a) φ = φ from ha]
  inv_mem' := fun {a} ha => by
    have t : rt (finiteAdelicInclusion a⁻¹) (rt (finiteAdelicInclusion a) φ) = φ := by rw [← rightTranslate_mul, ← map_mul, inv_mul_cancel, map_one, rightTranslate_one₂]
    rwa [show rt (finiteAdelicInclusion a) φ = φ from ha] at t
theorem level {φ : AdelicFunction F n} (hφ : SmFin φ) : ∃ S : Finset (Pl F), ∀ k : GL (Fin n) (FiniteAdeleRingOf F), (∀ v, cp v k ∈ KO v n) →
    (∀ v ∈ S, cp v k = 1) → rt (finiteAdelicInclusion k) φ = φ := by
  obtain ⟨S, hS⟩ := InducedModule.TypeSpaceFiniteDim.exists_finset_trivial_at_mem_open_subgroup (J := stab φ) hφ.level
  exact ⟨S, fun k a b => hS k (AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => (RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL (v := v) (n := n)).le (a v)) b⟩

theorem atInf_of {P : ∀ (𝕜 : Type) [RCLike 𝕜], (GL (Fin n) 𝕜 →* G F n) → Prop} (a : ∀ w, P ℝ (realPlaceEmbedding₂ w)) (b : ∀ w, P ℂ (complexPlaceAdelicEmbedding w))
    (c : ∀ w : ComplexPlace F, P ℂ (infinitePlaceEmbedding w.1 ((ringEquivComplexOfIsComplex w.2).trans starRingAut))) : AtInf P := by
  intro w
  by_cases r : w.IsReal
  · refine ⟨fun E => ?_, fun E _ => (AutomorphicRepComparison.Z.P.no_real_complex (ringEquivRealOfIsReal r) E).elim⟩
    rw [AutomorphicRepComparison.Z.P.real_unique E (ringEquivRealOfIsReal r)]
    exact a ⟨w, r⟩
  · have q := not_isReal_iff_isComplex.1 r
    refine ⟨fun E => (AutomorphicRepComparison.Z.P.no_real_complex E (ringEquivComplexOfIsComplex q)).elim, fun E cE => ?_⟩
    rcases AutomorphicRepComparison.Z.P.conj_cases (F := F) ⟨w, q⟩ E cE with t | t
    · rw [t]; exact b ⟨w, q⟩
    · rw [t]; exact c ⟨w, q⟩
theorem jRe_eq (w : RealPlace F) (x : GL (Fin n) ℝ) : realPlaceEmbedding₂ w x = jArch (emb (iR w) x) := AutomorphicRepComparison.Z.P.jInf_eq _ _ _ (AutomorphicRepComparison.Z.P.single_real_place_eq w) x
theorem jCo_eq (w : ComplexPlace F) (x : GL (Fin n) ℂ) : complexPlaceAdelicEmbedding w x = jArch (emb (iC w) x) := AutomorphicRepComparison.Z.P.jInf_eq _ _ _ (AutomorphicRepComparison.Z.P.single_complex_place_eq w) x
omit [NumberField F] in
theorem iR_map_star (w : RealPlace F) (x : ℝ) : iR w (star x) = star (iR w x) :=
  Prod.ext (funext fun _ => rfl) (star_zero _).symm
theorem iC_map_star (w : ComplexPlace F) (x : ℂ) : iC w (star x) = star (iC w x) :=
  Prod.ext (star_zero _).symm (funext fun v => by
    by_cases c : v = w
    · subst c; simp [iC_eq_zero_single]
    · simp [iC_eq_zero_single, c])
theorem iJ_map_star (w : ComplexPlace F) (x : ℂ) : iJ w (star x) = star (iJ w x) := iC_map_star w (star x)
theorem atInf_maximalCompact : AtInf (F := F) (n := n) fun 𝕜 _ j => ∀ k ∈ UnitaryMatrices n 𝕜, ∃ κ ∈ UnitaryMatrices n (InfiniteAdeleSpace F), j k = jArch κ :=
  atInf_of (fun w k hk => ⟨_, emb_mem _ (iR_map_star w) hk, jRe_eq w k⟩) (fun w k hk => ⟨_, emb_mem _ (iC_map_star w) hk, jCo_eq w k⟩)
    fun w k hk => ⟨_, emb_mem _ (iJ_map_star w) hk, AutomorphicRepComparison.Z.P.jInf_eq _ _ _ (AutomorphicRepComparison.Z.P.single_complex_conj_place_eq w) k⟩
theorem of_atInf (P : ∀ (𝕜 : Type) [RCLike 𝕜], (GL (Fin n) 𝕜 →* G F n) → Prop) (h : AtInf P) : (∀ w, P ℝ (realPlaceEmbedding₂ w)) ∧ ∀ w, P ℂ (complexPlaceAdelicEmbedding w) :=
  ⟨fun w => (h w.1).1 _, fun w => (h w.1).2 _ (AutomorphicRepComparison.Z.P.cC w)⟩
def pR (w : RealPlace F) : InfiniteAdeleSpace F →+* ℝ := (Pi.evalRingHom (fun _ : RealPlace F => ℝ) w).comp (RingHom.fst _ _)
def complexPlaceProjection₂ (w : ComplexPlace F) : InfiniteAdeleSpace F →+* ℂ := (Pi.evalRingHom (fun _ : ComplexPlace F => ℂ) w).comp (RingHom.snd _ _)
omit [NumberField F] in
theorem pR_apply_eq_fst (w : RealPlace F) (x : InfiniteAdeleSpace F) : pR w x = x.1 w := rfl
omit [NumberField F] in
theorem complexPlaceProjection_apply (w : ComplexPlace F) (x : InfiniteAdeleSpace F) : complexPlaceProjection₂ w x = x.2 w := rfl
omit [NumberField F] in
theorem arch_ext {g h : GL (Fin n) (InfiniteAdeleSpace F)} (a : ∀ w, GeneralLinearGroup.map (pR w) g = GeneralLinearGroup.map (pR w) h)
    (b : ∀ w, GeneralLinearGroup.map (complexPlaceProjection₂ w) g = GeneralLinearGroup.map (complexPlaceProjection₂ w) h) : g = h :=
  Units.ext (Matrix.ext fun i j => Prod.ext (funext fun w => congrArg (fun x : GL (Fin n) ℝ => x.val i j) (a w))
    (funext fun w => congrArg (fun x : GL (Fin n) ℂ => x.val i j) (b w)))
def part (k : GL (Fin n) (InfiniteAdeleSpace F)) : RealPlace F ⊕ ComplexPlace F → GL (Fin n) (InfiniteAdeleSpace F)
  | .inl w => emb (iR w) (GeneralLinearGroup.map (pR w) k)
  | .inr w => emb (iC w) (GeneralLinearGroup.map (complexPlaceProjection₂ w) k)
theorem prod_part (k : GL (Fin n) (InfiniteAdeleSpace F)) : ∃ l : List (RealPlace F ⊕ ComplexPlace F), (l.map (part k)).prod = k := by
  have := Fintype.ofFinite (RealPlace F ⊕ ComplexPlace F)
  refine ⟨Finset.univ.toList, arch_ext (fun w => ?_) fun w => ?_⟩
  · refine ((comp_prod (part k) (GeneralLinearGroup.map (pR w)) (.inl w) ?_ _ (Finset.nodup_toList _)).1
      (Finset.mem_toList.2 (Finset.mem_univ _))).trans (map_emb_self (iR w) (pR w) (fun x => by simp [pR_apply_eq_fst, realPlaceInclusion_apply₂]) _)
    rintro (v | v) e
    · have c : w ≠ v := fun q => e (congrArg Sum.inl q)
      exact map_emb_one (iR v) (pR w) (fun x => by simp [pR_apply_eq_fst, realPlaceInclusion_apply₂, c]) _
    · exact map_emb_one (iC v) (pR w) (fun _ => rfl) _
  · refine ((comp_prod (part k) (GeneralLinearGroup.map (complexPlaceProjection₂ w)) (.inr w) ?_ _ (Finset.nodup_toList _)).1
      (Finset.mem_toList.2 (Finset.mem_univ _))).trans (map_emb_self (iC w) (complexPlaceProjection₂ w) (fun x => by simp [complexPlaceProjection_apply, iC_eq_zero_single]) _)
    rintro (v | v) e
    · exact map_emb_one (iR v) (complexPlaceProjection₂ w) (fun _ => rfl) _
    · have c : w ≠ v := fun q => e (congrArg Sum.inr q)
      exact map_emb_one (iC v) (complexPlaceProjection₂ w) (fun x => by simp [complexPlaceProjection_apply, iC_eq_zero_single, c]) _
theorem matrix_conj_exp (X Y : Matrix (Fin n) (Fin n) ℂ) (h : X.map (starRingEnd ℂ) = Y) :
    cj n (Matrix.isUnit_exp X).unit = (Matrix.isUnit_exp Y).unit := by
  refine Units.ext ?_
  have e : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.map (starRingEnd ℂ) = Aᴴᵀ := fun A => Matrix.ext fun _ _ => rfl
  show (NormedSpace.exp X : Matrix (Fin n) (Fin n) ℂ).map (starRingEnd ℂ) = NormedSpace.exp Y
  rw [e, ← Matrix.exp_conjTranspose, ← Matrix.exp_transpose, ← h, e X]
theorem lie_conj (w : InfinitePlace F) (E : w.Completion ≃+* ℂ) (X : Matrix (Fin n) (Fin n) ℂ) (φ : AdelicFunction F n) :
    lie (infinitePlaceEmbedding w (E.trans starRingAut)) X φ = lie (infinitePlaceEmbedding w E) (X.map (starRingEnd ℂ)) φ := by
  refine funext fun g => congrArg (deriv · (0 : ℝ)) (funext fun t : ℝ => congrArg (fun z => φ (g * z)) ?_)
  refine (jInf_conj w E _).trans (congrArg (infinitePlaceEmbedding w E) (matrix_conj_exp _ _ (Matrix.ext fun a b => ?_)))
  simp
end Groups
open Groups

theorem restrict : Restrict := by
  intro F _ _ n
  refine ⟨fun v g => ⟨finiteAdelicEmbedding v g, adelicInclusion_finiteAdelicEmbedding v g, parts_iff.2 fun w => ?_⟩, atInf_maximalCompact, of_atInf, fun U hU p o φ hφ => ?_⟩
  · by_cases e : w = v
    · subst e
      rw [Pi.mulSingle_eq_same, component_finiteAdelicEmbedding_self]
    · rw [Pi.mulSingle_eq_of_ne e, component_finiteAdelicEmbedding_of_ne e]
  · obtain ⟨h1, h2, h3⟩ := hU φ hφ
    obtain ⟨lr, lc⟩ := of_atInf _ h1
    rcases p with v | w | w
    · have t : ∀ g : GL (Fin n) (v.adicCompletion F), rt (finitePlaceEmbedding v g) φ ∈ U := fun g => by
        rw [← adelicInclusion_finiteAdelicEmbedding]
        exact h3 _
      exact t o
    · refine act_mem (realPlaceEmbedding₂ w) U φ (fun k hk => ?_) (lr w) o
      rw [jRe_eq]
      exact h2 _ (emb_mem _ (iR_map_star w) hk)
    · refine act_mem (complexPlaceAdelicEmbedding w) U φ (fun k hk => ?_) (lc w) o
      rw [jCo_eq]
      exact h2 _ (emb_mem _ (iC_map_star w) hk)

theorem approx : Approx := by
  intro F _ _ n
  refine ⟨fun φ hφ => ?_, fun h => ⟨⟨fun v => cp v h, parts_iff.2 fun _ => rfl⟩, fun g hg => ?_⟩⟩
  · obtain ⟨S, hS⟩ := level hφ
    filter_upwards [S.eventually_cofinite_notMem] with v hv k hk
    rw [← adelicInclusion_finiteAdelicEmbedding]
    refine hS _ (fun w => ?_) fun w hw => component_finiteAdelicEmbedding_of_ne (fun q : w = v => hv (q ▸ hw)) k
    by_cases e : w = v
    · subst e
      rw [component_finiteAdelicEmbedding_self]; exact hk
    · rw [component_finiteAdelicEmbedding_of_ne e]; exact one_mem _
  · obtain rfl : g = fun v => cp v h := funext (parts_iff.1 hg)
    refine ⟨eventually_component_mem_integral h, fun φ hφ => ?_⟩
    obtain ⟨S, hS⟩ := level hφ
    have fin := eventually_cofinite.1 (eventually_component_mem_integral h)
    refine ⟨S ∪ fin.toFinset, fun l nd hl => ?_⟩
    have c := fun w => comp_prod (fun v => finiteAdelicEmbedding v (cp v h)) (cp w) w (fun v e => component_finiteAdelicEmbedding_of_ne e _) l nd
    have e : finiteAdelicInclusion (l.map fun v => finiteAdelicEmbedding v (cp v h)).prod = (l.map fun v => finitePlaceEmbedding v (cp v h)).prod := by
      rw [map_list_prod, List.map_map]
      exact congrArg (fun x => (l.map x).prod) (funext fun v => adelicInclusion_finiteAdelicEmbedding v _)
    generalize (l.map fun v => finiteAdelicEmbedding v (cp v h)).prod = P at c e
    have one : ∀ w ∈ l, cp w (P⁻¹ * h) = 1 := fun w m => by
      rw [map_mul, map_inv, (c w).1 m, component_finiteAdelicEmbedding_self, inv_mul_cancel]
    have fix : rt (finiteAdelicInclusion (P⁻¹ * h)) φ = φ := by
      refine hS _ (fun w => ?_) fun w hw => one w (hl w (Finset.mem_union_left _ hw))
      by_cases m : w ∈ l
      · rw [one w m]; exact one_mem _
      · rw [map_mul, map_inv, (c w).2 m, inv_one, one_mul]
        exact by_contra fun q => m (hl w (Finset.mem_union_right _ (fin.mem_toFinset.2 q)))
    have t : rt (finiteAdelicInclusion h) φ = rt (finiteAdelicInclusion P) (rt (finiteAdelicInclusion (P⁻¹ * h)) φ) := by rw [← rightTranslate_mul, ← map_mul, mul_inv_cancel_left]
    rw [t, fix, e]

theorem generate : Generate := by
  intro F _ _ n R hR φ ψ r
  obtain ⟨sφ, sψ, op⟩ := hR φ ψ r
  refine ⟨atInf_of (fun w X => op (.inr (.inl w)) (Sum.inr X)) (fun w X => op (.inr (.inr w)) (Sum.inr X)) fun w X => ?_,
    fun k hk => ?_, fun h => ?_⟩
  · rw [lie_conj, lie_conj]
    exact op (.inr (.inr w)) (Sum.inr (X.map (starRingEnd ℂ)))
  · obtain ⟨l, hl⟩ := prod_part k
    have m : (l.map (jArch ∘ part k)).prod ∈ keeps R := by
      refine keeps_prod _ ?_ l
      rintro (w | w) φ' ψ' r'
      · have t : R (rt (realPlaceEmbedding₂ w (GeneralLinearGroup.map (pR w) k)) φ') (rt (realPlaceEmbedding₂ w (GeneralLinearGroup.map (pR w) k)) ψ') :=
          (hR φ' ψ' r').2.2 (.inr (.inl w)) (Sum.inl ⟨_, map_mem (pR w) (fun _ => rfl) hk⟩)
        rw [jRe_eq] at t
        exact t
      · have t : R (rt (complexPlaceAdelicEmbedding w (GeneralLinearGroup.map (complexPlaceProjection₂ w) k)) φ') (rt (complexPlaceAdelicEmbedding w (GeneralLinearGroup.map (complexPlaceProjection₂ w) k)) ψ') :=
          (hR φ' ψ' r').2.2 (.inr (.inr w)) (Sum.inl ⟨_, map_mem (complexPlaceProjection₂ w) (fun _ => rfl) hk⟩)
        rw [jCo_eq] at t
        exact t
    rw [← List.map_map, ← map_list_prod, hl] at m
    exact m φ ψ r
  · obtain ⟨⟨g, hg⟩, H⟩ := (approx F n).2 h
    obtain ⟨S, hS⟩ := (H g hg).2 φ sφ
    obtain ⟨T, hT⟩ := (H g hg).2 ψ sψ
    rw [hS (S ∪ T).toList (Finset.nodup_toList _) fun v m => Finset.mem_toList.2 (Finset.mem_union_left _ m),
      hT (S ∪ T).toList (Finset.nodup_toList _) fun v m => Finset.mem_toList.2 (Finset.mem_union_right _ m)]
    exact keeps_prod (R := R) (fun v => finitePlaceEmbedding v (g v)) (fun v φ' ψ' r' => (hR φ' ψ' r').2.2 (.inl v) (g v)) _ φ ψ r

end MainClauses.ArithmeticGeometry.FlathDecomposition
