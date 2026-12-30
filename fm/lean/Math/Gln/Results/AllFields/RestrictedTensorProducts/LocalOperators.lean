import Gln.Results.AllFields.RestrictedTensorProducts.Steps
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.RealGroups.LanglandsQuotients.SumOfImages

set_option autoImplicit false

open NumberField Filter Matrix PiTensorProduct Module
open scoped TensorProduct Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LocalCorrespondence (lf)
open LanglandsQuotient (IsGKSubmodule)

namespace LocalOperators
section
variable {O X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {W V : Submodule ℂ X} {N Q : Submodule ℂ Y}

theorem mk_eq (f g : V) : (W.submoduleOf V).mkQ f = (W.submoduleOf V).mkQ g ↔ f.1 - g.1 ∈ W := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact Iff.rfl

theorem mk_zero (f : V) : (W.submoduleOf V).mkQ f = 0 ↔ f.1 ∈ W := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact Iff.rfl

theorem lift_iff {D : O → X → X} {E : O → Y → Y} {a : O → End ℂ (Subquotient₂ W V)} {b : O → End ℂ (Subquotient₂ N Q)} (hN : N ≤ Q)
    (ha : Induces W V D a) (hb : Induces N Q E b) :
    (∃ T : Y →ₗ[ℂ] X, (∃ f ∈ Q, T f ∉ W) ∧ (∀ f ∈ N, T f ∈ W) ∧ ∀ f ∈ Q, T f ∈ V ∧ ∀ o, T (E o f) - D o (T f) ∈ W) ↔
      Occurs b a := by
  constructor
  · rintro ⟨T, ⟨f, hf, hn⟩, h0, h⟩
    let T₁ : Q →ₗ[ℂ] V := T.restrict fun f hf => (h f hf).1
    refine ⟨(N.submoduleOf Q).mapQ (W.submoduleOf V) T₁ fun y hy => h0 y.1 hy, fun e => hn ?_, fun o y => ?_⟩
    · exact (mk_zero (T₁ ⟨f, hf⟩)).1 (LinearMap.congr_fun e ((N.submoduleOf Q).mkQ ⟨f, hf⟩))
    · obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨h1, e1⟩ := hb o y
      obtain ⟨h2, e2⟩ := ha o (T₁ y)
      rw [e1]
      exact ((mk_eq (T₁ ⟨_, h1⟩) ⟨_, h2⟩).2 ((h y.1 y.2).2 o)).trans e2.symm
  · rintro ⟨u, hu, he⟩
    obtain ⟨s, hs⟩ := (W.submoduleOf V).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
    obtain ⟨T, hT⟩ := (V.subtype ∘ₗ s ∘ₗ u ∘ₗ (N.submoduleOf Q).mkQ).exists_extend
    have t : ∀ y : Q, T y.1 = (s (u ((N.submoduleOf Q).mkQ y))).1 := fun y => LinearMap.congr_fun hT y
    have s' : ∀ x, (W.submoduleOf V).mkQ (s x) = x := fun x => LinearMap.congr_fun hs x
    refine ⟨T, ?_, fun f hf => ?_, fun f hf => ⟨?_, fun o => ?_⟩⟩
    · by_contra c
      refine hu (LinearMap.ext fun y => ?_)
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
      have h1 : T y.1 ∈ W := by_contra fun d => c ⟨y.1, y.2, d⟩
      rw [t] at h1
      exact (s' _).symm.trans ((mk_zero _).2 h1)
    · have h1 := t ⟨f, hN hf⟩
      rw [(mk_zero (W := N) ⟨f, hN hf⟩).2 hf, map_zero, map_zero] at h1
      rw [show T f = 0 from h1]
      exact W.zero_mem
    · rw [show T f = _ from t ⟨f, hf⟩]
      exact Subtype.property _
    · obtain ⟨h1, e1⟩ := hb o ⟨f, hf⟩
      obtain ⟨h2, e2⟩ := ha o (s (u ((N.submoduleOf Q).mkQ ⟨f, hf⟩)))
      rw [show T (E o f) = _ from t ⟨_, h1⟩, show T f = _ from t ⟨f, hf⟩]
      refine (mk_eq _ ⟨_, h2⟩).1 ((s' _).trans (Eq.trans ?_ e2))
      rw [s']
      exact (congrArg u e1.symm).trans (he o _)

theorem induce (D : X → X) (hV : ∀ f ∈ V, D f ∈ V) (hW : ∀ f ∈ W, D f ∈ W)
    (add : ∀ f ∈ V, ∀ g ∈ V, D (f + g) = D f + D g) (smul : ∀ c : ℂ, ∀ f ∈ V, D (c • f) = c • D f) :
    ∃ A : End ℂ (Subquotient₂ W V), ∀ f : V, ∃ h : D f.1 ∈ V, A (Submodule.mkQ _ f) = Submodule.mkQ _ ⟨D f.1, h⟩ := by
  let D₁ : V →ₗ[ℂ] V :=
    { toFun := fun f => ⟨D f.1, hV _ f.2⟩
      map_add' := fun f g => Subtype.ext (add _ f.2 _ g.2)
      map_smul' := fun c f => Subtype.ext (smul c _ f.2) }
  exact ⟨(W.submoduleOf V).mapQ (W.submoduleOf V) D₁ fun f hf => hW f.1 hf, fun f => ⟨hV _ f.2, rfl⟩⟩
end

theorem emb_comm {A A' B : Type} [CommRing A] [CommRing A'] [CommRing B] {n : ℕ} (ι : A →ₙ+* B) (ι' : A' →ₙ+* B)
    (h : ∀ x y, ι x * ι' y = 0) (g : GL (Fin n) A) (g' : GL (Fin n) A') : emb ι g * emb ι' g' = emb ι' g' * emb ι g := by
  have e1 : (g.val - 1).map ι * (g'.val - 1).map ι' = 0 := Matrix.ext fun a b => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => h _ _
  have e2 : (g'.val - 1).map ι' * (g.val - 1).map ι = 0 := Matrix.ext fun a b => by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ => (mul_comm _ _).trans (h _ _)
  refine Units.ext ?_
  show (1 + (g.val - 1).map ι) * (1 + (g'.val - 1).map ι') = (1 + (g'.val - 1).map ι') * (1 + (g.val - 1).map ι)
  simp only [mul_add, add_mul, e1, e2, one_mul, mul_one]
  abel

section
variable {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜'] {n : ℕ} {H H' : Type} [Group H] [Group H']

theorem rightTranslate_comm {h h' : H} (c : h * h' = h' * h) (φ : H → ℂ) : rt h (rt h' φ) = rt h' (rt h φ) := funext fun g => by
  show φ (g * h * h') = φ (g * h' * h)
  rw [mul_assoc, mul_assoc, c]

theorem rightTranslate_act_comm {j : GL (Fin n) 𝕜 →* H} {h : H} (c : ∀ b, h * j b = j b * h) (o) (φ : H → ℂ) :
    rt h (act j o φ) = act j o (rt h φ) := by
  rcases o with k | X
  · exact rightTranslate_comm (c _) φ
  · funext g
    show deriv (fun t : ℝ => φ (g * h * j (AutomorphicRepresentationsGL.matrixExpGL X t))) 0 = deriv (fun t : ℝ => φ (g * j (AutomorphicRepresentationsGL.matrixExpGL X t) * h)) 0
    simp only [mul_assoc, c]

theorem act_act {j : GL (Fin n) 𝕜 →* H} {j' : GL (Fin n) 𝕜' →* H} (c : ∀ a b, j a * j' b = j' b * j a) {φ : H → ℂ}
    (l : ∀ X Y, lie j X (lie j' Y φ) = lie j' Y (lie j X φ)) (o o') : act j o (act j' o' φ) = act j' o' (act j o φ) := by
  rcases o with k | X
  · exact rightTranslate_act_comm (c _) o' φ
  · rcases o' with k | Y
    · exact (rightTranslate_act_comm (fun b => (c b _).symm) (.inr X) φ).symm
    · exact l X Y

def DifferentiableAlongSubgroups (j : GL (Fin n) 𝕜 →* H) (φ : H → ℂ) : Prop := ∀ X g, DifferentiableAt ℝ (fun t : ℝ => φ (g * j (AutomorphicRepresentationsGL.matrixExpGL X t))) 0

theorem act_add {j : GL (Fin n) 𝕜 →* H} {φ ψ : H → ℂ} (h : DifferentiableAlongSubgroups j φ) (h' : DifferentiableAlongSubgroups j ψ) (o) :
    act j o (φ + ψ) = act j o φ + act j o ψ := by
  rcases o with k | X
  · rfl
  · exact funext fun x => deriv_fun_add (h X x) (h' X x)

theorem act_smul {j : GL (Fin n) 𝕜 →* H} {φ : H → ℂ} (h : DifferentiableAlongSubgroups j φ) (c : ℂ) (o) : act j o (c • φ) = c • act j o φ := by
  rcases o with k | X
  · rfl
  · exact funext fun x => deriv_const_mul c (h X x)

variable {e : H → H'} (he : ∀ a b, e (a * b) = e a * e b)
include he

theorem dif_comp {j : GL (Fin n) 𝕜 →* H} {i : GL (Fin n) 𝕜 →* H'} (hj : ∀ a, e (j a) = i a) {ψ : H' → ℂ} (h : DifferentiableAlongSubgroups i ψ) :
    DifferentiableAlongSubgroups j (ψ ∘ e) := fun X g => by
  show DifferentiableAt ℝ (fun t : ℝ => ψ (e (g * j (AutomorphicRepresentationsGL.matrixExpGL X t)))) 0
  simp only [he, hj]
  exact h X _

theorem lie_comp {j : GL (Fin n) 𝕜 →* H} {i : GL (Fin n) 𝕜 →* H'} (hj : ∀ a, e (j a) = i a) (X) (ψ : H' → ℂ) :
    lie j X (ψ ∘ e) = AutomorphicRepresentationsGL.lieDerivativeAlong i X ψ ∘ e := funext fun g => by
  unfold lie AutomorphicRepresentationsGL.lieDerivativeAlong AutomorphicRepresentationsGL.matrixExpGL
  simp only [Function.comp_apply, he, hj]

theorem lie_lie {j : GL (Fin n) 𝕜 →* H} {i : GL (Fin n) 𝕜 →* H'} (hj : ∀ a, e (j a) = i a) {j' : GL (Fin n) 𝕜' →* H}
    {i' : GL (Fin n) 𝕜' →* H'} (hj' : ∀ a, e (j' a) = i' a) {ψ : H' → ℂ} {X Y}
    (h : AutomorphicRepresentationsGL.lieDerivativeAlong i X (AutomorphicRepresentationsGL.lieDerivativeAlong i' Y ψ) = AutomorphicRepresentationsGL.lieDerivativeAlong i' Y (AutomorphicRepresentationsGL.lieDerivativeAlong i X ψ)) :
    lie j X (lie j' Y (ψ ∘ e)) = lie j' Y (lie j X (ψ ∘ e)) := by
  rw [lie_comp he hj', lie_comp he hj, lie_comp he hj, lie_comp he hj', h]
end

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {𝕜 𝕜' : Type} [RCLike 𝕜] [RCLike 𝕜']

theorem fin_fin {v v' : Pl F} (h : v ≠ v') (g g') : finitePlaceEmbedding (n := n) v g * finitePlaceEmbedding v' g' = finitePlaceEmbedding v' g' * finitePlaceEmbedding v g :=
  emb_comm _ _ (fun x y => Prod.ext (mul_zero _) (by
    refine Eq.trans (RestrictedProduct.single_mul (fun w : Pl F => w.adicCompletionIntegers F) v x _).symm ?_
    show RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v
      (x * RestrictedProduct.single (fun w : Pl F => w.adicCompletionIntegers F) v' y v) = 0
    rw [RestrictedProduct.single_eq_of_ne _ y h, mul_zero, RestrictedProduct.single_zero])) g g'

theorem fin_inf (v : Pl F) (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (g g') :
    finitePlaceEmbedding (n := n) v g * infinitePlaceEmbedding w e g' = infinitePlaceEmbedding w e g' * finitePlaceEmbedding v g :=
  emb_comm _ _ (fun _ _ => Prod.ext (zero_mul _) (mul_zero _)) g g'

theorem inf_inf {w w' : InfinitePlace F} (h : w ≠ w') (e : w.Completion ≃+* 𝕜) (e' : w'.Completion ≃+* 𝕜') (g g') :
    infinitePlaceEmbedding (n := n) w e g * infinitePlaceEmbedding w' e' g' = infinitePlaceEmbedding w' e' g' * infinitePlaceEmbedding w e g :=
  emb_comm _ _ (fun x y => Prod.ext (funext fun u => by
    show Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm x) u *
      Pi.single (M := fun w : InfinitePlace F => w.Completion) w' (e'.symm y) u = 0
    by_cases c : u = w
    · rw [Pi.single_eq_of_ne (fun d : u = w' => h (c.symm.trans d)), mul_zero]
    · rw [Pi.single_eq_of_ne c, zero_mul]) (mul_zero _)) g g'

theorem model {φ : AdelicFunction F n} (h : SmFin φ) : ∃ (e : G F n ≃ₜ* GK F n) (ψ : GK F n → ℂ), IsAdelicModelComparison e ∧ RankinSelbergTheory.Sm ψ ∧ φ = ψ ∘ e := by
  obtain ⟨e, he⟩ := exists_adelicModelComparison F n
  have c : φ = (φ ∘ e.symm) ∘ e := funext fun g => congrArg φ (e.symm_apply_apply g).symm
  exact ⟨e, φ ∘ e.symm, he, ((AutomorphicRepComparison.e1 AutomorphicRepComparison.e0 F n e he (φ ∘ e.symm)).1.1 (c ▸ h)).sm, c⟩

theorem dif {φ : AdelicFunction F n} (h : SmFin φ) : (∀ w, DifferentiableAlongSubgroups (realPlaceEmbedding₂ w) φ) ∧ ∀ w, DifferentiableAlongSubgroups (complexPlaceAdelicEmbedding w) φ := by
  obtain ⟨e, ψ, he, s, rfl⟩ := model h
  exact ⟨fun w => dif_comp (map_mul e) (AdelicModelIsomorphism.e_re he w) ((AutomorphicRepComparison.CapelliOperators.good_R w).dif ψ s),
    fun w => dif_comp (map_mul e) (AdelicModelIsomorphism.e_co he w) ((AutomorphicRepComparison.CapelliOperators.good_C w).dif ψ s)⟩

theorem glob_add (p : Place F) (o : Op n p) {φ ψ : AdelicFunction F n} (h : SmFin φ) (h' : SmFin ψ) :
    globalOperatorAction p o (φ + ψ) = globalOperatorAction p o φ + globalOperatorAction p o ψ := by
  rcases p with v | w | w
  · rfl
  · exact act_add ((dif h).1 w) ((dif h').1 w) o
  · exact act_add ((dif h).2 w) ((dif h').2 w) o

theorem glob_smul (p : Place F) (o : Op n p) (c : ℂ) {φ : AdelicFunction F n} (h : SmFin φ) : globalOperatorAction p o (c • φ) = c • globalOperatorAction p o φ := by
  rcases p with v | w | w
  · rfl
  · exact act_smul ((dif h).1 w) c o
  · exact act_smul ((dif h).2 w) c o

section
open AutomorphicRepComparison.CapelliOperators (inc_R inc_C realPlace_inclusion_commute_of_ne cm_CC cm_RC)
open InducedModule.SumOfImages (lie_comm)
variable {φ : AdelicFunction F n} (h : SmFin φ)
include h

theorem re_re {w w' : RealPlace F} (d : w ≠ w') (a a') :
    act (realPlaceEmbedding₂ w) a (act (realPlaceEmbedding₂ w') a' φ) = act (realPlaceEmbedding₂ w') a' (act (realPlaceEmbedding₂ w) a φ) := by
  obtain ⟨e, ψ, he, s, rfl⟩ := model h
  refine act_act (j := realPlaceEmbedding₂ w) (j' := realPlaceEmbedding₂ w') (inf_inf (w := w.1) (w' := w'.1) (fun q => d (Subtype.ext q)) _ _) (fun X Y => ?_) a a'
  exact lie_lie (map_mul e) (AdelicModelIsomorphism.e_re he w) (AdelicModelIsomorphism.e_re he w') (lie_comm (inc_R w) (inc_R w') (realPlace_inclusion_commute_of_ne d) X Y ψ s)

theorem re_co (w : RealPlace F) (w' : ComplexPlace F) (a a') :
    act (realPlaceEmbedding₂ w) a (act (complexPlaceAdelicEmbedding w') a' φ) = act (complexPlaceAdelicEmbedding w') a' (act (realPlaceEmbedding₂ w) a φ) := by
  obtain ⟨e, ψ, he, s, rfl⟩ := model h
  have d : w.1 ≠ w'.1 := fun q => InfinitePlace.not_isReal_iff_isComplex.2 w'.2 (q ▸ w.2)
  refine act_act (j := realPlaceEmbedding₂ w) (j' := complexPlaceAdelicEmbedding w') (inf_inf d _ _) (fun X Y => ?_) a a'
  exact lie_lie (map_mul e) (AdelicModelIsomorphism.e_re he w) (AdelicModelIsomorphism.e_co he w') (lie_comm (inc_R w) (inc_C w') (cm_RC w w') X Y ψ s)

theorem co_co {w w' : ComplexPlace F} (d : w ≠ w') (a a') :
    act (complexPlaceAdelicEmbedding w) a (act (complexPlaceAdelicEmbedding w') a' φ) = act (complexPlaceAdelicEmbedding w') a' (act (complexPlaceAdelicEmbedding w) a φ) := by
  obtain ⟨e, ψ, he, s, rfl⟩ := model h
  refine act_act (j := complexPlaceAdelicEmbedding w) (j' := complexPlaceAdelicEmbedding w') (inf_inf (w := w.1) (w' := w'.1) (fun q => d (Subtype.ext q)) _ _) (fun X Y => ?_) a a'
  exact lie_lie (map_mul e) (AdelicModelIsomorphism.e_co he w) (AdelicModelIsomorphism.e_co he w') (lie_comm (inc_C w) (inc_C w') (cm_CC d) X Y ψ s)
end

theorem glob_comm (p p' : Place F) (c : p ≠ p') (o : Op n p) (o' : Op n p') {φ : AdelicFunction F n} (h : SmFin φ) :
    globalOperatorAction p o (globalOperatorAction p' o' φ) = globalOperatorAction p' o' (globalOperatorAction p o φ) := by
  rcases p with v | w | w <;> rcases p' with v' | w' | w'
  · have d : v ≠ v' := fun d => c (by rw [d])
    have := rightTranslate_comm (fin_fin (n := n) d o o') φ
    exact this
  · have := rightTranslate_act_comm (j := realPlaceEmbedding₂ w') (fin_inf v w'.1 _ o) o' φ
    exact this
  · have := rightTranslate_act_comm (j := complexPlaceAdelicEmbedding w') (fin_inf v w'.1 _ o) o' φ
    exact this
  · have := (rightTranslate_act_comm (j := realPlaceEmbedding₂ w) (fin_inf v' w.1 _ o') o φ).symm
    exact this
  · have d : w ≠ w' := fun d => c (by rw [d])
    have := re_re h d o o'
    exact this
  · have := re_co h w w' o o'
    exact this
  · have := (rightTranslate_act_comm (j := complexPlaceAdelicEmbedding w) (fin_inf v' w.1 _ o') o φ).symm
    exact this
  · have := (re_co h w' w o' o).symm
    exact this
  · have d : w ≠ w' := fun d => c (by rw [d])
    have := co_co h d o o'
    exact this
end LocalOperators
open LocalOperators

theorem liftMaps : Lift := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hN ha hb => lift_iff hN ha hb

theorem asGlobal : AsGlobal := by
  intro hR hG F _ _ n π
  have st := (hR F n).2.2.2
  have sm : ∀ φ ∈ π.V, SmFin φ := fun φ h => (π.aut φ h).toSmFin
  choose a ha using fun (p : Place F) (o : Op n p) => induce (W := π.W) (V := π.V) (globalOperatorAction p o) (st _ π.irr.2.1 p o) (st _ π.irr.1 p o)
    (fun f hf g hg => glob_add p o (sm f hf) (sm g hg)) fun c f hf => glob_smul p o c (sm f hf)
  refine ⟨a, ha, fun p p' c o o' => LinearMap.ext fun x => ?_, ?_, fun U hU => ?_⟩
  · obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨h1, e1⟩ := ha p o f
    obtain ⟨h2, e2⟩ := ha p' o' f
    obtain ⟨h3, e3⟩ := ha p o ⟨_, h2⟩
    obtain ⟨h4, e4⟩ := ha p' o' ⟨_, h1⟩
    show a p o (a p' o' (Submodule.mkQ _ f)) = a p' o' (a p o (Submodule.mkQ _ f))
    rw [e1, e2, e3, e4]
    exact congrArg _ (Subtype.ext (glob_comm p p' c o o' (sm f.1 f.2)))
  · obtain ⟨f, hf, hn⟩ := SetLike.exists_of_lt π.irr.2.2.1
    exact ⟨Submodule.mkQ _ ⟨f, hf⟩, 0, fun e => hn ((mk_zero (W := π.W) ⟨f, hf⟩).1 e)⟩
  · let U' : Submodule ℂ (AdelicFunction F n) := (U.comap (π.W.submoduleOf π.V).mkQ).map π.V.subtype
    have le : U' ≤ π.V := Submodule.map_subtype_le _ _
    have k : ∀ p o, ∀ φ ∈ U', globalOperatorAction p o φ ∈ U' := by
      rintro p o _ ⟨f, hf, rfl⟩
      obtain ⟨h1, e1⟩ := ha p o f
      have h2 : a p o (Submodule.mkQ _ f) ∈ U := hU ⟨p, o⟩ _ hf
      rw [e1] at h2
      exact ⟨⟨_, h1⟩, h2, rfl⟩
    have s : Stable U' := fun φ hφ => by
      obtain ⟨h1, h2, h3⟩ := hG F n (fun φ ψ => φ ∈ U' ∧ ψ ∈ U')
        (fun φ ψ h => ⟨sm _ (le h.1), sm _ (le h.2), fun p o => ⟨k p o _ h.1, k p o _ h.2⟩⟩) φ φ ⟨hφ, hφ⟩
      exact ⟨fun w => ⟨fun e X => ((h1 w).1 e X).1, fun e c X => ((h1 w).2 e c X).1⟩, fun κ hκ => (h2 κ hκ).1, fun h => (h3 h).1⟩
    have ge : π.W ≤ U' := fun f hf => ⟨⟨f, π.irr.2.2.1.le hf⟩, by
      show (π.W.submoduleOf π.V).mkQ ⟨f, π.irr.2.2.1.le hf⟩ ∈ U
      rw [(mk_zero (W := π.W) ⟨f, π.irr.2.2.1.le hf⟩).2 hf]
      exact U.zero_mem, rfl⟩
    rcases π.irr.2.2.2 U' s ge le with e | e
    · refine Or.inl ((Submodule.eq_bot_iff _).2 fun x hx => ?_)
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      exact (mk_zero f).2 (e.le ⟨f, hx, rfl⟩)
    · refine Or.inr (Submodule.eq_top_iff'.2 fun x => ?_)
      obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨g, hg, d⟩ := e.ge f.2
      rw [← show g = f from Subtype.ext d]
      exact hg

end MainClauses.ArithmeticGeometry.FlathDecomposition
