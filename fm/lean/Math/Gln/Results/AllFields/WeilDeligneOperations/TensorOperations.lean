import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Kronecker

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open Place (WeilDeligne IsWeilDeligneAt)
open FunctorialOperations (ComplexWeilDeligne IsComplexWeilDeligneOf)
open FunctorialOperations.Galois (geometric_image)
open CharactersWithLocalConditions (Fld Qb)
open NormedSpace (exp)

namespace LocA
variable {R : Type} [Field R] {n m : ℕ} (ι : R ≃+* ℂ) {X Y Z : GL (Fin n) ℂ} {X' : GL (Fin m) ℂ} {A : Matrix (Fin n) (Fin n) R} {A' : Matrix (Fin m) (Fin m) R}

theorem join {a b c d} (y : SemiconjBy Y.val a b) (z : SemiconjBy Z.val b c) (x : SemiconjBy X.val d c) : a * ((Z * Y)⁻¹ * X).val = ((Z * Y)⁻¹ * X).val * d :=
  ((SemiconjBy.units_inv_symm_left (a := Z * Y) (z.mul_left y)).mul_left x).symm

theorem exp_right {a b} (x : SemiconjBy X.val a b) (c : ℂ) : SemiconjBy X.val (exp (c • a)) (exp (c • b)) := by
  rw [← (Units.mul_inv_eq_iff_eq_mul X).2 x, ← smul_mul_assoc, ← mul_smul_comm, Matrix.exp_units_conj]
  exact (Units.inv_mul_cancel_right ..).symm

theorem lift (r : GL (Fin n) ℂ →* GL (Fin m) ℂ) {a b c g} (x : SemiconjBy X.val a b) (e : g.val = a) (h : ∀ g, g.val = b → (r g).val = c) : SemiconjBy (r X).val (r g).val c := by
  subst e
  rw [← h (X * g * X⁻¹) ((Units.mul_inv_eq_iff_eq_mul X).2 x), map_mul, map_mul, map_inv]
  exact (Units.inv_mul_cancel_right ..).symm

theorem exists_map {l : ℕ} (P : Matrix (Fin l) (Fin n) ℂ) : ∃ Q : Matrix _ _ R, Q.map ι = P := ⟨P.map ι.symm, Matrix.ext fun _ _ => ι.apply_symm_apply _⟩

theorem back {B} (h : A.map ι * X.val = X.val * Matrix.map B ι) : A * X.val.map ι.symm = X.val.map ι.symm * B := ι.mapMatrix.injective (by
  rw [map_mul, map_mul, show ι.mapMatrix (X.val.map ι.symm) = X.val from ι.mapMatrix.apply_symm_apply _]
  exact h)

theorem comp_mulVec {l : ℕ} (Q : Matrix (Fin l) (Fin n) R) (y) : ι ∘ (Q *ᵥ y) = Q.map ι *ᵥ (ι ∘ y) := funext (ι.toRingHom.map_mulVec Q y)

theorem rank_one (B : Matrix (Fin 1) (Fin 1) R) :
    reindex (finProdFinEquiv.trans (finCongr n.mul_one)) (finProdFinEquiv.trans (finCongr n.mul_one)) (A ⊗ₖ B) = B.det • A := by
  have e (a) : (finProdFinEquiv.trans (finCongr n.mul_one)).symm a = (a, 0) := Prod.ext (Fin.ext (Nat.div_one _)) (Subsingleton.elim ..)
  exact Matrix.ext fun a b => by rw [reindex_apply, submatrix_apply, e, e, det_fin_one]; exact mul_comm ..

variable {ι} {B B'} (a : SemiconjBy X.val (A.map ι) B) (b : SemiconjBy X'.val (A'.map ι) B')
include a

theorem transposed : SemiconjBy (inverseTranspose ℂ n X).val (Aᵀ.map ι) Bᵀ :=
  (transpose_mul ..).symm.trans ((congrArg transpose a.units_inv_symm_left.symm).trans (transpose_mul ..))

include b

theorem blocks (e : Fin n ⊕ Fin m ≃ Fin (n + m)) : SemiconjBy (reindex e e (fromBlocks X.val 0 0 X'.val)) ((reindex e e (fromBlocks A 0 0 A')).map ι) (reindex e e (fromBlocks B 0 0 B')) := by
  simp only [SemiconjBy, reindex_apply, ← submatrix_map, fromBlocks_map, Matrix.map_zero _ (map_zero ι), submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, a.eq, b.eq]

theorem product (e : Fin n × Fin m ≃ Fin (n * m)) : SemiconjBy (reindex e e (X.val ⊗ₖ X'.val)) ((reindex e e (A ⊗ₖ A')).map ι) (reindex e e (B ⊗ₖ B')) := by
  rw [show (reindex e e (A ⊗ₖ A')).map ι = reindex e e (A.map ι ⊗ₖ A'.map ι) from Matrix.ext fun _ _ => map_mul ι _ _]
  simp only [SemiconjBy, reindex_apply, submatrix_mul_equiv, ← mul_kronecker_mul, a.eq, b.eq]

theorem quotient {P : Matrix (Fin m) (Fin n) ℂ} {Q : Matrix (Fin m) (Fin n) R} (e : Q.map ι = X'⁻¹.val * P * X.val) {W : Submodule ℂ (Fin n → ℂ)} {y}
    (h : B *ᵥ X.val *ᵥ (ι ∘ y) ∈ W ∧ P *ᵥ B *ᵥ X.val *ᵥ (ι ∘ y) = B' *ᵥ P *ᵥ X.val *ᵥ (ι ∘ y)) : X.val *ᵥ (ι ∘ (A *ᵥ y)) ∈ W ∧ Q *ᵥ A *ᵥ y = A' *ᵥ Q *ᵥ y := by
  have c : X.val *ᵥ (ι ∘ (A *ᵥ y)) = B *ᵥ X.val *ᵥ (ι ∘ y) := by rw [comp_mulVec, mulVec_mulVec, a.eq, mulVec_mulVec]
  refine ⟨c ▸ h.1, ι.injective.comp_left ?_⟩
  show ι ∘ _ = ι ∘ _
  rw [comp_mulVec, comp_mulVec ι A', comp_mulVec ι Q, e, ← mulVec_mulVec, c, ← mulVec_mulVec, h.2, mulVec_mulVec, b.units_inv_symm_left.eq]
  simp only [← mulVec_mulVec]

omit a b
variable {x : LocalCorrespondence.LF} {y : WeilDeligneTheory.Pt} {f : x.W →* y.W} {V U : WeilDeligne x R n} {V' : WeilDeligne x R m} {V₀ U₀ T : ComplexWeilDeligne y n} {V₁ : ComplexWeilDeligne y m}

variable (ι f) in
def Tie (ρ : x.W → Matrix (Fin n) (Fin n) R) (N : Matrix (Fin n) (Fin n) R) (T : ComplexWeilDeligne y n) : Prop :=
  ∃ X : GL (Fin n) ℂ, SemiconjBy X.val (N.map ι) T.N ∧ ∀ w, SemiconjBy X.val ((ρ w).map ι) (T.ρ (f w))

theorem isoTo {ρ N} : Tie ι f U.ρ U.N U₀ → U₀.Iso T → Tie ι f ρ N T → IsoTo U ρ N := fun ⟨_, p, q⟩ ⟨_, r, s⟩ ⟨_, t, u⟩ =>
  ⟨GeneralLinearGroup.map ι.symm.toRingHom _, back ι (join p r t), fun w => back ι (join (q w) (s _) (u w))⟩

theorem Tie.sum {T} (t : Rest.WeilDeligneOperations₂.IsWeilDeligneSum V₀ V₁ T) : Tie ι f V.ρ V.N V₀ → Tie ι f V'.ρ V'.N V₁ →
    Tie ι f (fun w => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (V.ρ w) 0 0 (V'.ρ w))) (reindex finSumFinEquiv finSumFinEquiv (fromBlocks V.N 0 0 V'.N)) T :=
  fun ⟨X, p, q⟩ ⟨X', r, s⟩ => (Rest.WeilDeligneOperations₂.exists_isSum (.fst _ _) (.snd _ _)).elim fun S e =>
    ⟨S (X, X'), by rw [e, t.2]; exact blocks p r _, fun w => by rw [e, t.1]; exact blocks (q w) (s w) _⟩

theorem Tie.tensor {T} (t : FunctorialOperations.IsWeilDeligneTensor V₀ V₁ T) : Tie ι f V.ρ V.N V₀ → Tie ι f V'.ρ V'.N V₁ →
    Tie ι f (fun w => reindex finProdFinEquiv finProdFinEquiv (V.ρ w ⊗ₖ V'.ρ w)) (reindex finProdFinEquiv finProdFinEquiv (V.N ⊗ₖ 1 + 1 ⊗ₖ V'.N)) T := by
  rintro ⟨X, p, q⟩ ⟨X', r, s⟩
  obtain ⟨S, e⟩ := System.exists_isTensor (.fst (GL (Fin n) ℂ) (GL (Fin m) ℂ)) (.snd _ _)
  have one {l : ℕ} (Z : GL (Fin l) ℂ) : SemiconjBy Z.val ((1 : Matrix _ _ R).map ι) 1 := by rw [Matrix.map_one _ (map_zero ι) (map_one ι)]; exact .one_right _
  refine ⟨S (X, X'), ?_, fun w => by rw [e, t.1]; exact product (q w) (s w) _⟩
  have := (product p (one X') finProdFinEquiv).add_right (product (one X) r _)
  rw [← Matrix.map_add _ (map_add ι)] at this
  rw [e, t.2]
  exact this

theorem Tie.dual (t : FunctorialOperations.IsWeilDeligneDual V₀ T) : Tie ι f V.ρ V.N V₀ → Tie ι f (fun w => (V.ρ w⁻¹)ᵀ) (-V.Nᵀ) T := fun ⟨_, p, q⟩ =>
  ⟨_, by rw [t.2, Matrix.map_neg _ (map_neg ι)]; exact (transposed p).neg_right, fun w => t.1 _ ▸ transposed (f.map_inv w ▸ q w⁻¹)⟩

theorem subquotient : Tie ι f V.ρ V.N V₀ → Tie ι f V'.ρ V'.N V₁ → Rest.WeilDeligneOperations₂.IsWeilDeligneSubquotient V₁ V₀ → ∃ (W : Submodule R (Fin n → R)) (p : (Fin n → R) →ₗ[R] Fin m → R),
    W.map p = ⊤ ∧ ∀ y ∈ W, (V.N *ᵥ y ∈ W ∧ p (V.N *ᵥ y) = V'.N *ᵥ p y) ∧ ∀ w, V.ρ w *ᵥ y ∈ W ∧ p (V.ρ w *ᵥ y) = V'.ρ w *ᵥ p y := by
  rintro ⟨X, p, q⟩ ⟨X', r, s⟩ ⟨W, P, onto, h⟩
  obtain ⟨P, rfl⟩ := Matrix.toLin'.surjective P
  obtain ⟨Q, e⟩ := exists_map ι (X'⁻¹.val * P * X.val)
  let L : (Fin n → R) →ₛₗ[ι.toRingHom] Fin n → ℂ := ⟨⟨(ι ∘ ·), fun _ _ => funext fun _ => map_add ι _ _⟩, fun _ _ => funext fun _ => map_mul ι _ _⟩
  refine ⟨(W.comap X.val.mulVecLin).comap L, Q.mulVecLin, eq_top_iff.2 fun z _ => ?_, fun y o => ⟨quotient p r e (h _ o).1, fun w => quotient (q w) (s w) e ((h _ o).2 _)⟩⟩
  obtain ⟨u, o, c⟩ : ∃ u ∈ W, P *ᵥ u = X'.val *ᵥ (ι ∘ z) := onto.ge trivial
  obtain ⟨y, d⟩ := ι.surjective.comp_left (X⁻¹.val *ᵥ u)
  obtain rfl : X.val *ᵥ (ι ∘ y) = u := by rw [show ι ∘ y = _ from d, mulVec_mulVec, Units.mul_inv, one_mulVec]
  refine ⟨y, o, ι.injective.comp_left ((comp_mulVec ι Q y).trans ?_)⟩
  rw [e, ← mulVec_mulVec, ← mulVec_mulVec, c, mulVec_mulVec, Units.inv_mul, one_mulVec]

theorem model {k : Fld} [NumberField k] (i : Qb ≃ₐ[k] AlgebraicClosure k) {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {θ : Γ k ≃* Γ F} (t : IsTransport σ θ) (v)
    {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ) : ∃ f, ∀ {n} {ρ : AdicRepresentation F ℓ n} {V}, IsWeilDeligneAt ρ v V → IsGeometric (ρ.comp θ.toMonoidHom) →
      ∃ V₀, IsComplexWeilDeligneOf i ι (ρ.comp θ.toMonoidHom) (AutomorphicRepresentationsGL.plE σ v) V₀ ∧ Tie ι f V.ρ V.N V₀ := by
  obtain ⟨_, _, h, x, -⟩ := FinitePlaceParameters.pre σ v
  refine ⟨(h.toModel₂ LocalCorrespondence.Fin0.dw3).θ.toMonoidHom, fun {n ρ V} w g => ?_⟩
  have W := (((Place.result.1 F).2.2 ℓ).2 n ρ ((Model.geometric_iff t).2 ⟨g.1, g.2, g.3⟩).1).models k σ _ v (InducedRepresentationBlocks.chart t i)
  obtain ⟨U, u⟩ := W.1.1 ⟨V, w⟩
  obtain ⟨X, p, q⟩ := W.2 _ V U rfl x w u
  exact ⟨_, ⟨U, u, rfl⟩, GeneralLinearGroup.map ι.toRingHom X, SemiconjBy.map p.symm ι.mapMatrix, fun w => SemiconjBy.map (q w _ rfl).symm ι.mapMatrix⟩
end LocA
open LocA

theorem a_localA : A_localA := fun _ _ _ _ F _ _ ℓ n _ ι ρ v V geo hV => by
  obtain ⟨k, _, ⟨σ⟩⟩ := Place.Words.exists_model F
  obtain ⟨θ, t, ⟨i⟩⟩ := InducedRepresentationBlocks.choices σ
  obtain ⟨f, tie⟩ := model i t v ι
  obtain ⟨⟨-, -, -, ⟨⟨-, -, ⟨-, ex, -, -, -, -, -, lifts⟩, -, -, pairs, ops⟩, away, above⟩, away'⟩, above'⟩ := LawsOfLifts.result
  have move {m} {τ : AdicRepresentation F ℓ m} (g : Geometric τ) : IsGeometric (τ.comp θ.toMonoidHom) := have h := g.move t; ⟨h.1, h.2, h.3⟩
  have g := move geo
  obtain ⟨V₀, w, a⟩ := tie hV g
  have C := (em _).elim (above k i ℓ n ι _ _ _ g · w) fun o => (away k i ℓ n ι _ _ _ g o w).1
  have tensor {m} {ρ' : AdicRepresentation F ℓ m} {V'} (g' : Geometric ρ') (h' : IsWeilDeligneAt ρ' v V') {l} (c : n * m = l) (e : _ ≃ Fin l) (d : ∀ p, (e p).val = finProdFinEquiv p) (τ : AdicRepresentation F ℓ l) (U) :
      (∀ g, (τ g).val = reindex e e ((ρ g).val ⊗ₖ (ρ' g).val)) → IsWeilDeligneAt τ v U → IsoTo U (fun w => reindex e e (V.ρ w ⊗ₖ V'.ρ w)) (reindex e e (V.N ⊗ₖ 1 + 1 ⊗ₖ V'.N)) := by
    subst c
    obtain rfl : e = finProdFinEquiv := Equiv.ext fun p => Fin.ext (d p)
    intro e hU
    replace e : IsTensor (ρ.comp θ.toMonoidHom) (ρ'.comp θ.toMonoidHom) (τ.comp θ.toMonoidHom) := fun s => e (θ s)
    obtain ⟨V₁, w', a'⟩ := tie h' (move g')
    obtain ⟨U₀, u, b⟩ := tie hU (System.isGeometric_tensor e g (move g'))
    obtain ⟨T, p, q⟩ := C.tensor m _ _ _ _ (move g') e w' u
    exact isoTo b q (.tensor p a a')
  refine ⟨fun T τ U e hU => ?_, fun m ρ' V' g' h' => ⟨fun τ U e hU => ?_, tensor g' h' rfl _ fun _ => rfl⟩, fun U hU => ?_, fun μ V' τ U g' h' e hU => ?_, fun m τ U e hU => ?_, fun m r τ U alg o e hU => ?_⟩
  · obtain ⟨U₀, u, b⟩ := tie hU (geometric_image (ρ := ρ.comp θ.toMonoidHom) ⟨LinearMap.mulLeftRight _ (T.val, T⁻¹.val), fun s => congrArg Units.val (e (θ s))⟩ g)
    obtain ⟨Z, p, q⟩ := C.unique (τ.comp θ.toMonoidHom) _ ⟨T, fun s => e (θ s)⟩ u
    exact isoTo b ⟨Z⁻¹, SemiconjBy.units_inv_symm_left p, fun s => SemiconjBy.units_inv_symm_left (q s)⟩ a
  · replace e : Rest.WeilDeligneOperations₂.IsSum (ρ.comp θ.toMonoidHom) (ρ'.comp θ.toMonoidHom) (τ.comp θ.toMonoidHom) := fun s => e (θ s)
    obtain ⟨V₁, w', a'⟩ := tie h' (move g')
    obtain ⟨U₀, u, b⟩ := tie hU (Rest.WeilDeligneOperations₂.geometric_sum e g (move g'))
    obtain ⟨T, p, q⟩ := C.sum m _ _ _ _ (move g') e w' u
    exact isoTo b q (.sum p a a')
  · obtain ⟨U₀, u, b⟩ := tie hU (DualFunctionalEquation.st_geometric k ℓ n _ g)
    obtain ⟨T, p, q⟩ := C.dual _ u
    exact isoTo b q (.dual p a)
  · have zero : V'.N = 0 := Matrix.ext fun p q => by
      rw [Subsingleton.elim p 0, Subsingleton.elim q 0, ← trace_fin_one V'.N]
      exact (isNilpotent_trace_of_isNilpotent V'.nil).eq_zero
    simpa only [zero, kronecker_zero, add_zero, LocA.rank_one, det_one, one_smul] using tensor g' h' n.mul_one (finProdFinEquiv.trans (finCongr n.mul_one)) (fun _ => rfl) τ U (fun s => (e s).trans (LocA.rank_one _).symm) hU
  · replace e : IsSubquotient (τ.comp θ.toMonoidHom) (ρ.comp θ.toMonoidHom) := e.imp fun _ => .imp fun _ => .imp_right fun c s => c (θ s)
    obtain ⟨U₀, u, b⟩ := tie hU (geometric_image (PureGeometricRepresentations.isImage_of_isSubquotient e) g)
    exact subquotient a b ((em _).elim ((above' k i ℓ n ι _ g).1 _) ((away' k i ℓ n ι _ g).1 _) m _ _ _ e w u)
  have same {τ' : FunctorialOperations.Rep k ℓ m} (c : ∀ s, GeneralLinearGroup.map ι.toRingHom (τ' s) = r (GeneralLinearGroup.map ι.toRingHom (ρ (θ s)))) : τ.comp θ.toMonoidHom = τ' :=
    MonoidHom.ext fun s => Units.ext (ι.mapMatrix.injective (congrArg Units.val ((e (θ s)).trans (c s).symm)))
  obtain ⟨A, pA, -⟩ := (pairs k i ℓ n ι _ g).1
  obtain ⟨τ', c, g', -⟩ := (ops k i ℓ n ι _ A pA).2.2.2.2.2.2.2 m r alg
  obtain rfl := same c
  obtain ⟨U₀, u, Y, p, q⟩ := tie hU g'
  obtain ⟨T, z, Z, p', q'⟩ : ∃ T, FunctorialOperations.IsWeilDeligneComposite r V₀ T ∧ U₀.Iso T := by
    obtain o | o := o
    · exact (away k i ℓ n ι _ _ _ g (mt (Field.Galois.natCast_mem_plE σ v ℓ).1 o) w).2 m r _ _ alg c u
    obtain ⟨B, pB, -⟩ := ((ex k i ℓ ι).2 n _ g ((semisimple_iff θ ρ).1.2 o)).1
    obtain ⟨τ', c', -, wd, -⟩ := lifts k i ℓ n ι _ B pB m r alg
    exact wd _ _ _ w (same c' ▸ u)
  obtain ⟨X, p₀, q₀⟩ := a
  exact ⟨_, fun s _ d => join (q s) (q' _) (lift r (q₀ s) d (z.1 _)), fun s _ d => join (exp_right p s) (exp_right p' s) (lift r (exp_right p₀ s) d (z.2 s))⟩

end SectionsAndComplements.Close.Gq
