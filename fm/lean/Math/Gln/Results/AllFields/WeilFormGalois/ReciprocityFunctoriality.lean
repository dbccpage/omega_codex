import Gln.Results.AllFields.WeilFormGalois.Steps
import Gln.Results.AllFields.WeilFormGalois.MatrixCoefficients
import Gln.Results.AllFields.Lifts.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open CharactersWithLocalConditions (Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open SemidirectProduct (inl inr)

namespace Join
variable {a : LocalCorrespondence.ArtinMapFamily} {𝒲 : Candidate} {F : Type} [Field F] [NumberField F] {J : Qb ≃+* AlgebraicClosure F} {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)]
  [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {m ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {r : Form 𝒲 J E n →* GL (Fin m) ℂ}
  {R R' : LGroup (PadicAlgCl ℓ) F E n →* GL (Fin m) (PadicAlgCl ℓ)} (ρ : Admissible (PadicAlgCl ℓ) F E n)

theorem trace_eq (de : St_dense) (P : Places a 𝒲 J) {f f' : Γ F → GL (Fin m) (PadicAlgCl ℓ)} (c : Continuous f) (c' : Continuous f')
    (h : ∀ᶠ v : Pl F in cofinite, ∀ c (μ : _ →* Weil 𝒲 J) w, IsOver v c → IsFinMap a v c μ → LocalCorrespondence.LF.deg w = -1 → ((f (gal (μ w))).val.map ι).charpoly = ((f' (gal (μ w))).val.map ι).charpoly) (g) :
    (f g).val.trace = (f' g).val.trace := by
  refine congrFun (Continuous.ext_on (de F _ h) (Units.continuous_val.comp c).matrix_trace (Units.continuous_val.comp c').matrix_trace ?_) g
  rintro g ⟨v, hv, c, w, o, d, e⟩
  obtain ⟨μ, k⟩ := (P.fin v c o).1
  obtain rfl : g = gal (μ w) := AlgEquiv.ext fun z => c.injective ((e z).trans (k.galois w z).symm)
  exact trace_of_map ι (hv c μ w o k d)

omit [∀ i, NumberField (E i)] in
theorem unique (de : St_dense) (P : Places a 𝒲 J) (h : IsRealisation a ι r R) : IsRealisation a ι r R' ↔ ∃ T, ∀ b, R' b = T * R b * T⁻¹ := by
  have c {R} (h : IsRealisation a ι r R) (b) : Continuous fun g => R ⟨b, g⟩ := by
    simp only [SemidirectProduct.mk_eq_inl_mul_inr _ b, map_mul]
    exact continuous_const.mul h.cont
  refine ⟨fun h' => IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ _ _ _ _ h.semisimple h'.semisimple fun b => trace_eq (ι := ι) de P (c h b.left) (c h' b.left) ?_ b.right,
    fun ⟨T, e⟩ => ⟨semisimple_conj e h.semisimple, ?_, h.charpoly.mono fun v x c μ w b o k => ?_⟩⟩
  · filter_upwards [h.charpoly, h'.charpoly] with v x y c μ w o k _ using (x c μ w _ o k).trans (y c μ w _ o k).symm
  · simp only [e]
    exact (continuous_const.mul h.cont).mul continuous_const
  · rw [e, charpoly_conj, x c μ w b o k]

omit [NumberField F] [∀ i, NumberField (E i)] in
theorem comp_mem (al : ∀ p q, (fun b : Dual ℂ F E n => (r ⟨b, 1⟩).val p q) ∈ Algebra.adjoin ℂ {φ | ∃ i t c d, (φ = fun b : Dual ℂ F E n => (b i t).val c d) ∨ φ = fun b => (b i t)⁻¹.val c d})
    (e : ∀ b, (R ⟨b, 1⟩).val.map ι = (r ⟨fun i t => GeneralLinearGroup.map ι.toRingHom (b i t), 1⟩).val) (S : Subalgebra (PadicAlgCl ℓ) (Γ F → PadicAlgCl ℓ))
    (left : ∀ i t c d, (fun g => ((ρ.1 g).left i t).val c d) ∈ S ∧ (fun g => ((ρ.1 g).left i t)⁻¹.val c d) ∈ S) (right : ∀ p q, (fun g => (R ⟨1, g⟩).val p q) ∈ S) (p q) :
    (fun g => (R.comp ρ.1 g).val p q) ∈ S := by
  have v (g) : (R.comp ρ.1 g).val = (R ⟨(ρ.1 g).left, 1⟩).val * (R ⟨1, g⟩).val := by
    rw [MonoidHom.comp_apply, ← (ρ.1 g).inl_left_mul_inr_right, map_mul, ρ.2, Units.val_mul]
    exact congrArg (fun b => (R ⟨b, 1⟩).val * _) (mul_one _).symm
  simp only [v]
  refine mul_entry (fun p q => ?_) right p q
  convert adjoin_mem ι.symm (fun g i t => GeneralLinearGroup.map ι.toRingHom ((ρ.1 g).left i t)) ?_ (al p q) using 2 with g
  · exact ι.eq_symm_apply.2 (congrFun₂ (e _) p q)
  rintro _ ⟨i, t, c, d, rfl | rfl⟩
  · convert (left i t c d).1 using 2 with g
    exact ι.symm_apply_apply _
  · convert (left i t c d).2 using 2 with g
    exact ι.symm_apply_apply _

omit [NumberField F] [∀ i, NumberField (E i)] in
theorem left_mem {i} [Finite (Emb F (E i))] {u : LGroup ℂ F E n →* GL (Fin m) ℂ} (h : IsInducedStandard u i) (ss : IsSemisimple (composite u ι ρ)) (t c d) :
    (fun g => ((ρ.1 g).left i t).val c d) ∈ coef (Γ F) ℓ ∧ (fun g => ((ρ.1 g).left i t)⁻¹.val c d) ∈ coef (Γ F) ℓ := by
  obtain ⟨e, h⟩ := h
  have := Fintype.ofFinite (Emb F (E i))
  have v (g x y) : (composite u ι ρ g).val (e (x, c)) (e (y, d)) = if act g y = x then ((ρ.1 g).left i x).val c d else 0 := by
    refine (congrArg ι.symm (h (toComplex ι.toRingHom (ρ.1 g)) x y c d)).trans ?_
    rw [show (toComplex ι.toRingHom (ρ.1 g)).right = g from ρ.2 g]
    split_ifs
    · exact ι.symm_apply_apply _
    · exact map_zero _
  have inv (g) : act g (act g⁻¹ t) = t := AlgHom.ext fun y => g.apply_symm_apply (t y)
  constructor
  · convert sum_mem' fun y => semisimple_iff.1 ss (e (t, c)) (e (y, d)) using 2 with g
    rw [Finset.sum_eq_single (act g⁻¹ t) (fun y _ k => ?_) fun k => (k (Finset.mem_univ _)).elim, v, ite_eq_left (inv g)]
    rw [v, ite_eq_right fun z : act g y = t => k (z ▸ AlgHom.ext fun w => (g.symm_apply_apply (y w)).symm)]
  · convert sum_mem' fun x => semisimple_iff.1 (Dict.isSemisimple_dual ss) (e (t, d)) (e (x, c)) using 2 with g
    simp only [DualFunctionalEquation.dual_val_eq, transpose_apply, v, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [map_inv, SemidirectProduct.inv_left, ρ.2]
    exact congrArg (fun x => ((ρ.1 g).left i x)⁻¹.val c d) (inv g).symm

variable {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {ψ : ∀ i, Fam (E i) (n i)} {j : ∀ i, AlgebraicClosure (E i) ≃ₐ[F] AlgebraicClosure F} (att : IsAttached ψ rec j ι ρ)
include L att

theorem left_good (i t c d) : ((fun g => ((ρ.1 g).left i t).val c d) ∈ coef (Γ F) ℓ ∧ (fun g => ((ρ.1 g).left i t)⁻¹.val c d) ∈ coef (Γ F) ℓ) ∧
    (Continuous fun g => ((ρ.1 g).left i t).val c d) ∧ Continuous fun g => ((ρ.1 g).left i t)⁻¹.val c d := by
  obtain ⟨Q, -, -, -, B⟩ := (FunctorialLifts.result a ε rec L F).2.2.2.2.2.2 s E n
  obtain ⟨⟨x, k⟩, y⟩ := Q.induced i
  refine ⟨left_mem ρ k (((B ℓ j ι).automorphic ρ).2 ⟨ψ, att⟩ _ x (y _ x k).2).2 t c d, ?_⟩
  obtain ⟨τ, ent, cor⟩ := att
  have z : Continuous fun g => (ρ.1 g).left i t := continuous_pi_iff.1 (continuous_pi_iff.1 ((((B ℓ j ι).shapiro.2 ρ).2 τ ent).1.2 fun i => (cor i).1.1) i) t
  exact ⟨(Units.continuous_val.comp z).matrix_elem c d, (Units.continuous_coe_inv.comp z).matrix_elem c d⟩

theorem corresponds (de : St_dense) (P : Places a 𝒲 J) (ty : HasTypeA₀ r) (h : IsRealisation a ι r R) (cont : Continuous (R.comp ρ.1)) (ss : IsSemisimple (R.comp ρ.1)) {χ}
    (side : IsGaloisSide a rec r ψ χ) : Corresponds rec ι (R.comp ρ.1) χ := by
  have A := ((FunctorialLifts.result a ε rec L F).2.2.2.2.1 ℓ m ι).1
  obtain ⟨ex, side⟩ := side ℓ j ι ρ att
  obtain ⟨τ, cor⟩ := ex.2 ty
  have v (g) : R.comp ρ.1 g = R ⟨(ρ.1 g).left, g⟩ := congrArg R (SemidirectProduct.ext rfl (ρ.2 g))
  generalize R.comp ρ.1 = τ' at cont ss v ⊢
  obtain ⟨X, x⟩ := IsobaricReciprocityDirectSums.st_brauerNesbitt IsobaricReciprocityDirectSums.st_decompose _ _ _ _ _ cor.2.1 ss (trace_eq (ι := ι) de P cor.1.1 cont (by
    filter_upwards [((side τ).1 cor).2.2, h.charpoly] with _ y z c μ w o k d
    rw [v, z c μ w _ o k]
    exact y c μ w o k d))
  obtain ⟨k, _, σ, Y, has, -⟩ := LiftsAlongModels.model L cor.2.2.1
  obtain ⟨⟨θ, t⟩, -, M⟩ := A.models k σ
  exact ⟨(M θ τ' χ Y t has).1.2 (LGroupGaloisRepresentations.of_isomorphic ⟨X, fun g => x (θ g)⟩ ((M θ τ χ Y t has).1.1 cor.1) ((semisimple_comp θ.surjective).2 cor.2.1)).1, ss, cor.2.2.1,
    (A.representation_unique τ τ' χ cor.2.2.1 cor.1.1 cor.2.1 cont ss cor.2.2.2).2 ⟨X, x⟩⟩

omit att in
theorem galois_form (P : Places a 𝒲 J) {r : LGroup ℂ F E n →* GL (Fin m) ℂ} (hol : IsHolomorphic r) (ss : IsSemisimple (r.comp galois : Form 𝒲 J E n →* _)) :
    IsRealisation a ι (r.comp galois : Form 𝒲 J E n →* _) ((GeneralLinearGroup.map ι.symm.toRingHom).comp (r.comp (toComplex ι.toRingHom))) := by
  refine ⟨?_, ?_, .of_forall fun v c μ w b _ _ => congrArg charpoly (Matrix.ext fun _ _ => ι.apply_symm_apply _)⟩
  · refine FunctorialOperations.Galois.semisimple_map ι.symm (τ := r.comp (toComplex ι.toRingHom)) (fun _ => rfl) ((semisimple_comp fun b => ?_).2 ((semisimple_comp fun b => ?_).1 ss))
    · exact ⟨⟨fun i t => GeneralLinearGroup.map ι.symm.toRingHom (b.left i t), b.right⟩,
        SemidirectProduct.ext (funext₂ fun _ _ => Units.ext (Matrix.ext fun _ _ => ι.apply_symm_apply _)) rfl⟩
    · exact (P.onto b.right).elim fun w k => ⟨⟨b.left, w⟩, SemidirectProduct.ext rfl k⟩
  · let f := (GeneralLinearGroup.map ι.symm.toRingHom).comp (r.comp inr)
    refine (continuous_of_continuousAt_one f ((continuousAt_const (y := 1)).congr ?_)).congr fun g => ?_
    · filter_upwards [((((FunctorialLifts.result a ε rec L F).2.2.2.2.2.2 s E n).1.algebraic m r).1.2 hol).1.mem_nhds (map_one r)] with g k
      exact ((congrArg (GeneralLinearGroup.map ι.symm.toRingHom) k).trans (map_one _)).symm
    · exact congrArg (fun b => GeneralLinearGroup.map ι.symm.toRingHom (r ⟨b, g⟩)) (funext₂ fun _ _ => (map_one (GeneralLinearGroup.map ι.toRingHom)).symm)
end Join
open Join

theorem adic_of (res : Result) (al : St_alg) (de : St_dense) (re : St_realise) : ResultAdic := fun a ε rec L F _ _ 𝒲 W J s E _ _ _ n m ℓ _ ι => by
  obtain ⟨P, -, H⟩ := ((res a ε rec L F).2.2 𝒲 W).2 J
  obtain ⟨reps, lifts, -⟩ := H s E n
  refine ⟨fun r rep ty => ?_, fun r hol => galois_form L P hol ((reps m).galois r hol).1.2.2⟩
  obtain ⟨R₀, h₀, e, V, T, op, diag⟩ := re a ε rec L 𝒲 W F J s E n m ℓ ι r rep ty
  refine ⟨⟨R₀, h₀⟩, fun R h => ⟨fun _ => unique de P h, fun ψ j ρ χ att => ?_⟩⟩
  obtain ⟨U, u⟩ := (unique de P h₀).1 h
  replace u (g) : R.comp ρ.1 g = U * R₀.comp ρ.1 g * U⁻¹ := u _
  have mem := comp_mem ρ (al a ε rec L 𝒲 W F J s E n m r rep).1 e
  have c₀ : Continuous (R₀.comp ρ.1) := continuous_of_val (mem continuousSubalgebra (fun i t c d => (left_good ρ L att i t c d).2) (Units.continuous_val.comp h₀.cont).matrix_elem)
  have : Finite (Γ F ⧸ V) := V.quotient_finite_of_isOpen op
  have := V.finiteIndex_of_finite_quotient
  have s₀ : IsSemisimple (R₀.comp ρ.1) := semisimple_iff.2
    (mem _ (fun i t c d => (left_good ρ L att i t c d).1) (semisimple_iff.1 (semisimple_of_diag (τ := R₀.comp inr) V T fun g k => (diag g k).2)))
  obtain ⟨⟨χ₀, one⟩, all⟩ := ((lifts ψ fun i => (att.choose_spec.2 i).2.2.1).2 m).1 r rep
  have key (χ) (l : IsLiftW r a ψ χ) := corresponds ρ L att de P ty h (((continuous_const.mul c₀).mul continuous_const).congr fun g => (u g).symm) (semisimple_conj u s₀) ((all χ).2 l).2.1
  have k₀ := key χ₀ ((one χ₀).2 (LiftsAlongModels.iso_refl χ₀))
  exact ⟨fun c => (one χ).2 ((((FunctorialLifts.result a ε rec L F).2.2.2.2.1 ℓ m ι).1.form_unique _ χ₀ χ k₀.2.2.1 c.2.2.1 k₀.2.2.2).1 c.2.2.2), key χ⟩

end SectionsAndComplements.Close.Gr
