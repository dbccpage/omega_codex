import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.Descent.Main
import Gln.Results.Clauses.NumberFields.ReciprocityModels.Main
import Gln.Results.Clauses.GaloisRepresentations.ArtinFormalism.FiniteImage
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition

set_option autoImplicit false

open NumberField Filter Matrix
open scoped Classical

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.GaloisAux
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Rep Fam)
open GeneralLinearForms.MainStatements₂ (GaloisRep GaloisGroup HasPolynomial monic)
open DescentOverNumberFields (IsFamily)

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def flip : GL (Fin n) ℂ →* GL (Fin n) ℂ where
  toFun g := ⟨g⁻¹.valᵀ, g.valᵀ, by rw [← transpose_mul, Units.mul_inv, transpose_one], by rw [← transpose_mul, Units.inv_mul, transpose_one]⟩
  map_one' := Units.ext (show (1 : GL (Fin n) ℂ)⁻¹.valᵀ = 1 by rw [inv_one, Units.val_one, transpose_one])
  map_mul' g h := Units.ext (show (g * h)⁻¹.valᵀ = g⁻¹.valᵀ * h⁻¹.valᵀ by rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul])

theorem flip_flip (g : GL (Fin n) ℂ) : flip (flip g) = g := Units.ext (transpose_transpose g.val)

theorem continuous_flip : Continuous (flip (n := n)) :=
  Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

def dual (r : GaloisRep F ℂ n) : GaloisGroup F →* GL (Fin n) ℂ := flip.comp r.toMonoidHom

variable {r r' : GaloisRep F ℂ n} {π : Rep F n}

omit [NumberField F] in
theorem dual_val (g) : (dual r g).val = (r g⁻¹).valᵀ := by rw [map_inv]; rfl

omit [NumberField F] in
theorem continuous_dual : Continuous (dual r) := continuous_flip.comp r.continuous

omit [NumberField F] in
theorem irreducible_flip {s : GaloisGroup F →* GL (Fin n) ℂ} (i : IsIrreducible s) : IsIrreducible (flip.comp s) := by
  have j : WeilDeligneTheory.Irred ((Units.coeHom _).comp s) := i
  refine ⟨i.1, fun V h => j.dual.2 V fun g x m => ?_⟩
  show (s g⁻¹).valᵀ *ᵥ x ∈ V
  rw [map_inv]
  exact h g x m

omit [NumberField F] in
theorem irreducible_dual (pos : 0 < n) : IsIrreducible (dual r) ↔ FiniteCoverTheory.Statement.IsIrreducible r :=
  ⟨fun i V h => (irreducible_flip i).2 V fun g x m => by
      show (flip (flip (r g))).val *ᵥ x ∈ V
      rw [flip_flip]
      exact h g x m,
    fun i => irreducible_flip (s := r.toMonoidHom) ⟨pos, i⟩⟩

omit [NumberField F] in
theorem conj_dual : (∃ a, ∀ g, dual r g * a = a * dual r' g) ↔ ∃ A, ∀ σ, r' σ = A * r σ * A⁻¹ := by
  refine ⟨fun ⟨a, h⟩ => ⟨(flip a)⁻¹, fun g => ?_⟩, fun ⟨A, h⟩ => ⟨(flip A)⁻¹, fun g => ?_⟩⟩
  · have e : flip (flip (r g) * a) = flip (a * flip (r' g)) := congrArg flip (h g)
    rw [map_mul, map_mul, flip_flip, flip_flip] at e
    rw [inv_inv, mul_assoc, e, inv_mul_cancel_left]
  · show flip (r g) * _ = _ * flip (r' g)
    rw [h, map_mul, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

theorem rep_ext {π π' : Rep F n} (c : π.Cuspidal) (c' : π'.Cuspidal) (e : π.V = π'.V) : π = π' := by
  have w := c.2.1.trans c'.2.1.symm
  cases π
  cases π'
  congr

def At (rec : LocalCorrespondence.Rec) (π : Rep F n) (r : GaloisRep F ℂ n) : Prop := ∃ ψ : Fam F n, π.Rec rec ψ ∧ ψ.Gal (dual r)

theorem belongs_iff : Belongs π r ↔ ∀ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec → At rec π r :=
  forall₄_congr fun _ _ _ _ => ⟨fun ⟨ψ, s, p, g, e⟩ => ⟨ψ, p, (MonoidHom.ext fun x => Units.ext ((e x).trans (dual_val x).symm) : s = dual r) ▸ g⟩,
    fun ⟨ψ, p, g⟩ => ⟨ψ, _, p, g, dual_val⟩⟩

section
variable {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include L

theorem single (c : π.Cuspidal) : ∃ φ : Fam F n, π.Rec rec φ ∧ ∀ ψ, (π.Rec rec ψ ↔ φ.Iso ψ) ∧ (IsFamily rec {⟨⟨n, π⟩, c⟩} ψ ↔ φ.Iso ψ) := by
  obtain ⟨k, _, ⟨σ⟩⟩ := Model.inputs.models.1 F
  have p := ((models.2.2.2.2 a ε rec L).1 k F σ).1
  obtain ⟨π₀, d, -⟩ := (p.bijection n).2 π c
  have o := (p.cuspidal n c.1 π₀ π d).parameters
  obtain ⟨φ, h⟩ := ((Model.inputs.xt.2.2 a ε rec L).1 F n π c).2.1
  have f : IsFamily rec {⟨⟨n, π⟩, c⟩} φ := ⟨1, fun _ => ⟨⟨n, π⟩, c⟩, by rw [Fin.sum_univ_one],
    (p.sums 1 (fun _ => n) (fun _ => c.1) (fun _ => π₀) _ n φ fun _ => d).2 (by rw [Fin.sum_univ_one]; exact (o φ).1 h)⟩
  exact ⟨φ, h, fun ψ => ⟨(o ψ).trans ((p.unique n φ _ ((o φ).1 h)).2.1 ψ), (((DescentOverNumberFields.result.2 a ε rec L F).1.1.isobaric n φ).2 _ f).2.1 ψ⟩⟩

theorem family_iff (c : π.Cuspidal) (ψ : Fam F n) : IsFamily rec {⟨⟨n, π⟩, c⟩} ψ ↔ π.Rec rec ψ :=
  (single L c).elim fun _ h => (h.2 ψ).2.trans (h.2 ψ).1.symm

theorem unramified {A} {ψ : Fam F n} (f : IsFamily rec A ψ) (g : ψ.Gal (dual r)) (v : Pl F) : ((∃ P, HasPolynomial r v P) → ∀ ξ ∈ A, ∃ b, ξ.1.2.HasSatakeParameters v b) ∧
    ∀ b : DescentOverNumberFields.CuspidalRepresentation F → Multiset ℂ, (∀ ξ ∈ A, ξ.1.2.HasSatakeParameters v (b ξ)) → HasPolynomial r v (monic (A.bind b)) := by
  have U 𝔓 := (DescentOverNumberFields.result.2 a ε rec L F).2.2.unramified n (dual r) A v 𝔓 ⟨continuous_dual, ψ, f, g⟩
  refine ⟨fun ⟨P, h⟩ => ?_, fun b s 𝔓 pr lies σ => ?_⟩
  · obtain ⟨𝔓, -, max, lies, -⟩ := Etale.exists_frobenius (AlgebraicClosure F) v
    refine (U 𝔓 max lies).1.2 fun σ m => ?_
    show flip (r σ) = 1
    rw [(h 𝔓 max.isPrime lies σ).1 m, map_one]
  · have := v.isMaximal
    have U := U 𝔓 (Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 v.asIdeal) lies
    refine ⟨fun m => ?_, fun m => ?_⟩
    · have e : flip (r σ) = 1 := U.1.1 (fun ξ x => ⟨_, s ξ x⟩) σ m
      rw [← flip_flip (r σ), e, map_one]
    · have e := U.2 b σ s m
      rw [dual_val, inv_inv, charpoly_transpose] at e
      rw [← e]
      exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _)

theorem At.polynomial (c : π.Cuspidal) (h : At rec π r) (v : Pl F) :
    ((∃ b, π.HasSatakeParameters v b) ↔ ∃ P, HasPolynomial r v P) ∧ ∀ b, π.HasSatakeParameters v b → HasPolynomial r v (monic b) := by
  obtain ⟨ψ, p, g⟩ := h
  have U := unramified L ((family_iff L c ψ).2 p) g v
  have e (b) (s : π.HasSatakeParameters v b) : HasPolynomial r v (monic b) := by
    have := U.2 (fun _ => b) fun ξ m => Multiset.mem_singleton.1 m ▸ s
    rwa [Multiset.singleton_bind] at this
  exact ⟨⟨fun ⟨b, s⟩ => ⟨_, e b s⟩, fun h => U.1 h _ (Multiset.mem_singleton_self _)⟩, e⟩

theorem At.of_almost (c : π.Cuspidal) (h : ∀ᶠ v in cofinite, ∃ b, π.HasSatakeParameters v b ∧ HasPolynomial r v (monic b)) : At rec π r := by
  obtain ⟨⟨ψ, g⟩, S⟩ := (((models.2.2.2.2 a ε rec L).2 F).2.2.2.2 n).1 _ (continuous_dual (r := r))
  obtain ⟨t, m, σ, x, e, P, i, -⟩ := (S ψ g).1
  obtain ⟨φ, hφ, -⟩ := id i.1
  let ξ (j) : DescentOverNumberFields.CuspidalRepresentation F := ⟨⟨m j, σ j⟩, (hφ j).1⟩
  have f : IsFamily rec (∑ j, {ξ j}) ψ := ⟨t, ξ, rfl, i.1⟩
  have bind (b : DescentOverNumberFields.CuspidalRepresentation F → Multiset ℂ) (s : Finset (Fin t)) : (∑ j ∈ s, {ξ j} : Multiset _).bind b = ∑ j ∈ s, b (ξ j) := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert j s m ih => rw [Finset.sum_insert m, Finset.sum_insert m, Multiset.add_bind, ih, Multiset.singleton_bind]
  obtain ⟨p, hp⟩ := (AutomorphicRepComparison.checks2G (UnitarySimilitudeShimura.galoisRepWeightZeroUnitary_of_cohomology LocalLanglandsCorrespondence.Top.coh)).2.2.2.2.2 F t 1 m (fun _ => n) σ (fun _ => π) (fun j => (hφ j).1) (fun _ => c) (h.mono fun v ⟨b, s, y⟩ => by
    have U := unramified L f g v
    choose! d hd using U.1 ⟨_, y⟩
    obtain ⟨𝔓, u, max, lies, frob⟩ := Etale.exists_frobenius (AlgebraicClosure F) v
    have z := congrArg Polynomial.roots (((U.2 d hd 𝔓 max.isPrime lies u).2 frob).symm.trans ((y 𝔓 max.isPrime lies u).2 frob))
    rw [monic, monic, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C, bind] at z
    exact ⟨fun j => d (ξ j), fun _ => b, fun j => hd (ξ j) (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, Multiset.mem_singleton_self _⟩), fun _ => s, z.trans (Fin.sum_univ_one fun _ => b).symm⟩)
  have same (l) (ρ : Rep F l) (c' : ρ.Cuspidal) (w : n = l) (y : ρ.V = (w ▸ π : Rep F l).V) : (⟨⟨l, ρ⟩, c'⟩ : DescentOverNumberFields.CuspidalRepresentation F) = ⟨⟨n, π⟩, c⟩ := by
    subst w
    obtain rfl := rep_ext c' c y
    rfl
  have one : ∑ j, ({ξ j} : Multiset _) = {⟨⟨n, π⟩, c⟩} :=
    (Fintype.sum_equiv p _ (fun _ => {⟨⟨n, π⟩, c⟩}) fun j => (hp j).elim fun w y => congrArg _ (same _ _ _ w y)).trans (Fin.sum_univ_one _)
  exact ⟨ψ, (family_iff L c ψ).1 (one ▸ f), g⟩

theorem At.gal (c : π.Cuspidal) (h : At rec π r) {ψ} (p : π.Rec rec ψ) : ψ.Gal (dual r) := by
  obtain ⟨φ, o, g⟩ := h
  obtain ⟨k, _, ⟨σ⟩⟩ := Model.inputs.models.1 F
  obtain ⟨P, G, -⟩ := (models.2.2.2.2 a ε rec L).1 k F σ
  obtain ⟨b, j, s, t, h, A, e, m, d, -, u⟩ := Model.artin_data Model.inputs P G (continuous_dual (r := r))
  exact Model.gal_conj e ((((G n).2 t h).2 j s ψ A m (((P.unique n φ A (u φ g)).2.1 ψ).2 (((Model.inputs.xt.2.2 a ε rec L).1 F n π c).2.2 φ ψ o p))).2 d)

theorem flat_iff (c : π.Cuspidal) {ψ} (p : π.Rec rec ψ) : Flat π ↔ DescentOverNumberFields.IsArtinType ψ := by
  refine ⟨fun h τ => h τ _ (p.2 τ), fun h τ b s x z e => ?_⟩
  obtain ⟨i⟩ := (((Model.inputs.xt.2.2 a ε rec L).1 F n π c).2.2 ψ ⟨ψ.fin, Function.update ψ.inf τ b⟩ p ⟨p.1, fun τ' => by
    show π.RecAt τ' (Function.update ψ.inf τ b τ')
    by_cases w : τ' = τ
    · subst w
      rwa [Function.update_self]
    · rw [Function.update_of_ne w]
      exact p.2 τ'⟩).2 τ
  have i : (ψ.inf τ).Equiv b := Function.update_self τ b ψ.inf ▸ i
  refine LinearMap.ext fun y => ?_
  obtain ⟨y, rfl⟩ := i.toLinearEquiv.surjective y
  have := i.toIntertwiningMap.isIntertwining _ _ x y
  rw [h τ x z e] at this
  exact this.symm
end

theorem datum : ∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec := models.2.1.2.2.1

theorem almost (u : AuxiliaryRepCondition π) : Belongs π r ↔ ∀ᶠ v in cofinite, ∃ b, π.HasSatakeParameters v b ∧ HasPolynomial r v (monic b) := by
  obtain ⟨a, ε, rec, L⟩ := datum
  exact belongs_iff.trans ⟨fun h => ((Model.inputs.checks.2.1 F).1 n π u.1 u.2).2.1.mono fun v ⟨b, s⟩ => ⟨b, s, ((h a ε rec L).polynomial L u.1 v).2 b s⟩,
    fun h _ _ _ L => .of_almost L u.1 h⟩

theorem at_iff {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) (u : AuxiliaryRepCondition π) : Belongs π r ↔ At rec π r :=
  ⟨fun h => belongs_iff.1 h a ε rec L, fun h => (almost u).2 (((Model.inputs.checks.2.1 F).1 n π u.1 u.2).2.1.mono fun v ⟨b, s⟩ => ⟨b, s, (h.polynomial L u.1 v).2 b s⟩)⟩

end MainClauses.ArithmeticGeometry.Congruence.GaloisAux

namespace MainClauses.ArithmeticGeometry.Congruence
open GaloisAux

theorem s_galois : St_galois := fun F _ _ n pos => by
  obtain ⟨a, ε, rec, L⟩ := datum
  have S := ((models.2.2.2.2 a ε rec L).2 F).2.2.2.2 n
  have O := DescentOverNumberFields.result.2 a ε rec L F
  have unit {π : AutomorphicRepresentation.Rep F n} (u : AuxiliaryRepCondition π) : DescentOverNumberFields.IsUnitary {⟨⟨n, π⟩, u.1⟩} := fun ξ m => Multiset.mem_singleton.1 m ▸ u.2
  refine ⟨fun π r u => almost u, fun π r u h => ?_, fun π u h => ?_, fun r i => ?_⟩
  · obtain ⟨ψ, p, g⟩ := (at_iff L u).1 h
    obtain ⟨-, c, conj, -⟩ := (S.1 _ continuous_dual).2 ψ g
    have t : DescentOverNumberFields.IsArtinType ψ := Model.trivial_of_gal g
    obtain ⟨M, pos', root⟩ := O.2.2.roots n ψ _ ((family_iff L u.1 ψ).2 p) (unit u) t
    refine ⟨(Formal.s_finite F _ n r.toMonoidHom r.continuous).2.1, (irreducible_dual pos).1 (c.1 ⟨π, u.1, u.2, p⟩), (flat_iff L u.1 p).2 t, fun r' => ?_,
      At.polynomial L u.1 ⟨ψ, p, g⟩, M, pos', fun v b s z m => (root v).1 (fun _ => b) (fun ξ m => Multiset.mem_singleton.1 m ▸ s) z (by rwa [Multiset.singleton_bind])⟩
    exact (at_iff L u).trans (.trans ⟨fun h' => h'.gal L u.1 p, fun g' => ⟨ψ, p, g'⟩⟩ ((conj _ continuous_dual).trans conj_dual))
  · obtain ⟨ψ, p, -⟩ := single L u.1
    have I := (((O.1.1.isobaric n ψ).2 _ ((family_iff L u.1 ψ).2 p)).2.2).2 (unit u)
    obtain ⟨s, g, c⟩ := (S.2 ψ I).2 ((flat_iff L u.1 p).1 h)
    let r : GeneralLinearForms.MainStatements₂.GaloisRep F ℂ n := ⟨GaloisAux.flip.comp s, continuous_flip.comp c⟩
    have e : GaloisAux.dual r = s := MonoidHom.ext fun x => flip_flip (s x)
    exact ⟨r, (at_iff L u).2 ⟨ψ, p, by rwa [e]⟩⟩
  · obtain ⟨⟨ψ, g⟩, T⟩ := S.1 _ (continuous_dual (r := r))
    obtain ⟨π, c, u, p⟩ := (T ψ g).2.1.2 ((irreducible_dual pos).2 i)
    exact ⟨π, ⟨c, u⟩, (at_iff L ⟨c, u⟩).2 ⟨ψ, p, g⟩⟩

end MainClauses.ArithmeticGeometry.Congruence
