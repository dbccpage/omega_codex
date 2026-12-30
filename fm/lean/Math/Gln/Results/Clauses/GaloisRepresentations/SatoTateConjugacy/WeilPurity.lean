import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.ParameterExistence
import Gln.Reciprocity.AllWeights.AutomorphicForms.GaloisConjugates.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Matrix Complex
open scoped ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)
open Lift (U)
open Transfer (Grp)

namespace HeckeCharacterWeilPurity

theorem shift_eq_zero {X : Type} [Finite X] [Nonempty X] {L : X → ℤ} {a b : X → X} {d : ℤ} (ha : ∀ x, L (a x) = -L x) (hb : ∀ x, L (b x) = -L x + d) : d = 0 := by
  obtain ⟨x, hx⟩ := Finite.exists_max L
  have u := hx (a (b x))
  have v := hx (b (a x))
  rw [ha, hb] at u
  rw [hb, ha] at v
  omega

theorem exponent_eq {a b : ℤ} (h : ∀ t : ℂ, ‖t‖ = 1 → t ^ a = t ^ b) : a = b := by
  by_contra ne
  have d : ((a - b : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 ne)
  have e := h _ (norm_exp_ofReal_mul_I (Real.pi / (a - b : ℤ)))
  rw [← div_eq_one_iff_eq (zpow_ne_zero _ (exp_ne_zero _)), ← zpow_sub₀ (exp_ne_zero _), ← exp_int_mul, ofReal_div, ofReal_intCast, ← mul_assoc, mul_div_cancel₀ _ d,
    exp_pi_mul_I] at e
  norm_num at e

def unit : Circle →ₜ* U 1 where
  toFun z := ⟨diagonal fun _ => z, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun _ => (mul_conj _).trans (by simp))⟩
  map_one' := Subtype.ext diagonal_one
  map_mul' _ _ := Subtype.ext (diagonal_mul_diagonal _ _).symm
  continuous_toFun := continuous_induced_rng.2 (Continuous.matrix_diagonal (A := fun (z : Circle) (_ : Fin 1) => (z : ℂ)) (continuous_pi fun _ => continuous_subtype_val))

variable {D : Datum} {k : Fld} [NumberField k]

def degree (A : Isob k) (τ : k →+* ℂ) : ℤ := (A.map fun π => ((π.f.parameterAtEmbedding τ).map Prod.fst).sum).sum

theorem degree_conj (A : Isob k) (τ : k →+* ℂ) : degree A ((starRingEnd ℂ).comp τ) = -degree A τ := by
  rw [degree, degree, ← Multiset.sum_map_neg]
  refine congrArg _ (Multiset.map_congr rfl fun π _ => ?_)
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj, Multiset.map_map, ← Multiset.sum_map_neg]
  rfl

theorem degree_weights {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl ℓ)} {A : Isob k} {wt} (x : IsExact σ R A wt) {e h}
    (w : ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e h) : degree A (σ.toRingHom.comp (e.comp (algebraMap k Qb))) = (A.map fun π => π.rk * wt π).sum - 2 * h.sum := by
  obtain ⟨a, rfl, ha⟩ := (x.weights e).2 h w
  rw [degree, Multiset.sum_bind, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub]
  refine congrArg _ (Multiset.map_congr rfl fun π m => ?_)
  have c := ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π.f (σ.toRingHom.comp (e.comp (algebraMap k Qb)))
  rw [ha π m, Multiset.card_map] at c
  rw [ha π m, Multiset.map_map, ← c]
  simpa [Multiset.sum_map_sub] using Multiset.sum_map_mul_left (s := a π) (a := 2) (f := id)

theorem pure (H : IsobaricReciprocity) {A : Isob k} (alg : IsLAlgebraic A) (γ : ℂ ≃+* ℂ) (τ : k →+* ℂ) :
    degree A (γ.symm.toRingHom.comp ((starRingEnd ℂ).comp (γ.toRingHom.comp τ))) = -degree A τ := by
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  obtain ⟨i⟩ := SatoTateMaximalCompact.GeometricRepresentations₃.nonempty_algEquiv k CharactersWithLocalConditions.Qb
  obtain ⟨σ⟩ := SatoTateMaximalCompact.GeometricRepresentations₃.nonempty_ringEquiv 2
  obtain ⟨R, g, ss, m⟩ := (H.2 k i 2 σ).galois A alg
  obtain ⟨A', -, m'⟩ := (H.2 k i 2 (σ.trans γ)).automorphic _ R g ss
  obtain ⟨-, -, wt, x⟩ := (H.2 k i 2 σ).compatible _ R A g ss m
  obtain ⟨-, -, wt', x'⟩ := (H.2 k i 2 (σ.trans γ)).compatible _ R A' g ss m'
  obtain ⟨d, move⟩ : ∃ d, ∀ τ, degree A' (γ.toRingHom.comp τ) = degree A τ + d := by
    refine ⟨(A'.map fun π => π.rk * wt' π).sum - (A.map fun π => π.rk * wt π).sum, fun τ => ?_⟩
    obtain ⟨e, he⟩ := ReciprocityAllWeights.GaloisConjugates.exists_lift (σ.symm.toRingHom.comp τ)
    obtain rfl : σ.toRingHom.comp (e.comp (algebraMap k Qb)) = τ := (congrArg _ he).trans (RingHom.ext fun y => σ.apply_symm_apply _)
    obtain ⟨h, w, -⟩ := (x.weights e).1
    rw [degree_weights x w]
    exact (degree_weights x' w).trans (by ring)
  have odd (τ : k →+* ℂ) : degree A (γ.symm.toRingHom.comp ((starRingEnd ℂ).comp (γ.toRingHom.comp τ))) = -degree A τ + -2 * d := by
    have e := move (γ.symm.toRingHom.comp ((starRingEnd ℂ).comp (γ.toRingHom.comp τ)))
    rw [show γ.toRingHom.comp (γ.symm.toRingHom.comp ((starRingEnd ℂ).comp (γ.toRingHom.comp τ))) = (starRingEnd ℂ).comp (γ.toRingHom.comp τ) from
      RingHom.ext fun y => γ.apply_symm_apply _, degree_conj, move] at e
    omega
  have : Nonempty (k →+* ℂ) := ⟨τ⟩
  rw [odd, shift_eq_zero (degree_conj A) odd, add_zero]

theorem single {A : Isob k} (h : AutomorphicTensorProduct.rank A = 1) : ∃ π, A = {AutomorphicTensorProduct.cf (n := 1) π one_pos} := by
  have zero (B : Isob k) (h : AutomorphicTensorProduct.rank B = 0) : B = 0 := Multiset.eq_zero_of_forall_notMem fun π m =>
    π.2.ne' (Multiset.sum_eq_zero_iff.1 h _ (Multiset.mem_map_of_mem _ m))
  induction A using Multiset.induction with
  | empty => exact absurd h zero_ne_one
  | cons π B =>
    obtain ⟨⟨n, π⟩, pos⟩ := π
    have e : n + AutomorphicTensorProduct.rank B = 1 := by simpa [AutomorphicTensorProduct.rank] using h
    have p : 0 < n := pos
    obtain rfl := zero B (by omega)
    obtain rfl : n = 1 := e
    exact ⟨π, rfl⟩

theorem part (I : In D k) {n : ℕ} (pos : 0 < n) {π : AutomorphicRepresentationsGL.Cusp k (Fin n)} (u : π.Unitary) (x : ℝ) : IsUnitaryPart (satI {AutomorphicTensorProduct.cf (π.twAbs x) pos}) {AutomorphicTensorProduct.cf π pos} := by
  obtain ⟨b, hb⟩ := (I.par.bijection n).cuspidal pos
  obtain ⟨τ, hτ⟩ := Quot.exists_rep (b ⟨π, u⟩).1
  have par := (hb _ τ).1 hτ.symm
  refine ⟨par.unitary, ?_⟩
  filter_upwards [(I.sums.satake n _ τ par).1, LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {AutomorphicTensorProduct.cf (n := n) (π.twAbs x) pos}] with v s s'
  obtain ⟨z, hz⟩ := I.sums.frobenius v
  have e := (I.sums.satake n _ τ par).2 v z s hz
  have t := AutomorphicTensorProduct.sat_twAbs (n := n) (π := π) compatibilityPrerequisites_holds.inn pos (x : ℂ) (s _ (Multiset.mem_singleton_self _)) (s' _ (Multiset.mem_singleton_self _))
  rw [satI, Multiset.singleton_bind] at e
  rw [satI, satI, Multiset.singleton_bind, Multiset.singleton_bind]
  refine .trans ?_ (congrArg (Multiset.map _) t).symm
  rw [Multiset.map_map, Dict.cpow_neg_eq]
  refine (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun a ha => ?_)
  have q : 0 < RamanujanSelberg.q v ^ (-x) := Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _
  have n1 := Exists.norm_eig (τ z) (e.symm ▸ ha)
  show a = _ * a / (‖_ * a‖ : ℝ)
  rw [norm_mul, n1, mul_one, Complex.norm_real, Real.norm_of_nonneg q.le, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 q.ne')]

theorem degree_eq (I : In D k) {ρ : Rep D k 1} {A B : Isob k} (alg : IsLAlgebraic A) (rank : AutomorphicTensorProduct.rank A = 1) (p : IsUnitaryPart (satI A) B) (par : IsParameter B ρ) {x} {m : ℤ}
    (h : ∀ t : ℂˣ, mat ρ (x⁻¹ * D.ι t * x) = diagonal fun _ => ((t : ℂ) / ‖(t : ℂ)‖) ^ m) : degree A (D.emb (inc k) x) = m := by
  obtain ⟨π, rfl⟩ := single rank
  obtain ⟨π, s, u, rfl⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary one_pos π
  obtain ⟨B', one, -⟩ := I.algebraic _ alg
  obtain rfl := ((one _).1 p).trans ((one _).1 (part I one_pos u s)).symm
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 (ReciprocityAllWeights.GaloisAwayFromEll.card_archimedeanParameter π (D.emb (inc k) x))
  have e : degree {AutomorphicTensorProduct.cf (π.twAbs s) one_pos} (D.emb (inc k) x) = a.1 := by
    have t := ReciprocityAllWeights.GaloisAwayFromEll.archimedeanParameter_twist_abs π s (D.emb (inc k) x)
    simp [degree, t, ha]
  refine e.trans (exponent_eq fun t ht => ?_)
  have c := (((I.par.bijection 1).characters _ ρ).1.1 par).2.complex x (Units.mk0 t (norm_ne_zero_iff.1 (ht.trans_ne one_ne_zero)))
  rw [h] at c
  simpa [characterOnComplexUnits, BaseChangeAndInduction.pE, ha, AutomorphicRepresentationsGL.chC, ht] using c.symm

end HeckeCharacterWeilPurity

theorem s_weil : St_realise → St_weil := fun real D all N ξ h w op type par y x => by
  obtain ⟨E, fin, le⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (op.mem_nhds N.one_mem)
  have : NumberField E := ⟨⟩
  have le' : (CharactersWithLocalConditions.Gal E).comap D.gal ≤ N.comap D.gal := fun _ m => le m
  let ρ : Rep D E 1 := HeckeCharacterWeilPurity.unit.comp (ξ.comp ⟨Subgroup.inclusion le', continuous_subtype_val.subtype_mk _⟩)
  have val (x) (t : ℂˣ) : mat ρ (x⁻¹ * D.ι t * x) = diagonal fun _ => ((t : ℂ) / ‖(t : ℂ)‖) ^ h (D.gal x) := by
    have m : x⁻¹ * D.ι t * x ∈ (CharactersWithLocalConditions.Gal E).comap D.gal := by simp [D.ι_gal]
    rw [mat, dite_eq_left m, ← type x t ⟨_, le' m⟩ rfl]
    rfl
  have sign (x) : mat ρ (x⁻¹ * D.ι (-1) * x) = diagonal fun _ => (-1) ^ w := by
    have e := zpow_add₀ (a := (-1 : ℂ)) (by simp) (h (D.gal x) - w) w
    rw [sub_add_cancel, (par _).neg_one_zpow, one_mul] at e
    simp [val, e]
  obtain ⟨A, B, alg, rank, p, q⟩ := real D E (all E) 1 ρ fun x => ⟨fun t e => by rw [val, ← e, div_self t.ne_zero, _root_.one_zpow, diagonal_one],
    (sign x).trans (by simpa using (sign 1).symm)⟩
  have : Countable Qb := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qb).mono fun a _ => Algebra.IsAlgebraic.isAlgebraic a)
  obtain ⟨γ, hγ⟩ := ReciprocityAllWeights.GaloisConjugates.extension Qb D.e (D.e.comp (y : Qb →+* Qb))
  obtain ⟨z, hz⟩ := D.onto (y⁻¹ * D.gal D.j * y * x)
  obtain ⟨x, rfl⟩ := D.onto x
  rw [← hz, ← HeckeCharacterWeilPurity.degree_eq (all E) alg rank p q (val z), ← HeckeCharacterWeilPurity.degree_eq (all E) alg rank p q (val x), ← HeckeCharacterWeilPurity.pure (all E).reciprocity alg γ]
  refine congrArg _ (RingHom.ext fun a => γ.eq_symm_apply.2 ((hγ _).trans ?_))
  refine .trans ?_ (congrArg conj (hγ _).symm)
  refine .trans (congrArg D.e ?_) (D.j_gal _)
  rw [hz]
  exact y.apply_symm_apply _

end MainClauses.ArithmeticGeometry.Name
