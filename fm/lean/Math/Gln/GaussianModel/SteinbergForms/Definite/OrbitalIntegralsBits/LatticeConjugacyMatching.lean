import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.Defs
import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.SkolemNoether
import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.MaximalSubfields

noncomputable section
namespace SteinbergForms.Definite.Orbits
open Polynomial Function NumberField
set_option linter.unusedSectionVars false

variable [Datum] {B B' α : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [DivisionRing B'] [Algebra F B'] [Cyclic B'] {y : Addrˣ} {ψ : LeafGroup → α}

theorem reducedCharpoly_mul_comm {R : Type} [CommRing R] [Algebra F R] (x y : Alg B R) : reducedCharpoly (x * y) = reducedCharpoly (y * x) := by
  obtain ⟨K, _, ρ, φ, h, i⟩ := Alg.exists_matrices B R
  exact map_injective φ i (by simpa only [← charpoly_eq_map_reducedCharpoly ρ φ h, map_mul] using Matrix.charpoly_mul_comm ..)

abbrev norm : Bˣ →* Fˣ := Units.map baseReducedNorm

def twist (δ : Bˣ) (γ : Gamma B) : Gamma B := MulAut.conjNormal δ γ

theorem val_twist (δ : Bˣ) (γ) : (twist δ γ).1 = δ * γ * δ⁻¹ := rfl

theorem baseReducedCharpoly_twist (δ : Bˣ) (γ) : baseReducedCharpoly (twist δ γ).1.1 = baseReducedCharpoly γ.1.1 := by
  rw [baseReducedCharpoly, val_twist, Units.val_mul, map_mul, reducedCharpoly_mul_comm, ← map_mul, ← Units.val_mul, inv_mul_cancel_left, baseReducedCharpoly]

theorem reducedCharpoly_eq_of_isConj {γ γ' : Gamma B} (h : IsConj γ γ') : baseReducedCharpoly γ.1.1 = baseReducedCharpoly γ'.1.1 := by
  obtain ⟨δ, rfl⟩ := isConj_iff.1 h
  exact (baseReducedCharpoly_twist δ.1 γ).symm

theorem exists_twist {γ γ' : Gamma B} (i : Irreducible (baseReducedCharpoly γ.1.1)) (e : baseReducedCharpoly γ'.1.1 = baseReducedCharpoly γ.1.1) : ∃ δ, twist δ γ = γ' :=
  (isConj_of_reducedCharpoly_eq i e).imp fun _ h => Subtype.ext (mul_inv_eq_of_eq_mul (Units.ext h))

theorem isConj_twist {δ ε : Bˣ} {γ} : IsConj (twist δ γ) (twist ε γ) ↔ ∃ z, Commute z γ.1 ∧ norm δ = norm ε * norm z := by
  refine isConj_iff.trans ⟨fun ⟨u, e⟩ => ⟨ε⁻¹ * u * δ, ?_, ?_⟩, fun ⟨z, c, e⟩ => ⟨⟨ε * z * δ⁻¹, ?_⟩, Subtype.ext ?_⟩⟩
  · simpa [val_twist, mul_assoc, commute_iff_eq] using congr(ε⁻¹ * ($e).1 * u * δ)
  · rw [map_mul, map_mul, show norm u.1 = 1 from u.2, mul_one, map_inv, mul_inv_cancel_left]
  · show norm _ = 1; rw [map_mul, map_inv, e, map_mul, mul_inv_cancel]
  · show ε * z * δ⁻¹ * (δ * γ * δ⁻¹) * (ε * z * δ⁻¹)⁻¹ = ε * γ * ε⁻¹
    conv_rhs => rw [← c.mul_inv_cancel]
    group

theorem norm_surjective : Surjective (norm (B := B)) := fun a =>
  (baseReducedNorm_surjective (B := B) a).elim fun x e => ⟨.mk0 x fun z => a.ne_zero (by simp [← e, z]), Units.ext e⟩

variable (B) in
structure Copy where
  hom : B →+* Addr
  scalar (a) : hom (algebraMap F B a) = algebraMap Scal Addr (algebraMap F Scal a)
  auxiliary_eq (x) : reducedCharpoly (hom x) = (baseReducedCharpoly x).map (algebraMap F Scal)

def copy : Copy D := ⟨otherAlgebraAddr, otherAlgebraAddr_algebraMap, fun _ => (reducedCharpoly_localComparison _).trans (reducedCharpoly_of _)⟩
def copy' : Copy D' := ⟨addr, Alg.of_algebraMap, reducedCharpoly_of⟩

namespace Copy
variable (ι : Copy B) (ι' : Copy B')

def unit : Bˣ →* Addrˣ := Units.map ι.hom.toMonoidHom

theorem injective : Injective ι.unit := Units.map_injective ι.hom.injective

theorem unitReducedNorm_eq (δ) : unitReducedNorm (ι.unit δ) = Units.map (algebraMap F Scal).toMonoidHom (norm δ) := Units.ext <|
  show (-1) ^ n * (reducedCharpoly (ι.hom δ)).coeff 0 = algebraMap F Scal ((-1) ^ n * (baseReducedCharpoly δ.1).coeff 0) by simp [auxiliary_eq]

variable {ι ι'}

theorem exists_commute {a b z} (e : SemiconjBy y (ι.unit a) (ι'.unit b)) (i : Irreducible (baseReducedCharpoly a.1)) (c : Commute z a) :
    ∃ z', SemiconjBy y (ι.unit z) (ι'.unit z') ∧ Commute z' b := by
  obtain ⟨q, k⟩ := exists_aeval i c.units_val
  have s : SemiconjBy y.1 (ι.hom (aeval a.1 q)) (ι'.hom (aeval b.1 q)) := q.induction_on' (fun _ _ p q => by simpa only [map_add] using p.add_right q) fun k r => by
    simp only [aeval_monomial, map_mul, map_pow, scalar]
    exact .mul_right (Algebra.commute_algebraMap_right ..) (e.units_val.pow_right k)
  rw [k] at s
  refine ⟨.mk0 (aeval b.1 q) fun o => (y * ι.unit z).ne_zero (s.eq.trans (by rw [o, map_zero, zero_mul])), .units_of_val s, .units_of_val ?_⟩
  simpa using (Commute.all q X).map (aeval b.1)

theorem isConj_twist {γ : Gamma B} {γ' : Gamma B'} (e : SemiconjBy y (ι.unit γ) (ι'.unit γ')) (i : Irreducible (baseReducedCharpoly γ.1.1)) {δ ε δ' ε'}
    (a : norm δ = norm δ') (b : norm ε = norm ε') (h : IsConj (twist δ γ) (twist ε γ)) : IsConj (twist δ' γ') (twist ε' γ') := by
  obtain ⟨z, c, k⟩ := Orbits.isConj_twist.1 h
  obtain ⟨z', s, c'⟩ := exists_commute e i c
  have := semiconjBy_iff_eq.1 (s.map unitReducedNorm)
  rw [unitReducedNorm_eq, unitReducedNorm_eq] at this
  exact Orbits.isConj_twist.2 ⟨z', c', by rw [← a, ← b, k, Units.map_injective (algebraMap F Scal).injective this]⟩

end Copy

structure Matched (ψ : LeafGroup → α) (γ : Gamma D) (γ' : Γ) : Prop where
  irreducible : Irreducible (baseReducedCharpoly γ.1.1)
  eq : baseReducedCharpoly γ'.1.1 = baseReducedCharpoly γ.1.1
  conj : ∃ y h, (∀ u, ψ (LeafGroup.conj h u) = ψ u) ∧ unitReducedNorm y = unitReducedNorm h ∧ SemiconjBy y (copy'.unit γ') (copy.unit γ)

theorem Matched.irreducible' {γ γ'} (h : Matched ψ γ γ') : Irreducible (baseReducedCharpoly γ'.1.1) := h.eq ▸ h.irreducible

theorem semiconj_twist {γ : Gamma D} {γ' : Γ} (e : SemiconjBy y (copy'.unit γ') (copy.unit γ)) (δ δ') :
    SemiconjBy (copy.unit δ * y * (copy'.unit δ')⁻¹) (copy'.unit (twist δ' γ')) (copy.unit (twist δ γ)) :=
  (((SemiconjBy.conj_mk δ γ.1).map copy.unit).mul_left e).mul_left ((SemiconjBy.conj_mk δ' γ'.1).map copy'.unit).inv_symm_left

theorem Matched.twist {γ γ' δ δ'} (h : Matched ψ γ γ') (e : norm δ = norm δ') : Matched ψ (twist δ γ) (twist δ' γ') := by
  obtain ⟨i, p, y, h, s, k, c⟩ := h
  exact ⟨by rwa [baseReducedCharpoly_twist], by rwa [baseReducedCharpoly_twist, baseReducedCharpoly_twist], _, h, s,
    by rw [map_mul, map_mul, map_inv, Copy.unitReducedNorm_eq, Copy.unitReducedNorm_eq, e, k, mul_inv_cancel_comm], semiconj_twist c δ δ'⟩

theorem exists_symmetry (s : Stable ψ) (r : Scalˣ) :
    ∃ h a, (∀ u, ψ (LeafGroup.conj h u) = ψ u) ∧ unitReducedNorm h * Units.map (algebraMap F Scal).toMonoidHom a = r := by
  obtain ⟨h, e, k⟩ := s (QuotientGroup.mk (Away.idele r))
  obtain ⟨_, ⟨a, rfl⟩, e⟩ := (QuotientGroup.mk'_eq_mk' _).1 e
  have p {S} (l : S ⊆ lams) (z : (Away S)ˣ) : Away.proj lams (Away.idele z).1 = Away.restrict l z := by
    rw [Away.val_idele, map_add, map_sub, ← Away.adele_one, ← Away.restrict_apply l, ← Away.restrict_apply l, map_one, map_one, sub_self, add_zero]
  have := congr(Away.proj lams ($e).1)
  rw [Units.val_mul, map_mul, p subset_rfl] at this
  exact ⟨_, a, k, Units.ext ((congrArg (· * _) ((Full.reducedNorm_eq_away_reducedNorm _).trans (p _ (unitReducedNorm h)).symm)).trans (this.trans (Away.proj_adele _)))⟩

theorem exists_matched (s : Stable ψ) {γ : Gamma D} (i : Irreducible (baseReducedCharpoly γ.1.1)) : ∃ γ', Matched ψ γ γ' := by
  obtain ⟨γ', e⟩ := exists_gamma_baseReducedCharpoly_eq D' i fun _ l => irreducible_local (ramified_D l) i
  obtain ⟨y, c⟩ := (exchange_away lams).isConj (a := copy'.hom γ'.1.1) (b := copy.hom γ.1.1) (by rw [Copy.auxiliary_eq, e]; exact i.separable.map)
    (by rw [Copy.auxiliary_eq, Copy.auxiliary_eq, e])
  obtain ⟨h, a, k, q⟩ := exists_symmetry s (unitReducedNorm y)
  obtain ⟨δ, rfl⟩ := norm_surjective (B := D') a
  exact ⟨twist δ γ', i, (baseReducedCharpoly_twist ..).trans e, y * (copy'.unit δ)⁻¹, h, k, by rw [map_mul, map_inv, Copy.unitReducedNorm_eq, ← q, mul_inv_cancel_right],
    .mul_left (.units_of_val c) ((SemiconjBy.conj_mk δ γ'.1).map copy'.unit).inv_symm_left⟩

theorem exists_matching (s : Stable ψ) : ∃ (I : Type) (p : I → Gamma D) (q : I → Γ), (∀ i, Matched ψ (p i) (q i)) ∧
    (∀ i j, IsConj (p i) (p j) ↔ IsConj (q i) (q j)) ∧
    ∀ γ : Gamma D, Irreducible (baseReducedCharpoly γ.1.1) → (∃ i, p i = γ) ∧ ∀ γ' : Γ, baseReducedCharpoly γ'.1.1 = baseReducedCharpoly γ.1.1 → ∃ i, q i = γ' := by
  let E := {f // Irreducible f ∧ ∃ γ : Gamma D, baseReducedCharpoly γ.1.1 = f}
  choose p e using fun f : E => f.2.2
  choose q h using fun f : E => exists_matched s (γ := p f) (e f ▸ f.2.1)
  refine ⟨E × {δ : Dˣ × D'ˣ // norm δ.1 = norm δ.2}, fun i => twist i.2.1.1 (p i.1), fun i => twist i.2.1.2 (q i.1), fun i => (h _).twist i.2.2,
    fun ⟨f, δ⟩ ⟨g, ε⟩ => ?_, fun γ i => ?_⟩
  · obtain ⟨y, -, -, -, k⟩ := (h f).conj
    constructor <;> intro c <;> obtain rfl : f = g := Subtype.ext (by simpa only [baseReducedCharpoly_twist, (h _).eq, e] using reducedCharpoly_eq_of_isConj c)
    exacts [Copy.isConj_twist k.inv_symm_left (h f).irreducible δ.2 ε.2 c, Copy.isConj_twist k (h f).irreducible' δ.2.symm ε.2.symm c]
  let f : E := ⟨_, i, γ, rfl⟩
  refine ⟨?_, fun γ' k => ?_⟩
  · obtain ⟨δ, t⟩ := exists_twist (γ' := γ) (h f).irreducible (e f).symm
    obtain ⟨δ', k⟩ := norm_surjective (B := D') (norm δ)
    exact ⟨⟨f, (δ, δ'), k.symm⟩, t⟩
  · obtain ⟨δ', t⟩ := exists_twist (h f).irreducible' (k.trans ((h f).eq.trans (e f)).symm)
    obtain ⟨δ, k⟩ := norm_surjective (B := D) (norm δ')
    exact ⟨⟨f, (δ, δ'), k⟩, t⟩

theorem charpoly_matL (i x) : (matL i x).charpoly = (baseReducedCharpoly x).map (embL i) := charpoly_eq_map_reducedCharpoly_base _ _ (matL_algebraMap i) x

theorem elliptic_iff {γ' : Γ} (h : Irreducible (baseReducedCharpoly γ'.1.1)) : (∀ i, Irreducible (matL i γ'.1.1).charpoly) ↔ ∃ γ : Gamma D, baseReducedCharpoly γ.1.1 = baseReducedCharpoly γ'.1.1 := by
  have k (i) (f : F[X]) : Irreducible (f.map (embL i)) ↔ Irreducible (f.map (algebraMap F ((lam i).adicCompletion F))) := by
    rw [← MulEquiv.irreducible_iff (mapEquiv (SteinbergRankThree.completionEquiv (embL i) (norm_embL i))), mapEquiv_apply, map_map]
    congr!; exact RingHom.ext fun _ => (SteinbergRankThree.completionEquiv_algebraMap ..).symm
  simp only [charpoly_matL, k]
  refine ⟨fun k => exists_gamma_baseReducedCharpoly_eq D h fun v l => ?_, fun ⟨γ, e⟩ i => e ▸ irreducible_local (ramified_D (Hasse.ell_mem_lam i)) (e ▸ h)⟩
  by_cases m : v ∈ lams
  · obtain ⟨i, rfl⟩ := mem_places_iff_exists_index.1 m; exact k i
  · exact irreducible_local (ramified_D' m l) h

theorem Copy.irreducible {p : ℕ} [Fact p.Prime] {P : SplitPrime D p} [Zero α] (ι : Copy B) (r : Regular P ψ) {x} {g : G} (e : g.1.1 = ι.hom x) {u}
    (z : ψ (u⁻¹ * G.toGc g * u) ≠ 0) : Irreducible (baseReducedCharpoly x) := irreducible_reducedCharpoly fun f k l o => by
  obtain ⟨u, rfl⟩ := G.toGc_surjective u
  obtain ⟨y, t⟩ := Full.toG_surjective (u⁻¹ * g * u)
  refine r y (by rwa [← Full.toGc_toG, t, map_mul, map_mul, map_inv]) ((f.map (algebraMap F Scal)).map P.onX.val) k l ?_
  rw [Split.val_glAt, ← P.onX_addr, charpoly_eq_map_reducedCharpoly _ _ P.onX.mat_algebraMap, ← Full.val_toG, t, show (u⁻¹ * g * u).1.1 = u.1⁻¹.1 * g.1.1 * u.1.1 from rfl,
    reducedCharpoly_mul_comm, Units.mul_inv_cancel_left, e, ι.auxiliary_eq, o, Polynomial.map_pow, Polynomial.map_pow]

end SteinbergForms.Definite.Orbits
