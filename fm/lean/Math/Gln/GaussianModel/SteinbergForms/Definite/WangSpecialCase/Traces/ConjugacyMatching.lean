import Gln.GaussianModel.SteinbergForms.Definite.OrbitalIntegralsBits.Main

noncomputable section
namespace SteinbergForms.Definite.Wang.Twisted
open Polynomial Function NumberField
open Definite.Orbits (Copy copy copy' norm norm_surjective reducedCharpoly_mul_comm irreducible_local charpoly_matL)
open scoped MatrixGroups
set_option linter.unusedSectionVars false
variable [Datum] {B B' α : Type} [DivisionRing B] [Algebra F B] [Cyclic B] [DivisionRing B'] [Algebra F B'] [Cyclic B'] {y : Addrˣ} {Ψ : Addrˣ → α} {a : Fˣ}

variable (B a) in
abbrev Coset := {γ : Bˣ // Orbits.norm γ = a}

def twist (δ : Bˣ) (γ : Coset B a) : Coset B a := ⟨δ * γ * δ⁻¹, by rw [map_mul, map_mul, map_inv, γ.2, mul_inv_cancel_comm]⟩

theorem val_twist (δ : Bˣ) (γ : Coset B a) : (twist δ γ).1 = δ * γ * δ⁻¹ := rfl

instance : MulAction (Gamma B) (Coset B a) where
  smul u := twist u.1
  one_smul γ := Subtype.ext (show 1 * γ.1 * 1⁻¹ = _ by simp)
  mul_smul u v γ := Subtype.ext (show u.1 * v.1 * γ.1 * (u.1 * v.1)⁻¹ = u.1 * (v.1 * γ.1 * v.1⁻¹) * u.1⁻¹ by group)

theorem val_smul (u : Gamma B) (γ : Coset B a) : (u • γ).1 = u.1 * γ * u.1⁻¹ := rfl

def Conj (γ γ' : Coset B a) : Prop := ∃ u : Gamma B, u • γ = γ'

theorem baseReducedCharpoly_twist_coset (δ : Bˣ) (γ : Coset B a) : baseReducedCharpoly (twist δ γ).1.1 = baseReducedCharpoly γ.1.1 := by
  rw [baseReducedCharpoly, val_twist, Units.val_mul, map_mul, reducedCharpoly_mul_comm, ← map_mul, ← Units.val_mul, inv_mul_cancel_left, baseReducedCharpoly]

theorem Conj.baseReducedCharpoly_eq_of_conj {γ γ' : Coset B a} (h : Conj γ γ') : baseReducedCharpoly γ.1.1 = baseReducedCharpoly γ'.1.1 := by
  obtain ⟨δ, rfl⟩ := h
  exact (baseReducedCharpoly_twist_coset δ.1 γ).symm

theorem exists_twist {γ γ' : Coset B a} (i : Irreducible (baseReducedCharpoly γ.1.1)) (e : baseReducedCharpoly γ'.1.1 = baseReducedCharpoly γ.1.1) : ∃ δ, twist δ γ = γ' :=
  (Orbits.isConj_of_reducedCharpoly_eq i e).imp fun _ h => Subtype.ext (mul_inv_eq_of_eq_mul (Units.ext h))

theorem conj_twist {δ ε : Bˣ} {γ : Coset B a} : Conj (twist δ γ) (twist ε γ) ↔ ∃ z, Commute z γ.1 ∧ Orbits.norm δ = Orbits.norm ε * Orbits.norm z := by
  refine ⟨fun ⟨u, e⟩ => ⟨ε⁻¹ * u * δ, ?_, ?_⟩, fun ⟨z, c, e⟩ => ⟨⟨ε * z * δ⁻¹, ?_⟩, Subtype.ext ?_⟩⟩
  · simpa [val_twist, val_smul, mul_assoc, commute_iff_eq] using congr(ε⁻¹ * ($e).1 * u * δ)
  · rw [map_mul, map_mul, show Orbits.norm u.1 = 1 from u.2, mul_one, map_inv, mul_inv_cancel_left]
  · show Orbits.norm _ = 1; rw [map_mul, map_inv, e, map_mul, mul_inv_cancel]
  · show ε * z * δ⁻¹ * (δ * γ * δ⁻¹) * (ε * z * δ⁻¹)⁻¹ = ε * γ * ε⁻¹
    conv_rhs => rw [← c.mul_inv_cancel]
    group

theorem Conj.transfer {ι : Copy B} {ι' : Copy B'} {γ : Coset B a} {γ' : Coset B' a} (e : SemiconjBy y (ι.unit γ) (ι'.unit γ')) (i : Irreducible (baseReducedCharpoly γ.1.1)) {δ ε δ' ε'}
    (p : Orbits.norm δ = Orbits.norm δ') (q : Orbits.norm ε = Orbits.norm ε') (h : Conj (twist δ γ) (twist ε γ)) : Conj (twist δ' γ') (twist ε' γ') := by
  obtain ⟨z, c, k⟩ := conj_twist.1 h
  obtain ⟨z', s, c'⟩ := Copy.exists_commute e i c
  have := semiconjBy_iff_eq.1 (s.map unitReducedNorm)
  rw [Copy.unitReducedNorm_eq, Copy.unitReducedNorm_eq] at this
  exact conj_twist.2 ⟨z', c', by rw [← p, ← q, k, Units.map_injective (algebraMap F Scal).injective this]⟩

def Stable (Ψ : Addrˣ → α) : Prop := ∀ c, ∃ h, CM.det h = c ∧ ∀ u, Ψ (Full.toAddr h * u * (Full.toAddr h)⁻¹) = Ψ u

structure Matched (Ψ : Addrˣ → α) (γ : Coset D a) (γ' : Coset D' a) : Prop where
  irreducible : Irreducible (baseReducedCharpoly γ.1.1)
  eq : baseReducedCharpoly γ'.1.1 = baseReducedCharpoly γ.1.1
  conj : ∃ y h, (∀ u, Ψ (h * u * h⁻¹) = Ψ u) ∧ unitReducedNorm y = unitReducedNorm h ∧ SemiconjBy y (copy'.unit γ') (copy.unit γ)

theorem Matched.irreducible' {γ} {γ' : Coset D' a} (h : Matched Ψ γ γ') : Irreducible (baseReducedCharpoly γ'.1.1) := h.eq ▸ h.irreducible

theorem Matched.twist {γ δ δ'} {γ' : Coset D' a} (h : Matched Ψ γ γ') (e : Orbits.norm δ = Orbits.norm δ') : Matched Ψ (twist δ γ) (twist δ' γ') := by
  obtain ⟨i, p, y, h, s, k, c⟩ := h
  exact ⟨by rwa [baseReducedCharpoly_twist_coset], by rwa [baseReducedCharpoly_twist_coset, baseReducedCharpoly_twist_coset], copy.unit δ * y * (copy'.unit δ')⁻¹, h, s,
    by rw [map_mul, map_mul, map_inv, Copy.unitReducedNorm_eq, Copy.unitReducedNorm_eq, e, k, mul_inv_cancel_comm],
    (((SemiconjBy.conj_mk δ γ.1).map copy.unit).mul_left c).mul_left ((SemiconjBy.conj_mk δ' γ'.1).map copy'.unit).inv_symm_left⟩

theorem exists_symmetry (s : Stable Ψ) (r : Scalˣ) :
    ∃ h a, (∀ u, Ψ (h * u * h⁻¹) = Ψ u) ∧ unitReducedNorm h * Units.map (algebraMap F Scal).toMonoidHom a = r := by
  obtain ⟨h, e, k⟩ := s (QuotientGroup.mk (Away.idele r))
  obtain ⟨_, ⟨a, rfl⟩, e⟩ := (QuotientGroup.mk'_eq_mk' _).1 e
  have p {S} (l : S ⊆ lams) (z : (Away S)ˣ) : Away.proj lams (Away.idele z).1 = Away.restrict l z := by
    rw [Away.val_idele, map_add, map_sub, ← Away.adele_one, ← Away.restrict_apply l, ← Away.restrict_apply l, map_one, map_one, sub_self, add_zero]
  have := congr(Away.proj lams ($e).1)
  rw [Units.val_mul, map_mul, p subset_rfl] at this
  exact ⟨_, a, k, Units.ext ((congrArg (· * _) ((Full.reducedNorm_eq_away_reducedNorm _).trans (p _ (unitReducedNorm h)).symm)).trans (this.trans (Away.proj_adele _)))⟩

variable (B) in
theorem exists_coset_baseReducedCharpoly_eq {γ : Coset B' a} (i : Irreducible (baseReducedCharpoly γ.1.1))
    (h : ∀ v : GaussianFoundations.Ideles.Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → Irreducible ((baseReducedCharpoly γ.1.1).map (algebraMap F (v.adicCompletion F)))) :
    ∃ δ : Coset B a, baseReducedCharpoly δ.1.1 = baseReducedCharpoly γ.1.1 := by
  have mo : (baseReducedCharpoly γ.1.1).Monic := monic_reducedCharpoly _
  have d : (baseReducedCharpoly γ.1.1).natDegree = n := natDegree_reducedCharpoly _
  obtain ⟨x, e⟩ : ∃ x : B, baseReducedCharpoly x = baseReducedCharpoly γ.1.1 := by
    generalize baseReducedCharpoly γ.1.1 = f at *
    have := Fact.mk i
    let b := AdjoinRoot.powerBasis i.ne_zero
    have := b.finite
    have := NumberField.of_module_finite F (AdjoinRoot f)
    have m : minpoly F b.gen = f := AdjoinRoot.minpoly_powerBasis_gen_of_monic mo
    obtain ⟨φ⟩ := Cyclic.nonempty_algHom_of_subsingleton B (b.finrank.trans d) fun v l _ => Orbits.subsingleton_primesOver b (by rw [m]; exact h v l)
    refine ⟨φ b.gen, eq_of_monic_of_dvd_of_natDegree_le mo (monic_reducedCharpoly _) ?_ ((natDegree_reducedCharpoly _).trans d.symm).le⟩
    exact ((minpoly.algHom_eq φ φ.injective _).trans m).symm.dvd.trans (minpoly.dvd _ _ (Orbits.aeval_reducedCharpoly_self _))
  have o : baseReducedNorm x = a := (Orbits.baseReducedNorm_eq_of_baseReducedCharpoly_eq e).trans (congrArg Units.val γ.2)
  exact ⟨⟨.mk0 x fun z => a.ne_zero (by simp [← o, z]), Units.ext o⟩, e⟩

theorem exists_matched (s : Stable Ψ) {γ : Coset D a} (i : Irreducible (baseReducedCharpoly γ.1.1)) : ∃ γ', Matched Ψ γ γ' := by
  obtain ⟨γ', e⟩ := exists_coset_baseReducedCharpoly_eq D' i fun _ l => irreducible_local (ramified_D l) i
  obtain ⟨y, c⟩ := (Orbits.exchange_away lams).isConj (a := copy'.hom γ'.1.1) (b := copy.hom γ.1.1) (by rw [Copy.auxiliary_eq, e]; exact i.separable.map)
    (by rw [Copy.auxiliary_eq, Copy.auxiliary_eq, e])
  obtain ⟨h, b, k, q⟩ := exists_symmetry s (unitReducedNorm y)
  obtain ⟨δ, rfl⟩ := norm_surjective (B := D') b
  exact ⟨twist δ γ', i, (baseReducedCharpoly_twist_coset ..).trans e, y * (copy'.unit δ)⁻¹, h, k, by rw [map_mul, map_inv, Copy.unitReducedNorm_eq, ← q, mul_inv_cancel_right],
    .mul_left (.units_of_val c) ((SemiconjBy.conj_mk δ γ'.1).map copy'.unit).inv_symm_left⟩

variable (a) in
theorem exists_matching (s : Stable Ψ) : ∃ (I : Type) (p : I → Coset D a) (q : I → Coset D' a), (∀ i, Matched Ψ (p i) (q i)) ∧
    (∀ i j, Conj (p i) (p j) ↔ Conj (q i) (q j)) ∧
    ∀ γ : Coset D a, Irreducible (baseReducedCharpoly γ.1.1) → (∃ i, p i = γ) ∧ ∀ γ' : Coset D' a, baseReducedCharpoly γ'.1.1 = baseReducedCharpoly γ.1.1 → ∃ i, q i = γ' := by
  let E := {f // Irreducible f ∧ ∃ γ : Coset D a, baseReducedCharpoly γ.1.1 = f}
  choose p e using fun f : E => f.2.2
  choose q h using fun f : E => exists_matched s (γ := p f) (e f ▸ f.2.1)
  refine ⟨E × {δ : Dˣ × D'ˣ // Orbits.norm δ.1 = Orbits.norm δ.2}, fun i => twist i.2.1.1 (p i.1), fun i => twist i.2.1.2 (q i.1), fun i => (h _).twist i.2.2,
    fun ⟨f, δ⟩ ⟨g, ε⟩ => ?_, fun γ i => ?_⟩
  · obtain ⟨y, -, -, -, k⟩ := (h f).conj
    constructor <;> intro c <;> obtain rfl : f = g := Subtype.ext (by simpa only [baseReducedCharpoly_twist_coset, (h _).eq, e] using c.baseReducedCharpoly_eq_of_conj)
    exacts [c.transfer k.inv_symm_left (h f).irreducible δ.2 ε.2, c.transfer k (h f).irreducible' δ.2.symm ε.2.symm]
  let f : E := ⟨_, i, γ, rfl⟩
  refine ⟨?_, fun γ' k => ?_⟩
  · obtain ⟨δ, t⟩ := exists_twist (γ' := γ) (h f).irreducible (e f).symm
    obtain ⟨δ', k⟩ := norm_surjective (B := D') (Orbits.norm δ)
    exact ⟨⟨f, (δ, δ'), k.symm⟩, t⟩
  · obtain ⟨δ', t⟩ := exists_twist (h f).irreducible' (k.trans ((h f).eq.trans (e f)).symm)
    obtain ⟨δ, k⟩ := norm_surjective (B := D) (Orbits.norm δ')
    exact ⟨⟨f, (δ, δ'), k⟩, t⟩

theorem elliptic_iff {γ' : Coset D' a} (h : Irreducible (baseReducedCharpoly γ'.1.1)) : (∀ i, Irreducible (matL i γ'.1.1).charpoly) ↔ ∃ γ : Coset D a, baseReducedCharpoly γ.1.1 = baseReducedCharpoly γ'.1.1 := by
  have k (i) (f : F[X]) : Irreducible (f.map (embL i)) ↔ Irreducible (f.map (algebraMap F ((lam i).adicCompletion F))) := by
    rw [← MulEquiv.irreducible_iff (mapEquiv (SteinbergRankThree.completionEquiv (embL i) (norm_embL i))), mapEquiv_apply, map_map]
    congr!; exact RingHom.ext fun _ => (SteinbergRankThree.completionEquiv_algebraMap ..).symm
  simp only [charpoly_matL, k]
  refine ⟨fun k => exists_coset_baseReducedCharpoly_eq D h fun v l => ?_, fun ⟨γ, e⟩ i => e ▸ irreducible_local (ramified_D (Hasse.ell_mem_lam i)) (e ▸ h)⟩
  by_cases m : v ∈ lams
  · obtain ⟨i, rfl⟩ := mem_places_iff_exists_index.1 m; exact k i
  · exact irreducible_local (ramified_D' m l) h

theorem charpoly_smul {b : ℚ_[ℓ]} (z : b ≠ 0) (x : Mat ℚ_[ℓ]) :
    (Irreducible (b • x).charpoly ↔ Irreducible x.charpoly) ∧ (x.charpoly.Separable → (b • x).charpoly.Separable) := by
  have := invertibleOfNonzero z
  have k : Associated (algEquivCMulXAddC b 0 (b • x).charpoly) x.charpoly := .trans (.of_eq <| Polynomial.funext fun t => by
    have : Matrix.scalar (Fin n) (b * t) - b • x = b • (Matrix.scalar _ t - x) := by rw [smul_sub, map_mul, Matrix.smul_eq_diagonal_mul (Matrix.scalar _ t)]; rfl
    simp [← comp_eq_aeval, Matrix.eval_charpoly, this, -Matrix.scalar_apply, -map_mul]) (associated_unit_mul_left _ _ (isUnit_C.2 (z.isUnit.pow n)))
  refine ⟨(MulEquiv.irreducible_iff _).symm.trans k.irreducible_iff, fun s => PerfectField.separable_iff_squarefree.2 fun f d => ?_⟩
  exact (isUnit_map_iff (algEquivCMulXAddC b 0) _).1 (s.squarefree _ (by rw [← map_mul]; exact (_root_.map_dvd _ d).trans k.dvd))

variable (a) in
structure Roots where
  b : Fin 2 → ℚ_[ℓ]
  pow (i) : b i ^ n * embL i a = 1

namespace Roots
variable (R : Roots a) {γ : Coset D' a}

def mat (γ : Coset D' a) (i : Fin 2) : SL(n, ℚ_[ℓ]) :=
  ⟨R.b i • matL i γ.1.1, by rw [Matrix.det_smul, det_matL, Fintype.card_fin, show baseReducedNorm γ.1.1 = a from congrArg Units.val γ.2, R.pow]⟩

def toSL (γ : Coset D' a) : LocalSL := fun i => flipSL i (R.mat γ i)

theorem ne_zero (i) : R.b i ≠ 0 := fun z => by simpa [z] using R.pow i

theorem toSL_eq {γ'} {u v : Γ} (e : γ'.1 = u * γ.1 * v) : R.toSL γ' = Γ.toSL u * R.toSL γ * Γ.toSL v := funext fun i => by
  refine .trans (congrArg (flipSL i) (Subtype.ext ?_)) ((map_mul _ _ ((atL i).toSL v)).trans (congrArg (· * _) (map_mul _ ((atL i).toSL u) (R.mat γ i))))
  change R.b i • matL i γ'.1.1 = matL i u.1.1 * R.b i • matL i γ.1.1 * matL i v.1.1
  simp [e]

theorem toSL_smul (u : Γ) (γ) : R.toSL (u • γ) = Γ.toSL u * R.toSL γ * (Γ.toSL u)⁻¹ := (R.toSL_eq (v := u⁻¹) (val_smul u γ)).trans (by rw [map_inv])

theorem exists_charpoly (γ i) : ∃ y : SL(n, ℚ_[ℓ]), (R.mat γ i).1.charpoly = y.1.charpoly ∧ (R.toSL γ i = y ∨ R.toSL γ i = y⁻¹) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨⟨(R.mat γ 0).transpose, (Matrix.charpoly_transpose _).symm, .inr (eq_inv_of_mul_eq_one_left (Subtype.ext ?_))⟩, R.toSL γ 1, rfl, .inl rfl⟩
  change (R.mat γ 0).1⁻¹.transpose * (R.mat γ 0).1.transpose = 1
  rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ ((R.mat γ 0).2.symm ▸ isUnit_one), Matrix.transpose_one]

open Cells in
theorem of_irreducible {i} (h : Irreducible (matL i γ.1.1).charpoly) : ∃ h : (fixed (R.toSL γ i)).Finite, ∑ σ ∈ h.toFinset, sign σ = -1 := by
  obtain ⟨y, e, c⟩ := R.exists_charpoly γ i
  replace h : Irreducible y.1.charpoly := e ▸ (charpoly_smul (R.ne_zero i) _).1.2 h
  obtain ⟨A, p, q⟩ := exists_stable h
  rw [show fixed (R.toSL γ i) = fixed y by obtain c | c := c <;> simp only [c, fixed_inv]]
  exact ⟨finite_fixed h, sum_sign p q _⟩

theorem exists_pairing {i} (sep : (matL i γ.1.1).charpoly.Separable) (red : ¬Irreducible (matL i γ.1.1).charpoly) :
    ∃ f, Set.BijOn f (fixedCells 0 (R.toSL γ)) (fixedCells 1 (R.toSL γ)) ∧ ∀ δ, Commute δ (R.toSL γ) → ∀ c ∈ fixedCells 0 (R.toSL γ), f (δ • c) = δ • f c := by
  obtain ⟨y, e, c⟩ := R.exists_charpoly γ i
  have k := charpoly_smul (R.ne_zero i) (matL i γ.1.1)
  obtain ⟨W, w, h⟩ := Cells.exists_proper (x := y) (e ▸ k.2 sep) (e ▸ mt k.1.1 red)
  exact Cells.pairing (i := i) w (by obtain c | c := c <;> simpa only [c, Commute.inv_right_iff] using h)

end Roots
end SteinbergForms.Definite.Wang.Twisted
