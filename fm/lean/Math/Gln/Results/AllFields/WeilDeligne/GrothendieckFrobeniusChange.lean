import Gln.Results.AllFields.LHomomorphisms.ChartLemmas
import Gln.Results.Clauses.EtaleCohomology.SmoothProper.WeightMonodromySummands

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Topology Filter

noncomputable section
namespace SectionsAndComplements.Close.Gq.GrothendieckMonodromyTheorem
open MainClauses.ArithmeticGeometry
open Place (WeilDeligne IsGrothendieck)
open LocalCorrespondence (LF)
open LocalCorrespondence.LF (deg)
open IsNilpotent (exp)

variable {x y : LF}

theorem deg_mul (a b : x.W) : deg (a * b) = deg a + deg b := rfl
theorem deg_zpow (a : x.W) (k : ℤ) : deg (a ^ k) = k * deg a := toAdd_zpow a.1.2 k
theorem deg_pow (a : x.W) (k : ℕ) : deg (a ^ k) = k * deg a := by rw [← zpow_natCast, deg_zpow]

def gal (x : LF) : x.W →* Gal(x.Kb/x.K) := (MonoidHom.fst _ _).comp x.W.subtype

theorem continuous_gal : Continuous (gal x) := continuous_fst.comp continuous_subtype_val

theorem isOpen_ker {A : Type} [Monoid A] (f : x.W →* A) (h : {w | f w = 1} ∈ 𝓝 1) : IsOpen {w | f w = 1} :=
  have : ContinuousMul (Multiplicative ℤ) := ⟨continuous_of_discreteTopology⟩
  have : ContinuousMul x.W := x.W.toSubmonoid.continuousMul
  f.ker.isOpen_of_mem_nhds h

theorem exists_pow {U : Set x.W} (h : U ∈ 𝓝 1) {a : x.W} (d : deg a = 0) : ∃ m : ℕ, 0 < m ∧ a ^ m ∈ U := by
  have := LocalCorrespondence.KrasnerRootRange.charZero x
  obtain ⟨V, hV, sub⟩ := (mem_nhds_subtype ..).1 h
  obtain ⟨L, _, hL⟩ := (krullTopology_mem_nhds_one_iff ..).1 ((Continuous.prodMk_left (1 : Multiplicative ℤ)).continuousAt (x := (1 : Gal(x.Kb/x.K))) hV)
  have := L.fixingSubgroup.quotient_finite_of_isOpen L.fixingSubgroup_isOpen
  obtain ⟨m, pos, -, mem⟩ := L.fixingSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite a.1.1
  have e : (a ^ m).1 = (a.1.1 ^ m, 1) := Prod.ext rfl (show deg (a ^ m) = 0 by rw [deg_pow, d, mul_zero])
  exact ⟨m, pos, sub (show (a ^ m).1 ∈ V from e ▸ hL mem)⟩

theorem extension (e : LocalCorrespondence.Ext x y) : ∃ (i : y.W →* x.W) (f : ℕ), Continuous i ∧ (∀ w' w, e.Im w' w ↔ w = i w') ∧ 0 < f ∧ y.q = x.q ^ f ∧ (∀ w, deg (i w) = f * deg w) ∧
    ∀ a, ∃ m : ℕ, 0 < m ∧ ∃ w, a ^ m = i w := by
  have ex := LocalCorrespondence.Fin0.exAll WeilDeligneDictionary.Fin1.ovFact
  choose i im uq using LocalCorrespondence.exIm ex x y e
  obtain ⟨M, M', le, -, -, -, iff⟩ := ex x y e
  obtain ⟨inf, f, pos, q, d, -⟩ := WeilDeligneTheory.weil.sub _ _ le
  obtain ⟨φ, cont, c⟩ := Place.LocalGaloisReading.exists_hom (K := y.K) (F := x.K) e.b.toRingHom fun s => Place.LocalGaloisReading.conjugate e.b s fun a => by rw [e.comm, s.commutes]
  have d (w) : deg (i w) = f * deg w := by rw [← M.deg, ← M'.deg, (iff _ _).1 (im w), d _ (M'.θ w).2]
  refine ⟨.mk' i fun a b => (uq _ _ fun z => (im a ((i b).1.1 z)).trans (congrArg a.1.1 (im b z))).symm, f, continuous_induced_rng.2 (continuous_prodMk.2
    ⟨(cont.comp continuous_gal).congr fun w => AlgEquiv.ext fun z => e.b.injective ((c _ z).trans (im w z).symm),
      ((continuous_of_discreteTopology (f := (· ^ f))).comp (continuous_snd.comp continuous_subtype_val)).congr fun w => (deg_pow w f).trans (d w).symm⟩),
    fun w' w => ⟨uq w' w, fun h => h ▸ im w'⟩, pos, by rw [← M.q, ← M'.q, q], d, fun a => ?_⟩
  have := M'.pt.fd
  obtain ⟨m, pos, mem⟩ := WeilDeligneTheory.exists_pow_Gal M'.pt.k (M.θ a).val
  obtain ⟨w, h⟩ := Place.GrothendieckMonodromyTheorem.lift M' (inf.ge ⟨pow_mem (M.θ a).2 m, mem⟩)
  exact ⟨m, pos, w, uq _ _ ((iff _ _).2 (by rw [h, map_pow, Subgroup.coe_pow]))⟩

theorem mem_iff (e : LocalCorrespondence.Ext x y) (ℓ : ℕ) : (ℓ : 𝓞 y.F) ∈ y.v.asIdeal ↔ (ℓ : 𝓞 x.F) ∈ x.v.asIdeal := by
  have mem (x : LF) : ‖(ℓ : x.K)‖ < 1 ↔ (ℓ : 𝓞 x.F) ∈ x.v.asIdeal := by simpa only [map_natCast] using FinitePlace.norm_lt_one_iff_mem x.F x.v (ℓ : 𝓞 x.F)
  have : Algebra.IsIntegral x.K x.K := ⟨fun a => isIntegral_algebraMap (x := a)⟩
  rw [← mem, ← mem, ← Place.LocalGaloisReading.norm_lt_one_iff (K := x.K) e.f e.cont, map_natCast]

variable {ℓ r : ℕ} [Fact ℓ.Prime]

def Tame (t : x.W → PadicAlgCl ℓ) : Prop := (∀ a b, deg a = 0 → deg b = 0 → t (a * b) = t a + t b) ∧ ContinuousOn t {a | deg a = 0} ∧ ∃ a, deg a = 0 ∧ t a ≠ 0

theorem Tame.ne_pow {t : x.W → PadicAlgCl ℓ} (h : Tame t) {a} (d : deg a = 0) (ne : t a ≠ 0) {m : ℕ} (pos : 0 < m) : t (a ^ m) ≠ 0 := by
  have pow (j : ℕ) : t (a ^ (j + 1)) = ((j + 1 : ℕ) : PadicAlgCl ℓ) * t a := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [_root_.pow_succ, h.1 _ _ (by rw [deg_pow, d, mul_zero]) d, ih]
      push_cast
      ring
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact pow j ▸ mul_ne_zero (Nat.cast_ne_zero.2 j.succ_ne_zero) ne

def unit {A : Type} [Ring A] [Algebra ℚ A] {N : A} (h : IsNilpotent N) : Aˣ := ⟨exp N, exp (-N), h.exp_mul_exp_neg_self, h.exp_neg_mul_exp_self⟩

theorem exists_conj {E : Type} [Field E] (D : WeilDeligne x E r) (X : GL (Fin r) E) : ∃ V : WeilDeligne x E r, V.N * X.val = X.val * D.N ∧ ∀ w, V.ρ w * X.val = X.val * D.ρ w := by
  refine ⟨⟨⟨⟨fun w => X.val * D.ρ w * X⁻¹.val, by simp only [map_one, mul_one, Units.mul_inv]⟩, fun a b => by simp only [map_mul, mul_assoc, Units.inv_mul_cancel_left]⟩,
    X.val * D.N * X⁻¹.val, ?_, D.nil.imp fun k h => by rw [Units.conj_pow, h, mul_zero, zero_mul], fun w => ?_⟩, Units.inv_mul_cancel_right .., fun _ => Units.inv_mul_cancel_right ..⟩
  · convert D.smooth using 3 with w
    exact (Units.mul_inv_eq_iff_eq_mul _).trans (by rw [one_mul, ← X.mul_right_inj (c := 1), mul_one])
  · show X.val * D.ρ w * X⁻¹.val * _ = _ • (_ * (X.val * D.ρ w * X⁻¹.val))
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc (D.ρ w), D.rel, smul_mul_assoc, mul_smul_comm, mul_assoc]

theorem criterion {R : Gal(x.Kb/x.K) →* GL (Fin r) (PadicAlgCl ℓ)} (D : WeilDeligne x (PadicAlgCl ℓ) r) {Z : GL (Fin r) (PadicAlgCl ℓ)} {T : x.W → PadicAlgCl ℓ} (tame : Tame T)
    (h : ∀ w, (R w.1.1).val * Z.val = Z.val * (D.ρ w * exp (T w • D.N))) {Φ : x.W} (d : deg Φ = -1) : ∃ V, IsGrothendieck R V ∧ IsoTo V D.ρ D.N := by
  have q1 : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  have q0 : (x.q : PadicAlgCl ℓ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q1 : (x.q : PadicAlgCl ℓ) - 1 ≠ 0 := sub_ne_zero.2 (Nat.cast_ne_one.2 q1.ne')
  let c := T Φ / (x.q - 1)
  have add (a b : PadicAlgCl ℓ) : exp (a • D.N) * exp (b • D.N) = exp ((a + b) • D.N) := by
    rw [add_smul, IsNilpotent.exp_add_of_commute (((Commute.refl _).smul_left a).smul_right b) (D.nil.smul a) (D.nil.smul b)]
  have semi (w a) : D.ρ w * exp (a • D.N) = exp ((a * (x.q : PadicAlgCl ℓ) ^ deg w) • D.N) * D.ρ w :=
    WeilDeligneTheory.exp_semi (by rw [mul_smul_comm, D.rel, smul_smul, smul_mul_assoc]) (D.nil.smul _) (D.nil.smul _)
  obtain ⟨V, vN, vρ⟩ := exists_conj D (Z * unit (D.nil.smul c))
  have key (w a) (e : (T w + c - a) * (x.q : PadicAlgCl ℓ) ^ deg w = c) : (R w.1.1).val = V.ρ w * exp (a • V.N) := by
    rw [← (Z * unit (D.nil.smul c)).mul_left_inj, mul_assoc, ← WeilDeligneTheory.exp_semi (M := a • D.N) (by rw [mul_smul_comm, smul_mul_assoc, vN]) (D.nil.smul _) (V.nil.smul _),
      ← mul_assoc, vρ, Units.val_mul, ← mul_assoc, h]
    show _ * exp (c • D.N) = _ * exp (c • D.N) * _ * _
    rw [mul_assoc, mul_assoc, add, ← sub_add_cancel (T w + c) a, ← add, ← mul_assoc (D.ρ w), semi, e, mul_assoc, mul_assoc, mul_assoc]
  have one : Φ ∈ ((Units.coeHom _).comp (R.comp (gal x))).eqLocus V.ρ := (key Φ 0 (by rw [d]; simp only [c]; field_simp; ring)).trans (by rw [zero_smul, IsNilpotent.exp_zero, mul_one])
  refine ⟨V, ⟨Φ, T, d, tame.1, tame.2.1, tame.2.2, fun a s z => ?_⟩, _, vN, vρ⟩
  rw [map_mul, mul_assoc, ← key s _ (by rw [z, zpow_zero]; ring), ← zpow_mem one a]
  exact congrArg Units.val (R.map_mul _ _)

end SectionsAndComplements.Close.Gq.GrothendieckMonodromyTheorem
