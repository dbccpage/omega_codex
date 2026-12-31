import Gln.Reciprocity.LocalLanglands.Archimedean.GammaEpsilonQuotient
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Statement

set_option autoImplicit false

open Complex FontaineMazurTheory.Automorphy.CMFields LocalLanglandsTheory.Arch

namespace MainClauses.ArithmeticGeometry.Factor

theorem pair (h z : ℂ) : (({h + 0, h + 1 + 0} : Multiset ℂ).map fun x => Gammaℝ (z + x)).prod = Gammaℂ (z + h) := by
  simp [← Gammaℝ_mul_Gammaℝ_add_one, add_assoc]

structure IsReal (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (K : Multiset ℤ) (p m : ℕ) : Prop where
  gamma : ∀ z, (φ.map fun a => ((shR a).map fun x => Gammaℝ (z + x)).prod).prod =
    Gammaℝ z ^ p * Gammaℝ (z + 1) ^ m * ((K.filter (0 < ·)).map fun k : ℤ => Gammaℂ (z + k / 2)).prod
  eps : (φ.map fun a => WeilDeligneTheory.realEpsilon a.1 0).prod = I ^ m * ((K.filter (0 < ·)).map fun k : ℤ => I ^ (k + 1)).prod
  trace : (φ.map traceOfJ).sum = p - m
  middle : p + m = K.countP (· = 0)
  card : p + m + 2 * (K.filter (0 < ·)).card = K.card

theorem IsReal.add {φ φ' K K' p p' m m'} (h : IsReal φ K p m) (k : IsReal φ' K' p' m') : IsReal (φ + φ') (K + K') (p + p') (m + m') where
  gamma z := by simp only [Multiset.map_add, Multiset.prod_add, Multiset.filter_add, h.gamma, k.gamma]; ring
  eps := by simp only [Multiset.map_add, Multiset.prod_add, Multiset.filter_add, h.eps, k.eps]; ring
  trace := by simp only [Multiset.map_add, Multiset.sum_add, h.trace, k.trace]; push_cast; ring
  middle := by rw [Multiset.countP_add, ← h.middle, ← k.middle]; ring
  card := by rw [Multiset.filter_add, Multiset.card_add, Multiset.card_add, ← h.card, ← k.card]; ring

theorem isReal_one (a : SymmetricPowerDeduction.RI × ℝ) (zero : ∀ x ∈ AutomorphicRepresentationsGL.restrictRealParameterToComplex {a}, x.2 = 0) : ∃ p m, IsReal {a} ((AutomorphicRepresentationsGL.restrictRealParameterToComplex {a}).map (·.1)) p m := by
  rcases a with ⟨⟨b, t⟩ | ⟨k, t⟩, x⟩
  · have z : (x : ℂ) + t * I = 0 := zero (0, _) (by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex])
    have e : (AutomorphicRepresentationsGL.restrictRealParameterToComplex {(.inl (b, t), x)}).map (·.1) = {0} := by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
    have f : ({0} : Multiset ℤ).filter (0 < ·) = 0 := by decide
    have g : ({0} : Multiset ℤ).countP (· = 0) = 1 := by decide
    rw [e]
    cases b
    · exact ⟨1, 0, fun s => by simp [shR, z, f], by simp [WeilDeligneTheory.realEpsilon, f], by simp [traceOfJ], g.symm, by simp [f]⟩
    · exact ⟨0, 1, fun s => by simp [shR, z, f], by simp [WeilDeligneTheory.realEpsilon, f], by simp [traceOfJ], g.symm, by simp [f]⟩
  · have z : (x : ℂ) + t * I = 0 := zero (((k : ℕ) : ℤ), _) (by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex])
    have pos : (0 : ℤ) < (k : ℕ) := by exact_mod_cast k.pos
    have e : (AutomorphicRepresentationsGL.restrictRealParameterToComplex {(.inr (k, t), x)}).map (·.1) = ((k : ℕ) : ℤ) ::ₘ (-((k : ℕ) : ℤ)) ::ₘ 0 := by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]
    have f : (((k : ℕ) : ℤ) ::ₘ (-((k : ℕ) : ℤ)) ::ₘ 0).filter (0 < ·) = {((k : ℕ) : ℤ)} := by
      rw [Multiset.filter_cons_of_pos _ pos, Multiset.filter_cons_of_neg _ (by omega)]; rfl
    rw [e]
    refine ⟨0, 0, fun s => ?_, ?_, by simp [traceOfJ], ?_, by rw [f]; rfl⟩
    · rw [f]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, shR, Sum.elim_inr, z, pair, pow_zero, one_mul, Int.cast_natCast]
    · rw [f]
      simp only [Multiset.map_singleton, Multiset.prod_singleton, WeilDeligneTheory.realEpsilon, pow_zero, one_mul]
      exact_mod_cast rfl
    · rw [Multiset.countP_cons_of_neg _ (by omega), Multiset.countP_cons_of_neg _ (by omega)]; rfl

theorem exists_isReal (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (zero : ∀ x ∈ AutomorphicRepresentationsGL.restrictRealParameterToComplex φ, x.2 = 0) : ∃ p m, IsReal φ ((AutomorphicRepresentationsGL.restrictRealParameterToComplex φ).map (·.1)) p m := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex], by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex], by simp, by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex], by simp [AutomorphicRepresentationsGL.restrictRealParameterToComplex]⟩
  | cons a φ ih =>
    have e : AutomorphicRepresentationsGL.restrictRealParameterToComplex (a ::ₘ φ) = AutomorphicRepresentationsGL.restrictRealParameterToComplex {a} + AutomorphicRepresentationsGL.restrictRealParameterToComplex φ := by
      rw [← Multiset.singleton_add]; exact Multiset.add_bind ..
    rw [e] at zero
    obtain ⟨p, m, h⟩ := isReal_one a fun x hx => zero x (Multiset.mem_add.2 (.inl hx))
    obtain ⟨p', m', k⟩ := ih fun x hx => zero x (Multiset.mem_add.2 (.inr hx))
    rw [e, Multiset.map_add, ← Multiset.singleton_add]
    exact ⟨_, _, h.add k⟩

theorem real {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {h : Multiset ℤ} {w : ℤ} (res : AutomorphicRepresentationsGL.restrictRealParameterToComplex φ = h.map fun a => (w - 2 * a, (0 : ℂ))) : ∃ p m : ℕ,
    (∀ z, (φ.map fun a => ((shR a).map fun x => Gammaℝ (z + x)).prod).prod = Gammaℝ (z + w / 2 - w / 2) ^ p * Gammaℝ (z + w / 2 - w / 2 + 1) ^ m *
      ((h.filter (2 * · < w)).map fun a : ℤ => Gammaℂ (z + w / 2 - a)).prod) ∧
    (φ.map fun a => WeilDeligneTheory.realEpsilon a.1 0).prod = I ^ m * ((h.filter (2 * · < w)).map fun a : ℤ => I ^ (w - 2 * a + 1)).prod ∧
    (φ.map traceOfJ).sum = p - m ∧ p + m = h.countP (2 * · = w) ∧ p + m + 2 * (h.filter (2 * · < w)).card = h.card := by
  obtain ⟨p, m, k⟩ := exists_isReal φ fun x hx => by
    rw [res] at hx
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hx
    rfl
  have e : (AutomorphicRepresentationsGL.restrictRealParameterToComplex φ).map (·.1) = h.map fun a => w - 2 * a := by rw [res, Multiset.map_map]; rfl
  have f : (h.map fun a => w - 2 * a).filter (0 < ·) = (h.filter (2 * · < w)).map fun a => w - 2 * a := by
    rw [Multiset.filter_map]
    exact congrArg _ (Multiset.filter_congr fun a _ => by simp)
  rw [e] at k
  refine ⟨p, m, fun z => ?_, ?_, k.trace, ?_, ?_⟩
  · rw [k.gamma, f, Multiset.map_map, add_sub_cancel_right]
    refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun a _ => congrArg Gammaℂ ?_))
    push_cast
    ring
  · rw [k.eps, f, Multiset.map_map]; rfl
  · rw [k.middle, Multiset.countP_map, Multiset.countP_eq_card_filter]
    exact congrArg _ (Multiset.filter_congr fun a _ => by omega)
  · have := k.card
    rwa [f, Multiset.card_map, Multiset.card_map] at this

theorem complex (h : Multiset ℤ) (w : ℤ) :
    (∀ z, ((h.map fun a => (w - 2 * a, (0 : ℂ))).map fun a => ((shC a).map fun x => Gammaℝ (z + x)).prod).prod =
      (h.map fun a : ℤ => Gammaℂ (z + w / 2 - (min a (w - a) : ℤ))).prod) ∧
    ((h.map fun a => (w - 2 * a, (0 : ℂ))).map fun a => I ^ a.1.natAbs).prod = (h.map fun a : ℤ => I ^ |w - 2 * a|).prod := by
  refine ⟨fun z => ?_, ?_⟩ <;> rw [Multiset.map_map] <;> refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  · refine (pair _ z).trans (congrArg Gammaℂ ?_)
    have : (((w - 2 * a).natAbs : ℤ) : ℂ) = ((w - 2 * min a (w - a) : ℤ) : ℂ) := congrArg _ (by omega)
    rw [Int.cast_natCast, Int.cast_sub, Int.cast_mul, Int.cast_ofNat] at this
    simp only [this]
    ring
  · exact (zpow_natCast _ _).symm.trans (congrArg _ (Int.natCast_natAbs _))

end MainClauses.ArithmeticGeometry.Factor
