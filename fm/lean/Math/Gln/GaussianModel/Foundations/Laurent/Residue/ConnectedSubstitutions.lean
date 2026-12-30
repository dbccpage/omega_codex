import Gln.GaussianModel.Foundations.Laurent.Residue.Basic
import Gln.GaussianModel.Foundations.Laurent.ClassicalSeries.PowerSeries

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label Ser

variable {F : Type} [OpField F] {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] {Y : Cover (Ser F) G} {H : Subgroup G}
  {s : Scalar (Ser F)} {n p : ℕ}

theorem Ser.exists_pow_of_ord [IsSepClosed (Scalar F)] (z : (n : Scalar F) ≠ 0) (o : ord s = n) : ∃ w, ord w = 1 ∧ w ^ n = s := by
  have y : n ≠ 0 := by rintro rfl; simp at z
  suffices ∃ w, w ^ n = s from this.imp fun w e => ⟨by simpa [← e, y] using o, e⟩
  have : NeZero (n : Scalar F) := ⟨z⟩
  have k : PowerSeries.constantCoeff (scalarEquiv s).powerSeriesPart ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff]
    simpa using ne_zero_of_ord (s := s) (by omega)
  obtain ⟨c, e⟩ := IsSepClosed.exists_pow_nat_eq (PowerSeries.constantCoeff (scalarEquiv s).powerSeriesPart) n
  obtain ⟨g, e⟩ := Power.exists_pow_eq z (ne_zero_pow y (e ▸ k)) e
  refine ⟨t F * ofScalar (g : LaurentSeries (Scalar F)), ?_⟩
  rw [mul_pow, ← map_pow, ← map_pow, e, ← zpow_natCast, t_zpow, ← map_mul, ← o, ord, LaurentSeries.single_order_mul_powerSeriesPart, ofScalar_scalarEquiv]

namespace Cover

theorem Meromorphic.reduces_frobenius (m : Y.Meromorphic) [CharP (Scalar F) p] (z : p ≠ 0) (h : (Y.image (Ser.expand p)).Reduces H) : Y.Reduces H := by
  obtain ⟨c, s, h⟩ := h
  obtain ⟨D, q⟩ := m.expand p
  have ser (a B) : s a B ∈ Ser.series F := Val.series (h.poles q a B)
  suffices ∀ a, (s a).In (range (Ser.expand p)) from
    let ⟨r, e⟩ := exists_preimageOn _ this; ⟨c, r, (isSection_image _).1 (e ▸ h)⟩
  refine fun a B => exists_expand_eq z (ser a B) fun k d => ?_
  obtain ⟨b, ba⟩ := Frame.exists_fresh a
  have : Fact p.Prime := ⟨CharP.char_prime_of_ne_zero (Scalar F) z⟩
  have e := Y.transport_subst (ord_t_pow_pos z) (ord_t_pow_pos z) (by simp [mul_pow, add_pow_char])
  obtain ⟨X, e⟩ : (s a).image taylor B ∈ (Ser.expand p).toRingHom.range.toAddSubgroup := by
    rw [← (h.between deforms_taylor deforms_C ba.symm).eq, show (Y.image (Ser.expand p)).between taylor C = _ from e]
    exact in_act (Ser.expand p).isometry.isClosedEmbedding.isClosed_range
      (fun A B => (Ser.expand p).toRingHom.range.mul_mem ⟨_, rfl⟩ ⟨_, expand_C⟩) B
  have e : Ser.expand p X = taylor (s a B) := e
  have w := coeff_one_taylor (i := k) (ser a B)
  rw [← e, coeff_expand z (expand_mem_series_iff.1 (e ▸ Val.series (deforms_taylor.val _))), ite_eq_right (mod_cast this.1.not_dvd_one), map_zero,
    ← Int.cast_smul_eq_zsmul (Scalar F), eq_comm, smul_eq_zero, CharP.intCast_eq_zero_iff _ p] at w
  exact w.resolve_left d

theorem Meromorphic.hasGroup_frobenius (m : Y.Meromorphic) [CharP (Scalar F) p] (z : p ≠ 0) : (Y.image (Ser.expand p)).HasGroup H ↔ Y.HasGroup H :=
  hasGroup_image_iff fun _ => m.reduces_frobenius z

theorem Meromorphic.connected_expand (m : Y.Meromorphic) (h : ∀ n : ℕ, (n : Scalar F) ≠ 0 → (Y.image (Ser.expand n)).Connected) (z : n ≠ 0) :
    (Y.image (Ser.expand n)).Connected := by
  induction n using Nat.strong_induction_on with | _ n ih
  by_cases e : (n : Scalar F) = 0; swap; · exact h n e
  obtain ⟨k, rfl⟩ := ringChar.dvd e
  have ⟨x, y⟩ := mul_ne_zero_iff.1 z
  have := CharP.ringChar_ne_one (R := Scalar F)
  rw [← expand_comp_expand x y, ← image_image]
  exact ((m.expand k).hasGroup_frobenius x).2 (ih k (lt_mul_left (by omega) (by omega)) y)

theorem Meromorphic.stronglyConnected_of (m : Y.Meromorphic)
    (h : ∀ {F' : Type} [OpField F'] (φ : F →ₒ F') (n : ℕ), (n : Scalar F) ≠ 0 → ((Y.image (Ser.expand n)).image (Ser.map φ)).Connected) :
    Y.StronglyConnected := by
  refine ⟨m, fun φ n z => ?_⟩
  simp only [map_expand] at h ⊢
  exact (m.map φ).connected_expand (fun n z => h φ n fun e => z (by simpa using congrArg φ.scalar e)) z

namespace StronglyConnected
variable (h : Y.StronglyConnected)
include h

theorem connected_subst (o : ord s = n) (z : (n : Scalar F) ≠ 0) : (Y.image (subst s)).Connected := by
  have y : n ≠ 0 := by rintro rfl; simp at z
  let φ := AlgClosure.emb F
  obtain ⟨w, o, e⟩ := exists_pow_of_ord (s := (Ser.map φ).scalar s) (n := n) (by simpa using (map_ne_zero φ.scalar).2 z) (by simpa)
  refine .of_image (φ := Ser.map φ) ?_
  rw [map_subst, ← e, ← subst_comp_expand (by omega) y, ← image_image]
  exact ((h.map φ).connected_expand y).image (subst_surjective o)

protected theorem subst (o : ord s = n) (z : (n : Scalar F) ≠ 0) : (Y.image (subst s)).StronglyConnected := by
  refine (h.meromorphic.subst s).stronglyConnected_of fun φ m y => ?_
  have pos {n : ℕ} (z : (n : Scalar F) ≠ 0) : n ≠ 0 := by rintro rfl; simp at z
  rw [Y.image_image, expand, subst_comp_subst (ord_t_pow_pos (pos y)) (by have := pos z; omega), map_subst]
  exact (h.map φ).connected_subst (n := m * n) (by simp [ord_subst (ord_t_pow_pos (pos y)), o]) (by simpa using (map_ne_zero φ.scalar).2 (mul_ne_zero y z))

theorem monomial {c : Scalar F} (y : c ≠ 0) (z : n ≠ 0) : (Y.image (subst (C.scalar c * t F ^ n))).StronglyConnected := by
  have := (h.subst (s := C.scalar c * t F) (n := 1) (by simp [y]) (by simp)).expand z
  rwa [image_image, expand, subst_comp_subst (ord_t_pow_pos z) (by simp [y]), map_mul, subst_C_scalar, subst_t (ord_t_pow_pos z)] at this

end StronglyConnected
end Cover
end GaussianFoundations.Laurent
