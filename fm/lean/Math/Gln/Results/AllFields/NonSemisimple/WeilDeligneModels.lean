import Gln.Results.AllFields.NonSemisimple.IwahoriFixedVectors
import Gln.Results.AllFields.NonSemisimple.ModelsLinearAlgebra

set_option autoImplicit false

open Polynomial Matrix

namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (LF Mat)
open LocalCorrespondence.LF (deg nrm)
open MainClauses.ArithmeticGeometry.Place

namespace Models
variable {x : LF} {n : ℕ} {U V : LocalCorrespondence.WD x n} {E : IntermediateField ℚ ℂ}

theorem rel (U : LocalCorrespondence.WD x n) (w) : U.ρ w * U.N = (x.q : ℂ) ^ deg w • (U.N * U.ρ w) := by rw [U.rel, nrm, mul_one, Complex.cpow_intCast]

theorem rel_pow (U : LocalCorrespondence.WD x n) (w) (j : ℕ) : U.ρ w * U.N ^ j = nrm 1 w ^ j • (U.N ^ j * U.ρ w) := by
  induction j with
  | zero => simp
  | succ j h => rw [pow_succ, ← mul_assoc, h, smul_mul_assoc, mul_assoc, U.rel, mul_smul_comm, smul_smul, pow_succ, mul_assoc]

theorem smooth_comp {A B : Type} [Monoid A] [Monoid B] (f : A →* B) {ρ : x.W →* A} : IsOpen {w | ρ w = 1} → IsOpen {w | f.comp ρ w = 1} :=
  Subgroup.isOpen_mono (H₁ := ρ.ker) (H₂ := (f.comp ρ).ker) fun _ h => (congrArg f h).trans f.map_one

theorem split {G : Type} [Group G] (a w : G) (d : ℤ) : w = a⁻¹ ^ d * (a ^ d * w) := by rw [_root_.inv_zpow, inv_mul_cancel_left]

theorem zpow_mem {G A : Type} [Group G] [Ring A] {ρ : G →* A} {S : Subring A} {a : G} (h : ρ a ∈ S) (h' : ρ a⁻¹ ∈ S) (d : ℤ) : ρ (a ^ d) ∈ S := by
  obtain ⟨k, rfl | rfl⟩ := d.eq_nat_or_neg
  · rw [zpow_natCast, map_pow]
    exact pow_mem h k
  · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow, map_pow]
    exact pow_mem h' k

theorem tr_pow (t : ∀ w, U.tr w ∈ E) (w) (k : ℕ) : (U.ρ w ^ k).trace ∈ E := by
  rw [← map_pow]
  exact t _

theorem frobenius (x : LF) : ∃ φ : x.W, ∀ w, ∃ s, deg s = 0 ∧ w = φ ^ deg w * s := by
  obtain ⟨Φ, d⟩ : ∃ Φ : x.W, deg Φ = -1 := (MainClauses.ArithmeticGeometry.Place.result.1 x.F).1 x.v
  refine ⟨Φ⁻¹, fun w => ⟨Φ ^ deg w * w, ?_, split ..⟩⟩
  change deg w • deg Φ + deg w = 0
  simp [d]

theorem generated (U : LocalCorrespondence.WD x n) : ∃ T : Set x.W, T.Finite ∧ ∀ S : Subring ℂ, (∀ w ∈ T, ∀ i j, U.ρ w i j ∈ S) → ∀ w i j, U.ρ w i j ∈ S := by
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  obtain ⟨O, o, e⟩ := isOpen_induced_iff.1 U.smooth
  have e (w : x.W) : w.1 ∈ O ↔ U.ρ w = 1 := Set.ext_iff.1 e w
  obtain ⟨L, _, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 ((o.preimage (Continuous.prodMk_left 1)).mem_nhds ((e 1).2 U.ρ.map_one))
  have := L.fixingSubgroup.quotient_finite_of_isOpen L.fixingSubgroup_isOpen
  let c (s : {s : x.W // deg s = 0}) : _ ⧸ L.fixingSubgroup := s.1.1.1
  have : Nonempty {s : x.W // deg s = 0} := ⟨1, rfl⟩
  obtain ⟨φ, h⟩ := frobenius x
  refine ⟨{φ, φ⁻¹} ∪ Set.range fun a => (Function.invFun c a).1, (Set.toFinite _).union (Set.finite_range _), fun S m w => ?_⟩
  change ∀ w ∈ _, U.ρ w ∈ S.matrix at m
  change U.ρ w ∈ S.matrix
  obtain ⟨s, d, h⟩ := h w
  rw [h, map_mul]
  refine mul_mem (zpow_mem (m _ (.inl (.inl rfl))) (m _ (.inl (.inr rfl))) _) ?_
  let t := Function.invFun c (c ⟨s, d⟩)
  have i : (t.1⁻¹ * s).1 = (t.1.1.1⁻¹ * s.1.1, 1) := Prod.ext rfl (inv_mul_eq_one.2 (t.2.trans d.symm))
  rw [← mul_inv_cancel_left t.1 s, map_mul, (e (t.1⁻¹ * s)).1 (i ▸ le (QuotientGroup.eq.1 (Function.invFun_eq (f := c) ⟨_, rfl⟩))), mul_one]
  exact m _ (.inr ⟨_, rfl⟩)

theorem descend {A : Type} [CommRing A] [Algebra ℚ A] {f : A →ₐ[ℚ] ℂ} (inj : Function.Injective f) (h : ∀ w i j, U.ρ w i j ∈ Set.range f) (h' : ∀ i j, U.N i j ∈ Set.range f) :
    ∃ (ρ : x.W →* Matrix (Fin n) (Fin n) A) (N : _), (∀ w, f.mapMatrix (ρ w) = U.ρ w) ∧ f.mapMatrix N = U.N ∧ IsOpen {w | ρ w = 1} ∧ IsNilpotent N ∧
      ∀ w, ρ w * N = (x.q : ℚ) ^ deg w • (N * ρ w) := by
  choose ρ h using h
  choose N h' using h'
  have inj : Function.Injective (f.mapMatrix (m := Fin n)) := map_injective inj
  have h (w) : f.mapMatrix (of (ρ w)) = U.ρ w := Matrix.ext (h w)
  have h' : f.mapMatrix (of N) = U.N := Matrix.ext h'
  refine ⟨⟨⟨fun w => of (ρ w), inj (by rw [h, map_one, map_one])⟩, fun a b => inj (by rw [map_mul, h, h, h, map_mul])⟩, of N, h, h', ?_,
    (IsNilpotent.map_iff inj).1 (h' ▸ U.nil), fun w => inj ?_⟩
  · exact (Set.ext fun w => ⟨fun e => inj (((h w).trans e).trans (map_one _).symm), fun e => (h w).symm.trans ((congrArg _ e).trans (map_one _))⟩ :
      {w | U.ρ w = 1} = {w | of (ρ w) = 1}) ▸ U.smooth
  · change f.mapMatrix (of (ρ w) * _) = f.mapMatrix (_ • (_ * of (ρ w)))
    rw [map_smul, map_mul, map_mul, h, h', rel, ← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_zpow, Rat.cast_natCast]

theorem hasModel (h : ∀ w i j, V.ρ w i j ∈ E) (h' : ∀ i j, V.N i j ∈ E) : V.Iso U → HasModel E U := fun ⟨X, a, b⟩ => by
  obtain ⟨ρ, N, e, e', o, nil, rel⟩ := descend (U := V) (f := E.val) Subtype.val_injective (fun w i j => ⟨⟨_, h w i j⟩, rfl⟩) fun i j => ⟨⟨_, h' i j⟩, rfl⟩
  refine ⟨⟨ρ, N, o, nil, fun w => by rw [rel, ← Rat.cast_smul_eq_qsmul E, Rat.cast_zpow, Rat.cast_natCast]⟩, X, e' ▸ a, fun w => ?_⟩
  rw [_root_.one_zpow, Units.val_one, mul_one, b, ← e]
  rfl

theorem mono {L : IntermediateField ℚ ℂ} (le : E ≤ L) : HasModel E U → HasModel L U := fun ⟨V, h⟩ => by
  let f := (IntermediateField.inclusion le).mapMatrix (m := Fin n)
  refine ⟨⟨f.toRingHom.toMonoidHom.comp V.ρ, f V.N, smooth_comp _ V.smooth, V.nil.map f, fun w => ?_⟩, h⟩
  change f _ * f _ = _ • (f _ * f (V.ρ w))
  rw [← map_mul, ← map_mul, V.rel, ← Rat.cast_natCast, ← Rat.cast_natCast (α := L), ← Rat.cast_zpow, ← Rat.cast_zpow, Rat.cast_smul_eq_qsmul, Rat.cast_smul_eq_qsmul, map_smul]

theorem unramified (t : ∀ w, U.tr w ∈ E) (u : U.Unr) : HasModel E U := by
  obtain ⟨φ, h⟩ := frobenius x
  obtain ⟨S, e, s⟩ := exists_semisimple (tr_pow t φ)
  let f := (algebraMap E ℂ).mapMatrix (m := Fin n)
  obtain ⟨S, rfl⟩ : IsUnit S := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 (U.ρ.toHomUnits φ).isUnit).ne_zero (by
    rw [MonoidHom.coe_toHomUnits, det_eq_sign_charpoly_coeff, ← e, ← det_eq_sign_charpoly_coeff, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have z := trace_zpow (a := Units.map f.toMonoidHom S) (b := U.ρ.toHomUnits φ) e
  let r := (Units.coeHom _).comp (zpowersHom _ (Units.map f.toMonoidHom S))
  let V : LocalCorrespondence.WD x n := ⟨r.comp ((MonoidHom.snd _ _).comp x.W.subtype), 0, (isOpen_discrete {d | r d = 1}).preimage (continuous_snd.comp continuous_subtype_val), .zero,
    fun _ => by rw [mul_zero, zero_mul, smul_zero], fun w => by
      obtain ⟨p, e⟩ := (z (deg w)).1
      have := s.aeval (p.map (algebraMap ℂ ℂ))
      rw [aeval_lin] at this
      exact (congrArg (fun M : Mat n => Module.End.IsSemisimple M.mulVecLin) e).mpr this⟩
  have v (w) : V.ρ w = (Units.map f.toMonoidHom S ^ deg w).val := rfl
  have i := (st_inertia st_flat x).2.1 n
  refine hasModel (V := V) (fun w a b => ?_) (fun _ _ => E.zero_mem) (iso_of_unr ⟨rfl, (i V).1.2 fun s d => by rw [v, d, zpow_zero, Units.val_one]⟩ u (funext fun w => ?_))
  · rw [v, ← map_zpow]
    exact ((S ^ deg w).val a b).2
  obtain ⟨s, d, h⟩ := h w
  rw [LocalCorrespondence.WD.tr, v, (z _).2, ← map_zpow, MonoidHom.coe_toHomUnits, congrArg U.tr h, LocalCorrespondence.WD.tr, map_mul, (i U).1.1 u.2 s d, mul_one]

theorem entries {ι : Type} {T : Set ι} (fin : T.Finite) (M : ι → Mat n) : {z | ∃ w ∈ T, ∃ i j, M w i j = z}.Finite :=
  ((fin.prod (Set.finite_univ (α := Fin n × Fin n))).image fun a => M a.1 a.2.1 a.2.2).subset fun _ ⟨w, m, i, j, e⟩ => ⟨(w, i, j), ⟨m, trivial⟩, e⟩

theorem algebraic (order : St_order) (cut : St_cut) [FiniteDimensional ℚ E] (t : ∀ w, U.tr w ∈ E) :
    ∃ V : LocalCorrespondence.WD x n, (∀ w i j, IsIntegral ℚ (V.ρ w i j)) ∧ (∀ i j, IsIntegral ℚ (V.N i j)) ∧ V.Iso U := by
  obtain ⟨T, fin, gen⟩ := generated U
  obtain ⟨k, hk⟩ := U.nil
  choose G g using fun j => exists_inverse (U.N ^ j)
  obtain ⟨A, s, le, hs⟩ := exists_point ((entries fin U.ρ).union ((entries (Set.finite_singleton U.N) id).union (entries (Set.finite_lt_nat k) G)))
  obtain ⟨ρ, N, e, e', o, nil, rel⟩ := descend (U := U) (f := A.val) Subtype.val_injective
    (fun w i j => ⟨⟨_, gen A.toSubring (fun w m i j => le (.inl ⟨w, m, i, j, rfl⟩)) w i j⟩, rfl⟩) fun i j => ⟨⟨_, le (.inr (.inl ⟨_, rfl, i, j, rfl⟩))⟩, rfl⟩
  have inj : Function.Injective (A.val.mapMatrix (m := Fin n)) := map_injective Subtype.val_injective
  have g (j : ℕ) : ∃ G, N ^ j * G * N ^ j = N ^ j := by
    rcases lt_or_ge j k with lt | ge
    · refine ⟨of fun a b => ⟨G j a b, le (.inr (.inr ⟨j, lt, a, b, rfl⟩))⟩, inj ?_⟩
      rw [map_mul, map_mul, map_pow, e']
      exact g j
    · exact ⟨0, inj (by rw [map_mul, map_pow, e', pow_eq_zero_of_le ge hk, mul_zero])⟩
  choose r sep z using fun w => exists_separable (tr_pow t w) (U.ss w)
  let f := s.mapMatrix (m := Fin n)
  let V : LocalCorrespondence.WD x n := ⟨f.toRingHom.toMonoidHom.comp ρ, f N, smooth_comp _ o, nil.map f, fun w => by
      change f _ * f _ = _ • (f _ * f (ρ w))
      rw [← map_mul, ← map_mul, rel, map_smul, ← Rat.cast_smul_eq_qsmul ℂ, Rat.cast_zpow, Rat.cast_natCast, nrm, mul_one, Complex.cpow_intCast],
    fun w => isSemisimple (M := f (ρ w)) (sep w) (by
      rw [aeval_algHom_apply, (map_eq_zero_iff _ inj).1 ((aeval_algHom_apply _ _ _).symm.trans (e w ▸ z w)), map_zero])⟩
  have tr (j : ℕ) (w) : WeilDeligneTheory.trOn (V.ρ w) (LinearMap.range (V.N ^ j).mulVecLin) = WeilDeligneTheory.trOn (U.ρ w) (LinearMap.range (U.N ^ j).mulVecLin) := by
    obtain ⟨G, g⟩ := g j
    have key (f : A →ₐ[ℚ] ℂ) (W : LocalCorrespondence.WD x n) (e : f.mapMatrix (ρ w) = W.ρ w) (e' : f.mapMatrix N = W.N) :
        WeilDeligneTheory.trOn (W.ρ w) (LinearMap.range (W.N ^ j).mulVecLin) = f (ρ w * N ^ j * G).trace := by
      rw [trOn_range (G := f.mapMatrix G) (by rw [← e', ← map_pow, ← map_mul, ← map_mul, g]) (rel_pow W w j), ← e, ← e', ← map_pow, ← map_mul, ← map_mul]
      exact (AddMonoidHom.map_trace f _).symm
    have := trOn_integral (sep w).ne_zero (z w) (LinearMap.range (U.N ^ j).mulVecLin)
    rw [key A.val U (e w) e'] at this ⊢
    exact (key s V rfl rfl).trans ((hs _).2 this)
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  exact ⟨V, fun _ _ _ => (hs _).1, fun _ _ => (hs _).1, ((WeilDeligneDictionary.pIso x M n).1 _ _).2
    ((order _ _ _).1 fun j => ((cut _ n (M.fl V)).1 j).2 (M.fl U) fun w => tr j (M.θ.symm w))⟩

end Models
open Models

theorem st_models : St_order → St_cut → St_models := fun order cut x n U E => by
  refine ⟨fun _ => mono, fun _ t => ⟨?_, unramified t⟩⟩
  obtain ⟨V, a, b, i⟩ := algebraic order cut t
  obtain ⟨T, fin, gen⟩ := generated V
  have := ((entries fin V.ρ).union (entries (Set.finite_singleton V.N) id)).to_subtype
  have le := IntermediateField.subset_adjoin ℚ ({z | ∃ w ∈ T, ∃ i j, V.ρ w i j = z} ∪ {z | ∃ w ∈ ({V.N} : Set _), ∃ i j, id w i j = z})
  refine ⟨_, IntermediateField.finiteDimensional_adjoin ?_, hasModel (gen (IntermediateField.adjoin ℚ _).toSubfield.toSubring fun w m i j => le (.inl ⟨w, m, i, j, rfl⟩))
    (fun i j => le (.inr ⟨_, rfl, i, j, rfl⟩)) i⟩
  rintro _ (⟨w, -, i, j, rfl⟩ | ⟨_, rfl, i, j, rfl⟩)
  exacts [a w i j, b i j]

end SectionsAndComplements.Close.Gs
