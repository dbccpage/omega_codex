import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.Defs
import Gln.GaussianModel.SteinbergForms.Theta.Torus.Main
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.WeightsSchwarz
import Gln.GaussianModel.SteinbergForms.Legs.Heights.IntegralFormalGroup

noncomputable section
namespace SteinbergForms.Theta.Many
open Abelian NumberField Matrix Metric Finset
open scoped Classical Matrix.Norms.Operator

variable [Datum]

abbrev QMats := InfinitePlace F → Mat Qbar

def matsOf (e : InfinitePlace F → M →+* Qbar) : D →+* QMats := RingHom.pi fun w => (e w).mapMatrix.comp (matM : D →ₐ[F] _).toRingHom

theorem matsOf_apply (e d w i j) : matsOf e d w i j = e w (matM d i j) := rfl

abbrev matsQ := matsOf embeddingQbar

def right (B : QMats) : Matrix Ix Ix Qbar := .of fun k l => if k.1.1 = l.1.1 ∧ k.2 = l.2 then B k.1.1 l.1.2 k.1.2 else 0

theorem right_diagonal (f : Col → Qbar) : right (fun w => diagonal fun j => f (w, j)) = diagonal fun k => f k.1 := by
  ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩; simp only [right, of_apply, diagonal_apply]; grind

@[simp] theorem right_one : right 1 = 1 := right_diagonal 1

theorem right_smul (c : Qbar) (B) : right (c • B) = c • right B := by ext; simp [right]

theorem right_mul (B B' : QMats) : right (B * B') = right B' * right B := by
  ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single w fun _ h => by simp [right, h.symm]]
  obtain rfl | a := eq_or_ne w w'
  · by_cases b : i = i' <;> simp [right, b, mul_apply, mul_comm]
  · simp [right, a]

abbrev rightHom (d : D) := mulHom ∅ 1 d (.inl rfl)

theorem rightHom_mat (d) : (rightHom d).mat = right (matsQ d) := by
  ext k l; by_cases a : k.2 = l.2 <;> simp [mulHom, right, matsOf_apply, one_apply, a, eq_comm]

theorem rightHom_cls (d g) : (rightHom d).cls (polar ∅ g) = polar ∅ (mats d * g) := by
  have e (a) : (rightHom d).mat.map toC *ᵥ coords ∅ a = coords ∅ (a * mats d) := by
    have := (coords ∅).toContinuousLinearEquiv.continuous
    exact (dense_mats D).induction_on a (isClosed_eq (continuous_const.matrix_mulVec this) (this.comp (by fun_prop))) fun a => by
      simpa [emb_point] using ((rightHom d).emb_map a).symm
  refine ext_coordsOf ∅ (period ∅) fun a b => ?_
  rw [← coords, Torus.Hom.cls, herm, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, e, e, ← herm]
  simp only [herm_polar (holo_far _), mul_assoc]

theorem polar_smul (c : ℝ) (g) : polar ∅ (c • g) = c ^ 2 • polar ∅ g := by
  have : mulMat ∅ 1 (c • g) = c • mulMat ∅ 1 g := by ext; simp [mulMat, mulMatOf, mul_left_comm]
  simp [polar, this, sq, mul_smul]

structure Far where
  Λ : Submodule ℤ D
  [lattice : Λ.IsLattice ℚ]
  g : Mats
  unit : IsUnit g
  B : QMats
  inv : IsUnit B
  S : Finset Col
  (l s : ℝ)
  pos : 0 < l
  le : l ≤ s

namespace Far
attribute [instance] lattice
variable (x : Far)

@[simps] def toPol : Polarised (point ∅) where
  Λ := x.Λ
  pol := polar ∅ x.g
  posDef := posDef_polar (holo_far _) x.unit
  real := closure_minimal Submodule.subset_span (Submodule.closed_of_finiteDimensional _) (polar_mem_closure (.inl rfl))
  frame := right x.B
  injective := Function.LeftInverse.injective (g := (right x.inv.unit⁻¹.1).mulVec) fun z => by simp [← right_mul]
  weight k := if k.1 ∈ x.S then x.l else x.s
  weight_pos k := by have := x.pos; have := x.pos.trans_le x.le; positivity

theorem ideal_le {B} (u : IsUnit B) (e : ∀ c ∈ x.S, B c.1 c.2 = x.B c.1 c.2) (ν) : x.toPol.ideal ν ≤ { x with B, inv := u }.toPol.ideal ν := fun f m => by
  rw [Polarised.mem_ideal] at m ⊢
  have a : Legs.Congr.Adapted x.toPol.weight (Germ.ofMatrix (right (B * x.inv.unit⁻¹.1))) := fun k d l => by
    rw [Germ.ofMatrix_apply, map_sum]
    refine sum_eq_zero fun j _ => ?_
    obtain rfl | z := eq_or_ne d (.single j 1)
    swap; simp [MvPowerSeries.coeff_X, z]
    have := x.le
    obtain ⟨m, z⟩ : j.1 ∈ x.S ∧ k ≠ j := by simp [Finsupp.weight_single] at l; grind
    rw [show right (B * x.inv.unit⁻¹.1) k j = right (x.B * x.inv.unit⁻¹.1) k j from ite_congr rfl (fun h => by simp only [Pi.mul_apply, mul_apply, h.1, e _ m]) fun _ => rfl]
    simp [z]
  simpa [Legs.Congr.Van, ← Germ.comp_pull, Germ.ofMatrix_comp, ← right_mul, mul_assoc] using! a.pull m

theorem exists_exchange {B : Mat Qbar} (u : B.det ≠ 0) (t : Finset (Fin n)) : ∃ C : Mat Qbar, C.det ≠ 0 ∧ (∀ i ∉ t, C i = B i) ∧ ∀ i ∈ t, ∀ j, C i j = 0 ∨ C i j = 1 := by
  induction t using Finset.induction with
  | empty => exact ⟨B, u, by simp⟩
  | insert i t _ ih =>
    obtain ⟨C, u, a, b⟩ := ih
    obtain ⟨j, -, h⟩ := exists_ne_zero_of_sum_ne_zero (C.det_eq_sum_mul_adjugate_row i ▸ u)
    refine ⟨C.updateRow i (Pi.single j 1), adjugate_apply C j i ▸ right_ne_zero_of_mul h, by simp +contextual [a], fun k m l => ?_⟩
    simp only [updateRow_apply, Pi.single_apply]; grind

theorem exists_short : ∃ (B : _) (u : IsUnit B), { x with B, inv := u }.toPol.ideal = x.toPol.ideal ∧ (∀ c ∈ x.S, B c.1 c.2 = x.B c.1 c.2) ∧
    ∀ c ∉ x.S, ∀ j, B c.1 c.2 j = 0 ∨ B c.1 c.2 j = 1 := by
  choose B u a b using fun w => exists_exchange ((isUnit_iff_isUnit_det _).1 (x.inv.apply w)).ne_zero {j | (w, j) ∉ x.S}
  replace u : IsUnit B := Pi.isUnit_iff.2 fun w => (isUnit_iff_isUnit_det _).2 (u w).isUnit
  replace a (c) (m : c ∈ x.S) := a c.1 c.2 (by simpa)
  exact ⟨B, u, funext fun ν => le_antisymm (ideal_le { x with B, inv := u } x.inv (fun c m => (a c m).symm) ν) (x.ideal_le u a ν), a, fun c m => b _ _ (by simpa)⟩

@[simps] def move {d : D} (z : d ≠ 0) {N : ℕ} (p : N ≠ 0) : Far :=
  { x with
    Λ := x.Λ.comap (.mulRight ℤ d), g := mats d * x.g, unit := (z.isUnit.map _).mul x.unit
    B := x.B * matsQ (N • d⁻¹), inv := x.inv.mul (.map _ (by simp [z, p]))
    lattice := by
      let e := (Units.mk0 d z).mulRightLinearEquiv ℚ
      rw [show x.Λ.comap (.mulRight ℤ d) = _ from x.Λ.comap_equiv_eq_map_symm (e.restrictScalars ℤ)]
      exact ⟨x.lattice.fg.map _, (Submodule.span_image e.symm.toLinearMap).trans (by simp [x.lattice.span_eq_top])⟩ }

def isogeny {d : D} (z : d ≠ 0) {N : ℕ} (p : N ≠ 0) : (x.move z p).toPol.Isogeny x.toPol where
  toHom := rightHom d
  lattice := by simp
  pol := rightHom_cls ..
  ideal ν f := by
    have : (x.move z p).B * matsQ d = (N : Qbar) • x.B := by
      change x.B * matsQ (N • d⁻¹) * _ = _
      rw [mul_assoc, ← map_mul, smul_mul_assoc, inv_mul_cancel₀ z, map_nsmul, map_one, mul_smul_one, Nat.cast_smul_eq_nsmul]
    simp only [Polarised.mem_ideal, toPol_frame, ← Germ.comp_pull, Germ.ofMatrix_comp, rightHom_mat, ← right_mul, this, right_smul]
    simp only [Legs.Heights.ofMatrix_smul, Germ.comp_pull, Legs.Heights.coeff_dilate]; simp [p]; rfl

end Far

variable (O : Submodule ℤ D) [O.IsLattice ℚ] {g : Mats} {C : ℝ}

theorem exists_dirichlet : ∃ N : ℕ, 0 < N ∧ ∀ v : Mats, ∃ k, k ∣ N ∧ ∃ d ∈ O, ‖k • v - mats d‖ ≤ 2⁻¹ := by
  let b := (Module.Free.chooseBasis ℤ ((point ∅).lattice O)).ofZLatticeBasis ℝ
  obtain ⟨t, -, fin, cov⟩ := (b.parallelepiped.isCompact.image (coords ∅).symm.toContinuousLinearEquiv.continuous).finite_cover_balls (e := 4⁻¹) (by simp)
  have near (v : Mats) : ∃ d ∈ O, ∃ x : t, ‖v - mats d - x‖ < 4⁻¹ := by
    obtain ⟨d, m, e⟩ := (Module.Basis.ofZLatticeBasis_span ..).le (ZSpan.floor b (coords ∅ v)).2
    obtain ⟨x, k, h⟩ := Set.mem_iUnion₂.1 (cov ⟨_, ZSpan.fundamentalDomain_subset_parallelepiped b (ZSpan.fract_mem_fundamentalDomain b (coords ∅ v)), rfl⟩)
    exact ⟨d, m, ⟨x, k⟩, by simpa [ZSpan.fract, ← e, emb_point, dist_eq_norm] using h⟩
  choose d m x near using near
  have := fin.fintype
  refine ⟨(Fintype.card t).factorial, by positivity, fun v => ?_⟩
  obtain ⟨i, j, l, e⟩ : ∃ i j : Fin (Fintype.card t + 1), i < j ∧ x (i.1 • v) = x (j.1 • v) := by
    obtain ⟨i, j, z, e⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card t + 1) => x (i.1 • v)) (by simp)
    exact z.lt_or_gt.elim (⟨i, j, ·, e⟩) (⟨j, i, ·, e.symm⟩)
  refine ⟨j.1 - i, Nat.dvd_factorial (by omega) (by omega), _, sub_mem (m (j.1 • v)) (m (i.1 • v)),
    le_trans (congrArg _ ?_).le ((norm_sub_le_of_le (near (j.1 • v)).le (near (i.1 • v)).le).trans (by norm_num))⟩
  rw [sub_nsmul _ (Fin.le_def.1 l.le), map_sub, e]; abel

theorem exists_shortest (u : IsUnit g) : ∃ d ∈ O, d ≠ 0 ∧ ∀ a ∈ O, a ≠ 0 → ‖mats d * g‖ ≤ ‖mats a * g‖ := by
  obtain ⟨a, m, z⟩ := O.ne_bot_iff.1 fun e => by simpa [e] using Submodule.IsLattice.span_eq_top (A := ℚ) (M := O)
  have c := (isCompact_closedBall (0 : Mats) ‖mats a * g‖).image ((coords ∅).toContinuousLinearEquiv.continuous.comp (continuous_mul_const u.unit⁻¹.1))
  have fin : {d ∈ O | d ≠ 0 ∧ ‖mats d * g‖ ≤ ‖mats a * g‖}.Finite :=
    ((finite_isBounded_inter_isClosed (s := ((point ∅).lattice O : Set (Ix → ℂ))) ⟨inferInstanceAs (DiscreteTopology ((point ∅).lattice O))⟩ c.isBounded
      (@AddSubgroup.isClosed_of_discreteTopology _ _ _ _ _ ((point ∅).lattice O).toAddSubgroup (inferInstanceAs (DiscreteTopology ((point ∅).lattice O))))).preimage
      (point ∅).emb_injective.injOn).subset fun d h => ⟨⟨mats d * g, by simpa using h.2.2, by simp [mul_assoc, emb_point]⟩, d, h.1, rfl⟩
  obtain ⟨d, h, l⟩ := Set.exists_min_image _ (‖mats · * g‖) fin ⟨a, m, z, le_rfl⟩
  exact ⟨d, h.1, h.2.1, fun b m z => (le_total _ _).elim (fun k => l b ⟨m, z, k⟩) h.2.2.trans⟩

def rounds (C : ℝ) : Set Mats := {g | ‖g‖ ≤ 1 ∧ ∀ v, ‖v‖ ≤ C * ‖v * g‖}

theorem isCompact_rounds (C) : IsCompact (rounds C) := (isCompact_closedBall 0 1).of_isClosed_subset
  ((isClosed_le continuous_norm continuous_const).and (by rw [Set.ofPred_forall]; exact isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)))
  fun _ h => by simpa using h.1

theorem isUnit_of_rounds (h : g ∈ rounds C) : IsUnit g :=
  have := IsArtinianRing.of_finite ℝ Mats
  IsArtinianRing.isUnit_iff_isRightRegular.2 (isRightRegular_of_non_zero_divisor _ fun v e => by simpa [e] using h.2 v)

theorem exists_reduced : ∃ N : ℕ, 0 < N ∧ ∀ (T : Submodule ℤ D) [T.IsLattice ℚ], (∀ d ∈ O, ∀ a ∈ T, d * a ∈ T) → ∀ g : Mats, IsUnit g →
    ∃ δ ∈ T, δ ≠ 0 ∧ ‖mats δ * g‖⁻¹ • (mats δ * g) ∈ rounds (2 * N) ∧ ∀ d, d * δ ∈ T → N • d ∈ O := by
  obtain ⟨N, pN, h⟩ := exists_dirichlet O
  refine ⟨N, pN, fun T _ stable g u => ?_⟩
  obtain ⟨δ, m, z, short⟩ := exists_shortest T u
  have p : 0 < ‖mats δ * g‖ := norm_pos_iff.2 ((z.isUnit.map _).mul u).ne_zero
  replace short (d) (m : d * δ ∈ T) (n : d ≠ 0) : ‖mats δ * g‖ ≤ ‖mats d * (mats δ * g)‖ := by simpa [mul_assoc] using short _ m (mul_ne_zero n z)
  refine ⟨δ, m, z, ?_⟩
  generalize mats δ * g = x at *
  refine ⟨⟨by simp [norm_smul, p.ne'], fun v => ?_⟩, fun a i => ?_⟩
  · obtain rfl | z := eq_or_ne v 0
    · simp
    have pv := norm_pos_iff.2 z
    obtain ⟨k, dvd, d, i, near⟩ := h (‖v‖⁻¹ • v)
    have one : (1 : ℝ) ≤ k := mod_cast Nat.pos_of_dvd_of_pos dvd pN
    rw [← Nat.cast_smul_eq_nsmul ℝ] at near
    have l := (short d (stable d i δ m) (by rintro rfl; simp [norm_smul, z] at near; linarith)).trans (norm_le_insert ((k : ℝ) • ‖v‖⁻¹ • v * x) _)
    grw [← sub_mul, norm_mul_le (_ - _), near] at l
    simp only [smul_mul_assoc, mul_smul_comm, norm_smul, norm_inv, norm_norm, Real.norm_natCast] at l ⊢
    grw [Nat.le_of_dvd pN dvd] at l
    field_simp at l ⊢; linarith
  obtain ⟨k, ⟨c, rfl⟩, d, j, near⟩ := h (mats a)
  have : k • a - d = 0 := by_contra fun z => by
    have l := short _ (by rw [sub_mul, smul_mul_assoc]; exact sub_mem (nsmul_mem i _) (stable d j δ m)) z
    grw [norm_mul_le, map_sub, map_nsmul, near] at l; linarith
  rw [mul_nsmul, sub_eq_zero.1 this]; exact nsmul_mem j _

omit [Datum] in
theorem finite_lattices {V : Type} [AddCommGroup V] [Module ℚ V] (O : Submodule ℤ V) [O.IsLattice ℚ] {N : ℕ} (p : 0 < N) : {T : Submodule ℤ V | O ≤ T ∧ ∀ d ∈ T, N • d ∈ O}.Finite := by
  let f : V →ₗ[ℤ] V := (N : ℚ)⁻¹ • .id
  have e (d) : f (N • d) = d := by rw [← Nat.cast_smul_eq_nsmul ℚ]; simp [f, p.ne']
  let X : Submodule ℤ (V ⧸ O) := (O.map f).map O.mkQ
  have : Finite X := Module.finite_of_fg_torsion _ <| by
    rintro ⟨_, _, ⟨d, m, rfl⟩, rfl⟩
    exact ⟨⟨N, by simp [p.ne']⟩, Subtype.ext <| (O.mkQ.map_smul ..).symm.trans <| (Submodule.Quotient.mk_eq_zero _).2 (by rwa [natCast_zsmul, ← map_nsmul, e])⟩
  refine Set.Finite.of_injOn (t := {t | t ⊆ X}) (f := fun T => (T.map O.mkQ : Set (V ⧸ O))) ?_ (fun T h U k e => ?_) (Set.toFinite (X : Set (V ⧸ O))).finite_subsets
  · rintro T h _ ⟨d, m, rfl⟩; exact ⟨d, ⟨_, h.2 d m, e d⟩, rfl⟩
  · simpa [h.1, k.1] using congrArg (Submodule.comap O.mkQ) (SetLike.coe_injective e)

end SteinbergForms.Theta.Many
