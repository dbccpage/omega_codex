import Gln.Results.AllFields.NonSemisimple.IwahoriFixedVectors

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gs
open LocalCorrespondence (LF LocalFieldModel)
open LocalCorrespondence.LF (deg)
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Place
open SymmetricPowerDeduction.Loc (sup parameterDim Unlinked)

theorem rank_map {E E' : Type} [Field E] [Field E'] (f : E →+* E') {n : ℕ} (A : Matrix (Fin n) (Fin n) E) : (A.map f).rank = A.rank := by
  classical
  obtain ⟨L, L', D, rfl⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
  have one (l : List (TransvectionStruct (Fin n) E)) : IsUnit (l.map TransvectionStruct.toMatrix).prod.det := by
    rw [TransvectionStruct.det_toMatrix_prod]; exact isUnit_one
  have one' (l : List (TransvectionStruct (Fin n) E)) : IsUnit ((l.map TransvectionStruct.toMatrix).prod.map f).det := f.map_det (l.map TransvectionStruct.toMatrix).prod ▸ (one l).map f
  rw [Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ (one' _), rank_mul_eq_right_of_isUnit_det _ _ (one' _),
    rank_mul_eq_left_of_isUnit_det _ _ (one _), rank_mul_eq_right_of_isUnit_det _ _ (one _), diagonal_map f.map_zero, rank_diagonal, rank_diagonal]
  simp

theorem Blocks.map {E E' : Type} [Field E] [Field E'] (f : E →+* E') {n s : ℕ} {d : Fin s → ℕ} {e : (Σ i, Fin (d i)) ≃ Fin n} {A B}
    (h : Blocks (E := E) e A B) : Blocks e (A.map f) fun i => (B i).map f :=
  ⟨fun _ _ l => (congrArg f (h.1 l)).trans f.map_zero, fun i a b => congrArg f (h.2 i a b)⟩

def conjugate {y : WeilDeligneTheory.Pt} {n : ℕ} (X : GL (Fin n) ℂ) (U : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ n) : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ n where
  ρ := ⟨⟨fun w => X.val * U.ρ w * X⁻¹.val, by simp⟩, fun a b => by simp [mul_assoc]⟩
  N := X.val * U.N * X⁻¹.val
  smooth := U.smooth.imp fun _ h => ⟨h.1, fun g a b => by simp [h.2 g a b]⟩
  nil := U.nil.imp fun k h => by rw [Units.conj_pow, h]; simp
  rel w := by simpa [mul_assoc] using congrArg (fun A => X.val * A * X⁻¹.val) (U.rel w)

theorem par_conjugate {y : WeilDeligneTheory.Pt} {n : ℕ} (X : GL (Fin n) ℂ) (U : WeilDeligneTheory.WeilDeligneRep₂ y.k y.P ℂ n) : (conjugate X U).par = U.par :=
  ((WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.inj y n _ _).1 ⟨X, by simp [conjugate], fun w => by simp [conjugate]⟩).symm

variable {x : LF} {E : Type} [Field E] (i : E →+* ℂ) {n : ℕ} {V V' : WeilDeligne x E n} {W W' : LocalCorrespondence.WD x n} (M : LocalFieldModel x)

def par (V : WeilDeligne x E n) : WeilDeligneTheory.Par M.pt := ((((st_flat x M _ rfl).2.2.2.2 E i n).1 V).choose.map i).par

theorem exists_flat (V : WeilDeligne x E n) : ∃ U : WeilDeligneTheory.WeilDeligneRep₂ M.pt.k M.pt.P ℂ n, par i M V = U.par ∧ U.N = V.N.map i ∧ ∀ w, U.ρ (M.θ w) = (V.ρ w).map i :=
  have f := (((st_flat x M _ rfl).2.2.2.2 E i n).1 V).choose_spec
  ⟨_, rfl, congrArg (·.map i) f.1, fun w => congrArg (·.map i) (f.2 w _ rfl)⟩

theorem semisimplifies_iff : V.Semisimplifies i W ↔ M.par W = par i M V := by
  refine ⟨fun ⟨Φ, u, d, nil, comm, X, p, q⟩ => ?_, Join.semisimplifies rfl i (((st_flat x M _ rfl).2.2.2.2 E i n).1 V).choose_spec⟩
  obtain ⟨U, e, a, b⟩ := exists_flat i M V
  have at_ (w) : (conjugate X⁻¹ (M.fl W)).ρ (M.θ w) = X⁻¹.val * W.ρ w * X.val :=
    congrArg (fun g => X⁻¹.val * W.ρ g * X.val) (M.θ.symm_apply_apply w)
  rw [e, ← ((WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.fss M.pt n U).2 (conjugate X⁻¹ (M.fl W)) ⟨?_, M.θ Φ, u, ?_, nil, (b Φ).symm ▸ comm, ?_, fun w => ?_⟩).2]
  · exact (par_conjugate _ _).symm
  · show X⁻¹.val * W.N * X.val = _
    rw [mul_assoc, p, a, Units.inv_mul_cancel_left]
  · refine (WeilDeligneTheory.weil.ker _ _ (M.pt.W.inv_mem (M.θ Φ).2)).2.1 ?_
    rw [WeilDeligneTheory.weil_deg_inv₂ WeilDeligneTheory.weil M.pt (M.θ Φ).2, M.deg, d, neg_neg]
  · rw [at_]
    refine (LinearEquiv.isSemisimple_iff _ _ (GeneralLinearGroup.toLin X).toLinearEquiv (LinearMap.ext fun z => ?_)).2 (W.ss Φ)
    simp [mul_assoc]
  · obtain ⟨w, rfl⟩ := M.θ.surjective w
    rw [at_, mul_assoc, q, b, M.deg, Units.inv_mul_cancel_left]

theorem exists_frobenius_semisimplification (V : WeilDeligne x E n) : ∃ W : LocalCorrespondence.WD x n, V.Semisimplifies i W :=
  let ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  ((WeilDeligneDictionary.pIso x M n).2 (par i M V) (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.dim M.pt n _)).imp fun _ => (semisimplifies_iff i M).2

theorem par_congr (h : V.IsoOver (.id _) V' (.id _)) : par i M V = par i M V' := by
  obtain ⟨X, p, q⟩ := h
  obtain ⟨U, e, a, b⟩ := exists_flat i M V
  obtain ⟨U', e', a', b'⟩ := exists_flat i M V'
  have key {A B : Matrix (Fin n) (Fin n) E} (k : B.map (RingHom.id E) * X.val = X.val * A.map (RingHom.id E)) :
      (GeneralLinearGroup.map i X).val * A.map i = B.map i * (GeneralLinearGroup.map i X).val :=
    Matrix.map_mul.symm.trans ((congrArg (·.map i) k.symm).trans Matrix.map_mul)
  rw [e, e']
  exact (WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.inj M.pt n _ _).1 ⟨GeneralLinearGroup.map i X, by rw [a, a']; exact key p,
    M.θ.surjective.forall.2 fun w => by rw [b, b']; exact key (q w)⟩

omit M in
theorem frobeniusSemisimple_iff (h : V.Semisimplifies i W) (e : V.IsoOver (.id _) V' (.id _)) : V'.Semisimplifies i W' ↔ W.Iso W' := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  rw [semisimplifies_iff i M, ← par_congr i M e, ← (semisimplifies_iff i M).1 h, (WeilDeligneDictionary.pIso x M n).1, eq_comm]

omit M in
theorem of_isoAfter (h : V.IsoAfter i 1 W) {Φ : x.W} (d : deg Φ = -1) : V.Semisimplifies i W :=
  ⟨Φ, 1, d, by simp, by simp, h⟩

theorem below (c : St_cut) {s : ℕ} {d : Fin s → ℕ} {e : (Σ i, Fin (d i)) ≃ Fin n} {U : ∀ j, WeilDeligne x E (d j)} {T : ∀ j, LocalCorrespondence.WD x (d j)}
    (h : Filtered e V U) (t : ∀ j, (U j).Semisimplifies i (T j)) (sum : LocalCorrespondence.WD.IsSum T 0 W) : Below (M.par W) (par i M V) := by
  obtain ⟨X, p, q⟩ := h
  obtain ⟨V₀, e₀, a₀, b₀⟩ := exists_flat i M V
  choose U₀ e₁ a b using fun j => exists_flat i M (U j)
  have key (A : Matrix (Fin n) (Fin n) E) : (X.val * A * X⁻¹.val).map i =
      (GeneralLinearGroup.map i X).val * A.map i * (GeneralLinearGroup.map i X)⁻¹.val := by
    rw [Matrix.map_mul, Matrix.map_mul, ← map_inv]; rfl
  refine (congrArg₂ Below (((WeilDeligneDictionary.Fin1.pSum x M _ d T 0 n W).1 sum).trans (Finset.sum_congr rfl fun j _ => (ReciprocityAllWeights.LocalGlobalCompatibility.shift_zero _).trans
    (((semisimplifies_iff i M).1 (t j)).trans (e₁ j)))) (e₀.trans (par_conjugate (GeneralLinearGroup.map i X) V₀).symm)).mpr
    ((c M.pt n _).2 s d e U₀ ?_ (M.θ.surjective.forall.2 fun w => ?_))
  · simpa only [conjugate, a₀, a, key] using p.map i
  · simpa only [conjugate, MonoidHom.coe_mk, OneHom.coe_mk, b₀, b, key] using (q w).map i

theorem compare (o : St_order) (c : St_cut) (h : Below (M.par W) (par i M V)) : (∀ k, (W.N ^ k).rank ≤ (V.N ^ k).rank) ∧
    (V.Semisimplifies i W ↔ ∀ k, (W.N ^ k).rank = (V.N ^ k).rank) ∧ (Unlinked (M.par W) → V.Semisimplifies i W) := by
  obtain ⟨U, e, a, -⟩ := exists_flat i M V
  obtain ⟨chain, le, eq⟩ := (o _ _ _).2 h
  have l (k) : (W.N ^ k).rank = parameterDim (cut k (M.par W)) := ((c M.pt n (M.fl W)).1 k).1
  have r (k) : (V.N ^ k).rank = parameterDim (cut k (par i M V)) := by
    rw [e, ← ((c M.pt n U).1 k).1, a, ← rank_map i, Matrix.map_pow]
  simp only [l, r, semisimplifies_iff i M]
  refine ⟨le, ⟨fun z k => by rw [z], eq⟩, fun u => chain.cases_head.resolve_right ?_⟩
  rintro ⟨_, ⟨c, d, _, t, link, -, -, z, -⟩, -⟩
  have m (b) (h : b ∈ [c, d]) := Multiset.mem_of_le z.ge (Multiset.mem_add.2 (.inl (Multiset.mem_coe.2 h)))
  exact u c (m c (by simp)) d (m d (by simp)) link

end SectionsAndComplements.Close.Gs
