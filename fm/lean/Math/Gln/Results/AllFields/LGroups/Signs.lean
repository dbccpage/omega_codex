import Gln.Results.AllFields.LGroups.Statement
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ArchimedeanPlaces
import Gln.Results.Clauses.AutomorphicForms.Transfer.UnitaryCyclicDescent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
namespace SignsAtInfinity

theorem diagonal_sign {r : ℕ} {a : Fin r → ℤ × ℂ} {J : LocalLanglandsTheory.Mat r} {ε : ℤˣ} {l : ℤ} (u : J.det ≠ 0)
    (h : ∀ (z : ℂˣ) i j, chC (a i).1 (a i).2 z * J i j * chC (a j).1 (a j).2 (conj (z : ℂ)) = J i j) (s : ∀ i j, J j i = (ε : ℤ) * (J i j * chC (a j).1 (a j).2 (-1)))
    (odd : Odd ((Finset.univ.val.map a).count (l, 0))) : ε = l.negOnePow := by
  rw [twoBlockTriangular_det J (fun i => (l, 0) = a i) fun i ne j e => by_contra fun z => ne (Arch.ch_injective₂ (MonoidHom.ext fun w => ?_))] at u
  · by_contra ne
    have t : (J.toSquareBlockProp fun i => (l, 0) = a i)ᵀ = -J.toSquareBlockProp fun i => (l, 0) = a i := by
      ext i j
      refine (s i j).trans ?_
      rw [← j.2, Param.chC_neg_one, Int.units_ne_iff_eq_neg.1 ne, ← Int.cast_negOnePow ℂ, Units.val_neg, Int.cast_neg, mul_left_comm, neg_mul, ← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one, mul_neg, mul_one]
      rfl
    have d := congrArg det t
    rw [Multiset.count_map] at odd
    rw [det_transpose, det_neg, Fintype.card_subtype, Odd.neg_one_pow (by exact odd), neg_one_mul, CharZero.eq_neg_self_iff] at d
    exact left_ne_zero_of_mul u d
  · have p := h w i j
    rw [← e, Param.chC_conj, mul_right_comm, mul_eq_right₀ z] at p
    have q : chC (-l) 0 w * chC l 0 w = 1 := by
      rw [← Arch.chC_add]
      simp [chC]
    exact (left_inv_eq_right_inv p q).symm

variable {D : Datum} (B : Base D) {K : Fld} [NumberField K] {n : ℕ} {ρ : D.Z → LocalLanglandsTheory.Mat n} (i : D.IsRep (inc K) ρ) {ε : ℤˣ}
include B i

theorem move {y h : D.Z} (m : D.H (inc K) h) (cj : ∀ g, D.H (inc K) g → D.H (inc K) (y * g * y⁻¹)) (sq : D.H (inc K) (y * y)) : HasSign D K ρ y ε → HasSign D K ρ (h * y) ε := by
  rintro ⟨J, u, a, b⟩
  have inv {g} (m : D.H (inc K) g) : D.H (inc K) g⁻¹ := (Transfer.Global.mem B _).2 (inv_mem ((Transfer.Global.mem B _).1 m))
  have mul {g g'} (m : D.H (inc K) g) (m' : D.H (inc K) g') : D.H (inc K) (g * g') :=
    (Transfer.Global.mem B _).2 (mul_mem ((Transfer.Global.mem B _).1 m) ((Transfer.Global.mem B _).1 m'))
  have c : ρ h⁻¹ * ρ h = 1 := by rw [← i.mul _ _ (inv m) m, inv_mul_cancel, i.one]
  refine ⟨J * ρ h⁻¹, u.mul (IsUnit.of_mul_eq_one _ c), fun g x => ?_, ?_⟩
  · rw [show h * y * g * (h * y)⁻¹ = h * (y * g * y⁻¹ * h⁻¹) by group, i.mul _ _ m (mul (cj g x) (inv m)), i.mul _ _ (cj g x) (inv m), ← mul_assoc _ J, mul_assoc _ (ρ h⁻¹),
      ← mul_assoc (ρ h⁻¹), c, one_mul, ← mul_assoc, a g x]
  · have x := mul (cj h m) sq
    rw [show h * y * (h * y) = h * (y * h * y⁻¹ * (y * y)) by group, i.mul _ _ m x, mul_assoc J, ← mul_assoc (ρ h⁻¹), c, one_mul, transpose_mul, b, mul_smul_comm]
    nth_rw 2 [← a _ (inv m)]
    rw [mul_assoc, ← i.mul _ _ (cj _ (inv m)) x, mul_assoc, show y * h⁻¹ * y⁻¹ * (y * h * y⁻¹ * (y * y)) = y * y by group]

theorem sign {A : Isob K} (c : Compatible A D ρ) {x : D.Z} {l : ℤ} (h : HasSign D K ρ (x⁻¹ * D.j * x) ε) (odd : Odd ((BaseChangeAndInduction.pE A (D.emb (inc K) x)).count (l, 0))) : ε = l.negOnePow := by
  obtain ⟨J, u, p, q⟩ := h
  have m (z) : D.H (inc K) (x⁻¹ * D.ι z * x) := (Transfer.Global.mem B _).2 (Param.mem_ι x z)
  obtain ⟨R, e⟩ := Param.exists_rep B i
  have c' : Compatible A D (Param.mat R) := ⟨c.1, c.2, fun p x s σ w => by
      rw [e _ ((B.weil.inW K _ _ _ _ _ _ ((((B.bridge K).2 D).2 p x (B.weil.max p x).1 _ σ _).2 ⟨rfl, w, rfl⟩)).2 s), c.fin p x s σ w],
    fun x z => by rw [e _ ((Transfer.Global.mem B _).2 (Param.mem_ι x z)), c.complex], fun x z j => by
      rw [e, c.real x z j]
      rw [show x⁻¹ * (D.j * D.ι z) * x = x⁻¹ * D.j * x * (x⁻¹ * D.ι z * x) by group]
      exact (Transfer.Global.mem B _).2 (mul_mem ((Transfer.Global.mem B _).1 j) (Param.mem_ι x z))⟩
  obtain ⟨r, a, f, X, Y, xy, yx, d⟩ := (Param.s_archimedean D B K n A R c' x).1
  simp only [e _ (m _)] at d
  obtain ⟨J, rfl⟩ := u
  refine diagonal_sign (J := Xᵀ * J.val * X) (a := a) (det_ne_zero_of_left_inverse (B := Y * J⁻¹.val * Yᵀ) ?_) (fun z s t => ?_) (fun s t => ?_) (f ▸ odd)
  · rw [Matrix.mul_assoc Xᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, ← transpose_mul, xy, transpose_one, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ J.val, Units.inv_mul, Matrix.one_mul, yx]
  · have := p _ (m z)
    rw [show x⁻¹ * D.j * x * (x⁻¹ * D.ι z * x) * (x⁻¹ * D.j * x)⁻¹ = x⁻¹ * (D.j * D.ι z * D.j⁻¹) * x by group, D.j_conj z (star z) rfl, mul_inv_cancel_right] at this
    have k (P Q : LocalLanglandsTheory.Mat n) : Xᵀ * (Pᵀ * J.val * Q) * X = (P * X)ᵀ * J.val * (Q * X) := by simp only [transpose_mul, Matrix.mul_assoc]
    have k' (P Q : LocalLanglandsTheory.Mat r) : (X * P)ᵀ * J.val * (X * Q) = Pᵀ * (Xᵀ * J.val * X) * Q := by simp only [transpose_mul, Matrix.mul_assoc]
    nth_rw 2 [← this]
    rw [k, d, d, k', diagonal_transpose, mul_diagonal, diagonal_mul]
    rfl
  · rw [show x⁻¹ * D.j * x * (x⁻¹ * D.j * x) = x⁻¹ * (D.j * D.j) * x by group, D.j_sq] at q
    show (Xᵀ * J.val * X)ᵀ s t = _
    rw [transpose_mul, transpose_mul, transpose_transpose, q, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc J.val, d, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.smul_apply, mul_diagonal, zsmul_eq_mul]
    rfl

end SignsAtInfinity

theorem signs (L : LGroupGaloisRepresentationsTheorem) : Signs := by
  obtain ⟨ex, T, -, -, -, -, -, -, -, -, -, ind, as, sq⟩ := L
  obtain ⟨D, hD⟩ := T.2.2.2.2.2.2.2.2.2.2.2.2.1
  have B := Pairs.base hD
  have cp := (localGlobal.2 D hD).1
  refine ⟨fun k _ π m r Y h u ε τ l z re odd => ?_, fun k K _ _ s θ η C π ε Y τ l u h z re no odd => ?_⟩
  · obtain ⟨ρ, a⟩ : ∃ ρ : D.Z → LocalLanglandsTheory.Mat π.rk, IsAttachedParameter {π} D ρ := (B.lawsA k).par _ (Pairs.unit u)
    obtain ⟨x, rfl⟩ := B.weil.embAll k (inc k) τ
    have c := cp k _ _ ρ a
    have := SignsAtInfinity.move B a.2.1 ((B.weil.real k _ x).2 re) (fun g m => by simpa using m) (fun _ => by simp)
      ((((((sq k π.rk {π} rfl).2 m r Y h).2.2.2.2 π rfl).1 u).2.2 D hD ρ ε a.2.1 c).1 z)
    exact SignsAtInfinity.sign B a.2.1 c (mul_one (x⁻¹ * D.j * x) ▸ this) odd
  · have u := Pairs.unit u
    obtain ⟨ρ, a⟩ := (B.lawsA K).par _ u
    obtain ⟨x, rfl⟩ := B.weil.embAll K (inc K) τ
    obtain ⟨y, rfl⟩ := D.onto s
    obtain ⟨d, as⟩ := as k K _ θ η C
    obtain ⟨Z, p, -⟩ := ((ex.1.2.2.1 K {π}).1 (BaseChangeAndInduction.cjI θ {π})).1
    choose Y₀ _ _ e using fun δ => ind.2 k K C.le δ {π} u (.inr d)
    obtain rfl := ((e ε 0).1 Y).1 h
    have c := cp K _ _ ρ a
    have mk := (Transfer.Global.mem B _).1 ((B.weil.real k (inc k) x).2 re)
    have mK := mt (fun j => (B.weil.real K (inc K) x).1 ((Transfer.Global.mem B _).2 j)) no
    obtain ⟨ξ, g, t⟩ := C.hom
    have two : ∀ b : Multiplicative (ZMod 2), b ≠ 1 → b * (.ofAdd 1)⁻¹ = 1 := by decide
    have := SignsAtInfinity.move B a.2.1 (h := x⁻¹ * D.j * x * y⁻¹) ((Transfer.Global.mem B _).2 ?_) (fun z m => (Transfer.Global.mem B _).2 ?_) ((Transfer.Global.mem B _).2 ?_)
      ((((as {π} Z _ u p fun δ => ((e δ 0).1 _).2 rfl).2.2.2.2.2.2.2.2 π rfl).2 D hD _ ρ y ε a.2.1 c rfl).1 z)
    · exact SignsAtInfinity.sign B a.2.1 c (inv_mul_cancel_right (x⁻¹ * D.j * x) y ▸ this) odd
    · rw [Subgroup.mem_comap, map_mul, map_inv]
      refine (g ((⟨_, mk⟩ : Gal k) * (⟨_, C.mem⟩ : Gal k)⁻¹)).1 ?_
      rw [map_mul, map_inv, t]
      exact two _ (mt (g _).1 mK)
    · rw [Subgroup.mem_comap, map_mul, map_mul, map_inv]
      exact (Transfer.Desc.galOver C).2 _ C.mem _ ((Transfer.Global.mem B _).1 m)
    · rw [Subgroup.mem_comap, map_mul]
      refine (g ((⟨_, C.mem⟩ : Gal k) * (⟨_, C.mem⟩ : Gal k))).1 ?_
      rw [map_mul, t]
      decide

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
