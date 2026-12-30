import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.RankOneGreenFunction
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Main
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.Adeles
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID

namespace FormsAsCovers.Graph
open Grand Grand.𝔸 Grand.Chain Real Set FormsAsCovers.Tube NumberField GraphBandOrders
open Matrix hiding vec diag
noncomputable section

theorem IsGauss.exists_root (F : Type) [Field F] [NumberField F] [IsGauss F] : Module.finrank ℚ F = 1 ∨ Module.finrank ℚ F = 2 ∧ ∃ i : 𝓞 F, i * i = -1 :=
  (IsGauss.out F).imp_right fun (_ : IsCyclotomicExtension {4} ℚ F) =>
    ⟨(IsCyclotomicExtension.finrank (n := 4) F (Polynomial.cyclotomic.irreducible_rat (by simp))).trans (by decide), _,
    (sq _).symm.trans ((IsCyclotomicExtension.zeta_spec 4 ℚ F).toInteger_isPrimitiveRoot.pow (a := 2) (b := 2) (by simp) rfl).eq_neg_one_of_two_right⟩

theorem IsGauss.isPrincipal (F : Type) [Field F] [NumberField F] [IsGauss F] : IsPrincipalIdealRing (𝓞 F) := by
  obtain h | h := IsGauss.out F
  · have e := Rat.ringOfIntegersEquiv.symm.trans (RingOfIntegers.mapRingEquiv (.ofBijective _ (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 h)))
    exact .of_surjective e e.surjective
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have : IsCyclotomicExtension {2 ^ 2} ℚ F := h
  rw [IsCyclotomicExtension.Rat.discr_prime_pow 2 2 F, IsCyclotomicExtension.finrank (n := 4) F (Polynomial.cyclotomic.irreducible_rat (by simp)),
    IsCyclotomicExtension.Rat.nrComplexPlaces_eq_totient_div_two 4]
  norm_num [show Nat.totient 4 = 2 by decide]; nlinarith [pi_gt_three]

variable {n : ℕ} {c : Chain n} {σ t : ℝ} {h : GL (Fin n) 𝔸}

namespace GraphBandOrders

theorem turns_of_same {J : GL (Fin 2) 𝔸} {M : Matrix (Fin 2) (Fin 2) ℤ} {c : Chain 2} (sq : M * M = -1) (e : ∀ i j, J.1 i j = (quarter 2 i j, (M i j : 𝔸f)))
    (s : Same (J • c) c) : Turns c ∧ J.1 * J.1 = -1 := by
  have a : quarter 2 * quarter 2 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [quarter, Matrix.mul_apply]
  have b := congrArg (Int.castRingHom Zhat).mapMatrix sq
  rw [map_mul, map_neg, map_one] at b
  have k : J.1 * J.1 = -1 := by
    ext i j : 1
    have p := congrFun₂ a i j; have q := congrArg (Int.cast (R := 𝔸f)) (congrFun₂ sq i j)
    obtain rfl | n := eq_or_ne i j <;> exact Prod.ext (by simpa [Matrix.mul_apply, e, *, -a, -p] using p) (by simpa [Matrix.mul_apply, e, *, -sq, -q] using q)
  refine ⟨⟨fun {t u} m => ?_, J, .inr ⟨rfl, k⟩, fun x m => s.core ▸ (c.carries_smul J).mem_core.2 m⟩, k⟩
  obtain ⟨g, w, q, rfl⟩ : ∃ g k, g.1 = quarter 2 ∧ J = Chain.join g k := ⟨⟨quarter 2, -quarter 2, by rw [mul_neg, a, neg_neg], by rw [neg_mul, a, neg_neg]⟩,
    ⟨(Int.castRingHom Zhat).mapMatrix M, -(Int.castRingHom Zhat).mapMatrix M, by rw [mul_neg, b, neg_neg], by rw [neg_mul, b, neg_neg]⟩, rfl, Units.ext (Matrix.ext e)⟩
  have P (t u) := points_smul (c := c) (t := t) (u := u) g w
  rw [(same_data s).2.1, q] at P
  refine (P ..).2 ((le_total 0 _).elim (fun l => points_mono c (le_add_of_nonneg_right l) m) fun l =>
    points_mono c (add_le_of_nonpos_right l) ((P ..).1 ((P ..).1 ?_)))
  rw [mulVec_mulVec, a, neg_mulVec, one_mulVec]; exact neg_mem m

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))]

variable (n) in
def acting (a : 𝓞 (Fld n)) : Matrix (Fin n) (Fin n) ℤ := toInt (coords n).vec (a • 1)

theorem acts_view (f : c.IsFixed) (z : c.z = 0) (m : h ∈ linearGL n) : Acts (view c h) (coords n).vec := fun a o =>
  ⟨_, isInt_mult (b := .mk0 (a : Fld n) (by simpa using o)) rfl, conj_mult m _ ▸ (keeps_mult f z (a := a) rfl).conj _⟩

theorem cast_mul {S : Type} [CommRing S] (A B : Matrix (Fin n) (Fin n) ℤ) : (A * B).map (Int.cast (R := S)) = A.map Int.cast * B.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom S)

theorem exists_commute {S : Type} [CommRing S] [CharZero S] (g : GL (Fin n) S) (h : ∀ a, ∃ B : Matrix _ _ ℤ, g.1 * B.map Int.cast = (acting n a).map Int.cast * g.1) :
    ∃ K : GL (Fin n) ℤ, ∀ a, Commute (g.1 * K.1.map Int.cast) ((acting n a).map Int.cast) := by
  choose B e using h
  have inj {X Y : Matrix (Fin n) (Fin n) ℤ} (k : g.1 * X.map Int.cast = g.1 * Y.map Int.cast) : X = Y := map_injective Int.cast_injective (g.mul_right_inj.1 k)
  let ρ : 𝓞 (Fld n) →+* Matrix (Fin n) (Fin n) ℤ := .mk' ⟨⟨B, inj (by simp [e, acting])⟩, fun a b => inj (by
    rw [cast_mul, ← mul_assoc, e, e, mul_assoc, e, ← mul_assoc, ← cast_mul]; simp [acting, ← map_mul, smul_smul, mul_comm])⟩ fun a b => inj (by
    change _ * (B _).map _ = _ * (B a + B b).map _
    simp [Matrix.map_add, mul_add, e, acting, add_smul, add_mul])
  obtain ⟨E, k⟩ : ∃ E : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ), ∀ a v, E (a • v) = B a *ᵥ E v := by
    let : Module (𝓞 (Fld n)) (Fin n → ℤ) := .compHom _ ρ
    have : Module.Finite (𝓞 (Fld n)) (Fin n → ℤ) := .of_restrictScalars_finite ℤ ..
    have : Module.IsTorsionFree (𝓞 (Fld n)) (Fin n → ℤ) := .of_smul_eq_zero fun a v o => or_iff_not_imp_left.2 fun z => by
      obtain ⟨N, z, b, e⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) a).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero z)
      exact (smul_eq_zero (r := N)).1 (by rw [← algebraMap_smul (𝓞 (Fld n)), e, mul_comm, mul_smul, o, smul_zero]) |>.resolve_left z
    have r := Module.finrank_mul_finrank ℤ (𝓞 (Fld n)) (Fin n → ℤ)
    rw [RingOfIntegers.rank, Module.finrank_fin_fun, mul_comm] at r
    let E := LinearEquiv.ofFinrankEq (R := 𝓞 (Fld n)) (Fin (frank n) → 𝓞 (Fld n)) (Fin n → ℤ)
      (by rw [Module.finrank_fin_fun]; exact Nat.eq_of_mul_eq_mul_right (fieldDegree_pos n) ((fieldRank_mul_finrank n).trans r.symm))
    exact ⟨E, E.map_smul⟩
  let K : (Fin n → ℤ) ≃ₗ[ℤ] Fin n → ℤ := ((coords n).vec.symm.trans E).toIntLinearEquiv
  obtain ⟨U, u⟩ : IsUnit (LinearMap.toMatrix' K.1) := mulVec_surjective_iff_isUnit.1 fun v => ⟨K.symm v, by simp⟩
  refine ⟨U, fun a => ?_⟩
  have : U.1 * acting n a = B a * U.1 := mulVec_injective <| funext <| (coords n).vec.surjective.forall.2 fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, acting, FormsAsCovers.Tube.scalar_mulVec]; simp [u, K, k]
  rw [commute_iff_eq, mul_assoc, ← cast_mul, this, cast_mul, ← mul_assoc, e, mul_assoc]

theorem view_join (g k) : densityTime (view c (h * reframe (Chain.join g k))) σ = densityTime (view c h) (σ + position (reframe (Chain.join g k))) := by
  rw [view_reframe, ← densityTime_join g k, smul_inv_smul]
  simp [position, reframe, ← map_inv, Chain.join, absDet_joinGL g ⟨k, rfl⟩, sub_eq_add_neg]

variable [RankOne n]

instance instSubsingletonFinFrank : Subsingleton (Fin (frank n)) := RankOne.out n ▸ inferInstance

theorem exists_parts (m : h ∈ linearGL n) : ∃ b g k, h = multGL n b * reframe (Chain.join g k) := by
  obtain ⟨H, rfl⟩ := (reframe (n := n)).surjective h
  obtain ⟨g, γ, _, ⟨k, rfl⟩, e⟩ := exists_joinGL_mul H⁻¹
  obtain ⟨K, comm⟩ := exists_commute γ⁻¹ fun a => by
    obtain rfl | z := eq_or_ne a 0
    · exact ⟨0, by simp [acting]⟩
    obtain ⟨b, o⟩ : IsUnit (a : Fld n) := by simpa
    have i := isInt_mult o
    have C : Commute H⁻¹ (reframe.symm (multGL n b)) := by simpa using Commute.map (mem_linearGL.1 m b) reframe.symm
    have int (v) : ∃ w, diag w = rat ((γ.1 * (acting n a).map Int.cast * γ⁻¹.1) *ᵥ fun i => ((v : Fin n → ℤ) i : ℚ)) := exists_diag (by
      have : ratGL γ * reframe.symm (multGL n b) * ratGL γ⁻¹ = (Chain.join g k)⁻¹ * reframe.symm (multGL n b) * Chain.join g k := by
        rw [map_inv, mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, Chain.join, ← e, ← C.eq, e]; group
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← rationalGL_mulVec, acting, ← i.rat, ← rationalGL_mulVec, ← diag_eq, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul,
        ← Units.val_mul, this, Units.val_mul, Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, finite_mulVec]
      exact mulVec_mem_of_integral (fun i j => (k⁻¹.1 i j).2) (i.mem (by
        rw [finite_mulVec]; exact mulVec_mem_of_integral (fun i j => (k.1 i j).2) (finite_diag_mem v))))
    choose B k using fun j => int (Pi.single j 1)
    refine ⟨(of B)ᵀ, (Units.inv_mul_eq_iff_eq_mul γ).2 ?_⟩
    rw [← mul_assoc]; ext i j
    simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (rat_injective (diag_eq.symm.trans (k j))) i
  let δ := γ⁻¹ * GeneralLinearGroup.map (Int.castRingHom ℚ) K
  have lin : reframe (ratGL δ) ∈ linearGL n := reframe_mem fun a => by
    convert (comm a).map (algebraMap ℚ 𝔸).mapMatrix using 1
    · rfl
    · ext i j : 1; exact (map_intCast (algebraMap ℚ 𝔸) _).symm
  obtain ⟨q, eq⟩ : ∃ q, reframe (ratGL δ) = ratGL q := ⟨(coords n).mat * δ * (coords n).mat⁻¹, by simp [reframe]⟩
  rw [eq, rationalGL_mem_linearGL, mem_linearIn, multIn_rat] at lin
  obtain ⟨b, o⟩ : ∃ b, q.1 = mult n b := by
    obtain ⟨y, k⟩ := (restrictionCoordinates n).surjective (q.1 *ᵥ restrictionCoordinates n 1)
    refine ⟨y 0, mulVec_injective <| funext <| (restrictionCoordinates n).surjective.forall.2 fun x => ?_⟩
    rw [show x = x 0 • 1 by ext i; simp [Subsingleton.elim i 0], mult_restrictionCoordinates, ← mult_restrictionCoordinates, mulVec_mulVec, lin, ← mulVec_mulVec, ← k, mult_restrictionCoordinates]
    congr 1; ext i; simp [Subsingleton.elim i 0, mul_comm]
  have := HasField.neZero n
  have z : b ≠ 0 := fun z => q.ne_zero (by rw [o, z, map_zero])
  refine ⟨.mk0 b z, (g * GeneralLinearGroup.map (Int.castRingHom _) K)⁻¹, (k * GeneralLinearGroup.map (Int.castRingHom _) K)⁻¹, ?_⟩
  have J : ratGL (GeneralLinearGroup.map (Int.castRingHom ℚ) K) = Chain.join (.map (Int.castRingHom _) K) (.map (Int.castRingHom _) K) :=
    Units.ext (Matrix.ext fun i j => map_intCast (algebraMap ℚ 𝔸) _)
  rw [multGL_eq, show unitsMulGL n (.mk0 b z) = q from Units.ext ((val_unitsMulGL ..).trans o.symm), ← eq, ← map_mul, ← GraphBandOrders.join_inv, Chain.join, map_mul _ k, ← joinGL_mul, map_mul ratGL, J,
    ← inv_inv H, e, map_inv ratGL, Chain.join]
  congr 1; group

theorem densityTime_view (f : c.IsFixed) (m : h ∈ linearGL n) (σ) : densityTime (view c h) σ = graph c (σ + position h) := by
  obtain ⟨b, g, k, rfl⟩ := exists_parts m
  have s : Same (view (multGL n b • c) (multGL n b * 1)) (view c (multGL n b * 1)) := (f.same b).smul _
  rw [view_smul, mul_one] at s
  rw [view_join, ← densityTime_same s, position, position, map_mul, absDet_multGL, one_mul]; rfl

variable [IsGauss (Fld n)]

variable (n) in
theorem exists_square : ∃ R : GL (Fin n) ℝ, |R.1.det| = 1 ∧ (∀ c : Chain n, c.IsFixed →
    Turns ((Chain.join R 1)⁻¹ • view c 1) ∧ Turns ((Chain.join R 1)⁻¹ • view c 1).mirror) ∧
    (n = 2 → ∃ i, i * i = -1 ∧ (acting n i).map Int.cast * R.1 = R.1 * quarter n) := by
  have d := fieldRank_mul_finrank n
  rw [RankOne.out n, one_mul] at d
  obtain e | ⟨e, i, sq⟩ := IsGauss.exists_root (Fld n) <;> obtain rfl := e.symm.trans d
  · have k (c : Chain 1) : Turns c := ⟨fun _ => by simp [show quarter 1 = 0 by ext; simp [quarter]], 1, .inl rfl, by simp⟩
    exact ⟨1, by simp, fun _ _ => ⟨k _, k _⟩, by simp⟩
  obtain ⟨b, o⟩ : IsUnit (i : Fld 2) := by simpa using show i ≠ 0 by rintro rfl; simp at sq
  have int : IsInt _ (acting 2 i) := isInt_mult o
  have S : acting 2 i * acting 2 i = -1 := by simp [acting, ← map_mul, smul_smul, sq]
  generalize hM : acting 2 i = M at S int
  obtain ⟨R, det, comm⟩ : ∃ R : Matrix (Fin 2) (Fin 2) ℝ, |R.det| = 1 ∧ M.map Int.cast * R = R * quarter 2 := by
    have p : (M 0 0 * M 0 0 + M 0 1 * M 1 0 : ℝ) = -1 := by simpa [Matrix.mul_apply] using congrArg (Int.cast (R := ℝ)) (congrFun₂ S 0 0)
    have q : (M 1 0 * M 0 0 + M 1 1 * M 1 0 : ℝ) = 0 := by simpa [Matrix.mul_apply] using congrArg (Int.cast (R := ℝ)) (congrFun₂ S 1 0)
    have z : (M 1 0 : ℝ) ≠ 0 := fun z => by nlinarith [z ▸ p]
    refine ⟨(√|(M 1 0 : ℝ)|)⁻¹ • !![(1 : ℝ), M 0 0; 0, M 1 0], by rw [det_smul]; simp [abs_ne_zero.2 z], ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [quarter, Matrix.mul_apply, p, q]
  let G := GeneralLinearGroup.mkOfDetNeZero R (abs_pos.1 (det ▸ one_pos))
  refine ⟨G, det, fun c f => ?_, fun _ => ⟨i, sq, hM ▸ comm⟩⟩
  let J := (Chain.join G 1)⁻¹ * reframe.symm (multGL 2 b) * Chain.join G 1
  have same : Same (J • (Chain.join G 1)⁻¹ • view c 1) ((Chain.join G 1)⁻¹ • view c 1) := by
    convert ((f.same b).smul (1 * ratGL (coords 2).mat)⁻¹).smul (Chain.join G 1)⁻¹ using 1
    · simp only [view, smul_smul, J, reframe, MulAut.conj_symm_apply]; congr 1; group
    · rfl
  have re : (realGL J).1 = quarter 2 := by
    simp only [J, map_mul, map_inv, Chain.join, realGL_joinGL, Units.val_mul, mul_assoc, Units.inv_mul_eq_iff_eq_mul]
    exact .trans (congrArg (fun A : Matrix _ _ 𝔸 => A.map Prod.fst * R) int) comm
  have fin : (finiteGL J).1 = M.map Int.cast := by
    simp only [J, map_mul, map_inv, Chain.join, finiteGL_joinGL, map_one, inv_one, one_mul, mul_one]
    exact congrArg (fun A : Matrix _ _ 𝔸 => A.map Prod.snd) int
  have val (i j) : J.1 i j = (quarter 2 i j, (M i j : 𝔸f)) := Prod.ext (congrFun₂ re i j) (congrFun₂ fin i j)
  obtain ⟨T, sq⟩ := turns_of_same S val same
  have one : absDet J = 1 := by rw [map_mul, map_mul, int.absDet, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have inv : J⁻¹.1 = -J.1 := Units.inv_eq_of_mul_eq_one_right (by rw [mul_neg, sq, neg_neg])
  refine ⟨T, (turns_of_same (M := -Mᵀ) (by simp [← transpose_mul, S]) (fun i j => ?_) (smul_mirror one ▸ same.mirror)).1⟩
  rw [val_dualGL, inv]; simp [val, quarter]

variable (n) in
@[irreducible] def squareFrame : GL (Fin n) 𝔸 := ratGL (coords n).mat * Chain.join (exists_square n).choose 1

def square (c : Chain n) : Chain n := (squareFrame n)⁻¹ • c

theorem square_eq : square c = (Chain.join (exists_square n).choose 1)⁻¹ • view c 1 := by rw [square, squareFrame, view, one_mul, _root_.mul_inv_rev, mul_smul]
theorem turns (f : c.IsFixed) : Turns (square c) := square_eq (c := c) ▸ ((exists_square n).choose_spec.2.1 c f).1
theorem turns_mirror (f : c.IsFixed) : Turns (square c).mirror := square_eq (c := c) ▸ ((exists_square n).choose_spec.2.1 c f).2

theorem densityTime_square : densityTime (square c) = graph c := by
  ext σ; rw [square_eq, ← densityTime_join (exists_square n).choose 1, smul_inv_smul, (exists_square n).choose_spec.1, log_one, sub_zero]; rfl

theorem absDet_squareFrame : absDet (squareFrame n) = 1 := by
  rw [squareFrame, map_mul, absDet_rationalGL, one_mul, Chain.join, absDet_joinGL _ ⟨1, rfl⟩, (exists_square n).choose_spec.1]

@[simp] theorem square_z : (square c).z = c.z := smul_z ..
@[simp] theorem square_mirror_z : (square c).mirror.z = c.mirror.z := by rw [Chain.z, square, mirror_anomaly _ two_ne_zero, absDet_squareFrame, one_mul]; rfl

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
variable (n) in
theorem le_two : n ≤ 2 := by have := fieldRank_mul_finrank n; have := IsGauss.exists_root (Fld n); rw [RankOne.out n] at *; grind

end GraphBandOrders

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n]

theorem graph_smul (f : c.IsFixed) (m : h ∈ linearGL n) (σ) : graph (h • c) (σ + position h) = graph c σ := by
  rw [← densityTime_view (f.smul m) m]; exact congrArg (densityTime · σ) (by simpa using view_smul (g := h) (h := 1))

theorem graph_position (f : c.IsFixed) (m : h ∈ linearGL n) (s : Stays (view c h)) : graph c (position h) = duration (view c h) := by
  rw [← densityTime_zero s, densityTime_view f m, zero_add]

theorem exists_frame (f : c.IsFixed) (z : graph c σ ≠ 0) : ∃ h ∈ linearGL n, position h = σ ∧ Stays (view c h) := by
  obtain ⟨t, m⟩ := densityTime_ne_zero.1 z
  obtain ⟨g, det, e⟩ := exists_stays m
  obtain ⟨K, comm⟩ := exists_commute g fun a => exists_int (by
    rintro _ ⟨v, rfl⟩
    obtain rfl | z := eq_or_ne a 0
    · exact ⟨0, by simp [acting]⟩
    obtain ⟨b, i, k⟩ := acts_view f (view_z.symm.trans m.1) (one_mem _) a z
    obtain ⟨x, p, q, r⟩ := e.ge ⟨v, rfl⟩
    rw [Chain.group_of_mem _ m.2.1] at p
    refine e.le ⟨_, Chain.group_of_mem _ m.2.1 ▸ k _ (atomic_radius _ m.2.1) x p, ?_, i.mem r⟩
    rw [real_mulVec, q, realMap_apply, mulVec_mulVec, i]; rfl)
  let G := g * GeneralLinearGroup.map (Int.castRingHom ℝ) K
  have s : Stays (view c (1 * reframe (Chain.join G 1))) := by rw [view_reframe]; exact stays_join m.1 m.2.1 (e.trans (spanOf_unit (isUnits_det_units K)).symm)
  refine ⟨_, mul_mem (one_mem _) (reframe_mem fun a => ?_), ?_, s⟩
  · refine Matrix.ext fun i j => Prod.ext ?_ ?_
    · simpa only [Matrix.mul_apply (M := (Chain.join G 1).1), Matrix.mul_apply (N := (Chain.join G 1).1), Prod.fst_sum] using! congrFun₂ (comm a) i j
    · simp [Matrix.mul_apply, Prod.snd_sum, Chain.join, joinGL, Matrix.one_apply]
  have : |(K.1.map (Int.cast (R := ℝ))).det| = 1 := by rw [← Int.cast_det]; exact mod_cast Int.isUnit_iff_abs_eq.1 (isUnits_det_units K)
  have : |G.1.det| = |g.1.det| := by rw [Units.val_mul, det_mul, abs_mul]; exact (congrArg _ this).trans (mul_one _)
  simp [position, reframe, ← map_inv, Chain.join, absDet_joinGL G (one_mem _), this, det, -log_abs]

theorem isFinite_of_graph (f : c.IsFixed) (z : graph c σ ≠ 0) : IsFinite c := have ⟨_, _, _, s⟩ := exists_frame f z; s.sharp_view

variable [IsGauss (Fld n)] [NeZero n]

theorem hasSum_graph (f : c.IsFixed) (z : IsFinite c) {F : SchwartzMap (Euc (Fin n)) ℝ} {g} (p : IsPair F g) (a : F 0 = 0) (b : g 0 = 0) :
    HasSum (fun σ => graph c σ * theta F σ (angle (square c) σ)) (c.G (squareFrame n • Test.cell F 0 1)) := by
  have := (turns f).hasSum (turns_mirror f) (by simpa [IsFinite] using z) p a b
  rwa [densityTime_square, show (square c).G (Test.cell F 0 1) = c.G (squareFrame n • Test.cell F 0 1) by simp [square, smul_G, a, p.integral_cell, b]] at this

end
end FormsAsCovers.Graph
