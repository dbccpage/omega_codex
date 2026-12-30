import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.Basic

noncomputable section
namespace SteinbergForms.Legs.Heights
open NumberField Abelian CM Matrix Filter Topology Theta Maass
open GaussianFoundations (Lin World)
open GaussianFoundations.Ideles (Place pnorm)
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {P : Prime} {Q : QPlace} {S T : Matrix I I Qbar}

variable (Q S) in
def IsInt : Prop := ∀ i j, Q.v (S i j) ≤ 1

omit [Fintype I] in
theorem isInt_one : IsInt Q (1 : Matrix I I Qbar) := fun i j => by rw [one_apply]; split <;> simp
theorem IsInt.mul (h : IsInt Q S) (k : IsInt Q T) : IsInt Q (S * T) := Q.v.integer.matrix.mul_mem h k

omit [Fintype I] [DecidableEq I] in
theorem IsInt.exists_map (h : IsInt Q S) : ∃ T : Matrix I I Q.v.integer, T.map Q.v.integer.subtype = S := ⟨fun i j => ⟨_, h i j⟩, rfl⟩

theorem IsInt.det (h : IsInt Q S) : Q.v S.det ≤ 1 := by obtain ⟨T, rfl⟩ := h.exists_map; exact Q.v.integer.subtype.map_det T ▸ T.det.2

theorem IsInt.det_eq (h : IsInt Q S) (k : IsInt Q T) (e : S * T = 1) : Q.v S.det = 1 :=
  eq_one_of_one_le_mul_left h.det k.det (by rw [← map_mul, ← det_mul, e]; simp)

theorem IsInt.exists_inv (h : IsInt Q S) (l : 1 ≤ Q.v S.det) : ∃ T, IsInt Q T ∧ T * S = 1 := by
  obtain ⟨T, rfl⟩ := h.exists_map
  refine ⟨T⁻¹.map Q.v.integer.subtype, fun i j => (T⁻¹ i j).2, ?_⟩
  rw [← Matrix.map_mul, T.nonsing_inv_mul ((Valuation.integer.integers Q.v).isUnit_of_one' (congr(Q.v $(Q.v.integer.subtype.map_det T)).trans (h.det.antisymm l)))]; simp

theorem _root_.SteinbergForms.Legs.Prime.Has.integral (h : P.Has Q) {x} : P.Integral x → Q.v x ≤ 1
  | ⟨_, n, i⟩ => (le_mul_of_one_le_left' (not_lt.1 (mt (h.mem_iff _).2 n))).trans (Q.v.map_mul .. ▸ Q.v_le_of_isIntegral i)

theorem _root_.SteinbergForms.Legs.Prime.Has.le_of_norm (h : P.Has Q) {K : Type} [Field K] [NumberField K] (i : K →+* Qbar) {x y : K}
    (l : ‖algebraMap K ((P.under i).adicCompletion K) x‖ ≤ ‖algebraMap K ((P.under i).adicCompletion K) y‖) : Q.v (i x) ≤ Q.v (i y) := by
  obtain rfl | z := eq_or_ne y 0
  · simpa using l
  obtain ⟨a, b, e⟩ := (P.under i).exists_primeCompl_mul_eq_of_integer (x / y) (by
    rw [map_div₀, ← (P.under i).valuedAdicCompletion_eq_valuation' x, ← (P.under i).valuedAdicCompletion_eq_valuation' y]
    exact div_le_one_of_le₀ (Valued.toNormedField.norm_le_iff.1 l) zero_le)
  rw [← div_le_one (by simpa [pos_iff_ne_zero]), ← map_div₀, ← map_div₀]
  exact h.integral ⟨_, b.2, by convert Ordinary.isIntegral_map i a; exact (mul_comm ..).trans ((i.map_mul ..).symm.trans (congrArg i e))⟩

variable [Datum] {α : Type} [Finite α] {w δ : ℝ} {B B' : GL (Fin n) Qbar} {g k : (Full D)ˣ} {N : ℕ}

theorem isInt_block {S} (h : ∀ w, IsInt Q (S w)) : IsInt Q (block S) := fun i j => by rw [block, of_apply]; split; exacts [h .., by simp]

theorem exists_complement (b : IsInt Q B.1) (b' : IsInt Q B⁻¹.1) {ξ : Fin n → Qbar} (int : ∀ j, Q.v (ξ j) ≤ 1) (one : B.1 0 ⬝ᵥ ξ = 1) {d : Mat Qbar} (h : IsInt Q d)
    (kills : ∀ i, Q.v ((d *ᵥ ξ) i / Q.p) ≤ 1) (l : Q.v Q.p ≤ Q.v d.det) :
    ∃ U T c, IsInt Q U ∧ IsInt Q T ∧ U * T = 1 ∧ c 0 = (Q.p : Qbar) ∧ U * d = updateCol 1 0 c * B.1 := by
  have p : (Q.p : Qbar) ≠ 0 := mod_cast Q.prime.ne_zero
  let c := Function.update (-(B.1 *ᵥ ξ)) 0 Q.p
  let T := (d * B⁻¹.1).updateCol 0 fun i => (d *ᵥ ξ) i / Q.p
  have e : T * (updateCol 1 0 c * B.1) = d := by
    rw [← mul_assoc, ← Units.eq_mul_inv_iff_mul_eq, mul_updateCol, mul_one, updateCol_idem]
    have : d *ᵥ ξ = (d * B⁻¹.1) *ᵥ B.1 *ᵥ ξ := by rw [mulVec_mulVec, Units.inv_mul_cancel_right]
    change (B.1 *ᵥ ξ) 0 = 1 at one
    simp only [T, c, this]; generalize d * B⁻¹.1 = S, B.1 *ᵥ ξ = z at one
    convert S.updateCol_eq_self 0 with i
    simp [mulVec, dotProduct, Fin.sum_univ_succ, one, p]
  have t : IsInt Q T := fun i j => by simp only [T, updateCol_apply]; split; exacts [kills i, h.mul b' i j]
  obtain ⟨U, u, inv⟩ := t.exists_inv (by
    rwa [← e, det_mul, det_mul, map_mul, map_mul, b.det_eq b' B.mul_inv, ← cramer_apply 1, cramer_one, mul_one, show (1 : Module.End Qbar _) c 0 = Q.p by simp [c],
      le_mul_iff_one_le_left (Q.v.pos_iff.2 p)] at l)
  exact ⟨U, T, c, u, t, inv, by simp [c], by rw [← e, ← mul_assoc, inv, one_mul]⟩

theorem _root_.SteinbergForms.Legs.Neighbour.norm_reducedNorm_neighbour (h : Neighbour P B k B') : ‖reducedNorm₂ (Addr.fin (P.under baseFieldEmbedding₂) (Finset.notMem_empty _) k.1)‖ = P.p := by
  have : Away.inf (reducedNorm₂ k.1) = 1 := inf_ext fun w => (cmTwist w).injective <| by
    rw [← val_realSplit (B := D), ← Split.det_mat, show (realSplit D ∅ w).mat k.1 = 1 from congrFun h.real w]; simp
  have e : (Away.idele (unitReducedNorm k)).1 = Away.adele (reducedNorm₂ k.1) := by simp [Away.val_idele, FullAdeleRing.idem]
  rw [← h.modulus, SteinbergForms.modulus, MonoidHom.comp_apply, MonoidHom.comp_apply, GaussianFoundations.Ideles.inorm_eq, e, ← Away.inf_apply, this, map_one, one_mul,
    finprod_eq_single _ (P.under baseFieldEmbedding₂), Addr.reducedNorm_finiteComponent, Away.fin_apply]
  intro v n; rw [← Away.fin_apply (Finset.notMem_empty v), ← Addr.reducedNorm_finiteComponent, h.away v _ n]; simp

theorem eventually_norm_reducedNorm_eq (k : (Full D)ˣ) (v h) : ∀ᶠ q in divisible, ∀ y, y - k.1 ∈ Adelic.multiples D ∅ q → ‖reducedNorm₂ (Addr.fin v h y)‖ = ‖reducedNorm₂ (Addr.fin v h k.1)‖ := by
  have z := norm_ne_zero_iff.2 ((k.isUnit.map (Addr.fin v h)).map reducedNorm₂).ne_zero
  obtain ⟨r, p, ball⟩ := Metric.isOpen_iff.1 ((IsUltrametricDist.isOpen_sphere 0 z).preimage (continuous_reducedNorm₃.comp (Alg.coords (B := D) (R := v.adicCompletion F)).symm.continuous))
    (Alg.coords (Addr.fin v h k.1)) (by simp)
  obtain ⟨j, l⟩ := exists_pow_lt_of_lt_one p ((FinitePlace.norm_lt_one_iff_mem F v _).2 v.asIdeal.absNorm_mem)
  filter_upwards [eventually_dvd (pow_pos (GaussianFoundations.Ideles.one_lt_pnorm v).pos j)] with q d y m
  have := Addr.mem_multiples_iff_fin.1 (Addr.multiples_le d.2 m) v h
  rw [map_sub, map_sub] at this
  simpa using ball (mem_ball_iff_norm.2 (this.trans_lt (by simpa using l)))

theorem eventually_isInt : ∀ᶠ Q in large, ∀ d ∈ lattice 1, ∀ w, IsInt Q (matrixRepAtInfinitePlace w d) := by
  obtain ⟨s, e⟩ := Submodule.IsLattice.fg (A := ℚ) (M := lattice 1)
  filter_upwards [s.eventually_all.2 fun d _ => eventually_all.2 fun i : Ix => eventually_v_le (matrixRepAtInfinitePlace i.1.1 d i.1.2 i.2)] with Q h d m w i j
  exact (e ▸ Submodule.span_le.2 fun d m => h d m ((w, i), j) :
    lattice 1 ≤ (Q.v.integer.toAddSubgroup.comap ((entryAddMonoidHom _ i j).comp (matrixRepAtInfinitePlace w).toAddMonoidHom)).toIntSubmodule) m

theorem Fine.leAt_inv {a : α → D × ℝ} (f : Fine g a N) {d : D} {p : ℕ} {y} (m : y ∈ Adelic.multiples D ∅ N) (e : Alg.of FullAdeleRing d * k.1 = 1 + p • y) (z : d ≠ 0) (p0 : p ≠ 0)
    {φ : D →ₗ[ℚ] D} (h : ∀ a, φ a = a * d⁻¹) : LeAt p ((CM.lattice (k * g)).map (φ.restrictScalars ℤ)) (CM.lattice g) := by
  obtain ⟨r, one, le⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := .span {(p : ℤ)}) (N := (CM.lattice g).map (.mulRight ℤ d))
    (Submodule.IsLattice.fg (A := ℚ) (M := CM.lattice (k * g))) le_rfl fun b i => by
      obtain ⟨b, rfl⟩ : ∃ c, p • c = b := ⟨(p : D)⁻¹ * b, by simp [p0]⟩
      obtain ⟨c, t⟩ := exists_torsion g (Alg.of FullAdeleRing b * (k * g).1)
      rw [mem_lattice, map_nsmul, smul_mul_assoc] at i
      have j : Alg.of FullAdeleRing (p • c) * g.1 ∈ integers := by simpa only [smul_sub, sub_add_cancel, map_nsmul, smul_mul_assoc] using add_mem (nsmul_mem t p) i
      refine Submodule.mem_sup.2 ⟨_, ⟨p • c, j, rfl⟩, _, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (?_ : b - c * d ∈ _), by simp [mul_sub, mul_assoc]⟩
      rw [mem_lattice]; convert neg_mem (add_mem t (f.lattice y m _ j)) using 1
      rw [map_sub, sub_mul, map_mul, Units.val_mul, mul_assoc, ← mul_assoc (Alg.of FullAdeleRing d), e, map_nsmul]
      simp only [mul_assoc, Units.mul_inv_cancel_left, add_mul, mul_add, one_mul, smul_mul_assoc, mul_smul_comm]; abel
  rintro _ ⟨b, i, rfl⟩
  obtain ⟨c, j, q : c * d = r • b⟩ := le (Submodule.smul_mem_pointwise_smul b r _ i)
  obtain ⟨t, one⟩ := Ideal.mem_span_singleton.1 one
  refine ⟨r.natAbs, Int.isCoprime_iff_nat_coprime.1 (⟨1, -t, by linarith⟩ : IsCoprime r p), (Submodule.Quotient.mk_eq_zero _).2 (?_ : r.natAbs • φ b ∈ _)⟩
  rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, h, ← smul_mul_assoc r, ← q, mul_inv_cancel_right₀ z]; exact zsmul_mem j _

theorem _root_.SteinbergForms.Legs.Neighbour.exists_frame (h : Neighbour P B k B') (has : P.Has Q) (b : IsInt Q B⁻¹.1) : ∃ S : Matrix Ix Ix Qbar, S.mulVec.Injective ∧
    (∀ i j, Q.v (S i j - axes B i j) ≤ Q.v Q.p) ∧ ∃ c, ∀ i j, j.1 = column → S i j = c * axes B' i j := by
  obtain ⟨c, near⟩ := h.near
  have near (j) : Q.v (c * B'.1 0 j - B.1 0 j) ≤ Q.v Q.p := by
    rw [← div_le_one (Q.v.pos_iff.2 (Nat.cast_ne_zero.2 Q.prime.ne_zero)), ← map_div₀, has.p_eq]; exact has.integral (near j)
  have unit : IsUnit (B.1.updateRow 0 (c • B'.1 0)).det := isUnit_iff_ne_zero.2 fun z => by
    have l : Q.v (((c • B'.1 0 - B.1 0) ᵥ* B⁻¹.1) 0) ≤ Q.v Q.p := 
      Q.v.map_sum_le (s := .univ) (f := fun j => (c * B'.1 0 j - B.1 0 j) * B⁻¹.1 j 0) fun j _ => (Q.v.map_mul ..).trans_le (mul_le_of_le_of_le_one (near j) (b j 0))
    have z := mul_eq_zero_of_left z B⁻¹.1.det
    rw [← det_mul, updateRow_mul, B.mul_inv, ← cramer_transpose_apply, transpose_one, cramer_one, Module.End.one_apply] at z
    rw [sub_vecMul, Pi.sub_apply, z, ← mul_apply_eq_vecMul, B.mul_inv] at l
    exact Q.v_lt.not_ge (by simpa using l)
  refine ⟨axes (B.1.updateRow 0 (c • B'.1 0)), (polarised ∅ 1 (.mk'' _ unit)).injective, fun i j => ?_, c, fun i j e => by simp +contextual [axes, e]⟩
  simp only [axes, of_apply]; split_ifs <;> simp [updateRow_apply]; split <;> simp [*]

theorem _root_.SteinbergForms.Legs.Neighbour.level (h : Neighbour P B k B') (z : N ≠ 0) (l : N < P.p.1) : k⁻¹.1 - 1 ∈ Adelic.multiples D ∅ N :=
  Addr.mem_multiples_iff_fin.2 fun v n => by
    obtain rfl | e := eq_or_ne v (P.under baseFieldEmbedding₂)
    · have := (FinitePlace.norm_eq_one_iff_notMem F (P.under baseFieldEmbedding₂) N).2
        ((P.under baseFieldEmbedding₂).isPrime.notMem_of_isCoprime_of_mem (Nat.coprime_of_lt_prime z l P.p.2).cast (by simpa using P.mem))
      rw [map_natCast, map_natCast] at this
      simpa [this] using Addr.mem_multiples_iff_fin.1 h.integral (P.under baseFieldEmbedding₂) n
    have := congr(Addr.fin v n $k.inv_mul)
    rw [map_mul, h.away v n e, mul_one] at this; simp [this]

theorem _root_.SteinbergForms.Legs.Neighbour.le_det (h : Neighbour P B k B') (has : P.Has Q) (inj : ∀ j, P.under j = P.under baseFieldEmbedding₂ → j = baseFieldEmbedding₂) :
    ∀ᶠ q in divisible, ∀ w d, Alg.of FullAdeleRing d - k⁻¹.1 ∈ Adelic.multiples D ∅ q → Q.v (if w = CM.place then Q.p else 1 : ℕ) ≤ Q.v (matrixRepAtInfinitePlace w d).det := by
  refine eventually_all.2 fun w => (eventually_norm_reducedNorm_eq k⁻¹ (P.under (embeddingAtInfinitePlace w)) (Finset.notMem_empty _)).mono fun q norm d m => ?_
  rw [det_eq_map_reducedNorm _ _ (matrixRepAtInfinitePlace_algebraMap w), ← map_natCast (embeddingAtInfinitePlace w)]; apply has.le_of_norm
  rw [← reducedNorm_of₂, ← Addr.fin_addr (Finset.notMem_empty _), norm _ m, map_natCast, eq_inv_of_mul_eq_one_left (a := reducedNorm₂ _) (b := reducedNorm₂ (Addr.fin _ (Finset.notMem_empty _) k.1))
    (by rw [← map_mul, ← map_mul, k.inv_mul, map_one, map_one]), norm_inv]
  split_ifs with o
  swap; · rw [h.away _ _ fun e => o (embeddingAtInfinitePlace_injective (inj _ e))]; simp
  rw [o, embeddingAtInfinitePlace_place, h.norm_reducedNorm_neighbour, ← h.degree]
  simpa using norm_le_of_mem (v := P.under baseFieldEmbedding₂) (x := Q.p) (by simpa [has.p_eq] using P.mem)

theorem exists_lie (b : IsInt Q B.1) (b' : IsInt Q B⁻¹.1) {ξ : Fin n → Qbar} (int : ∀ j, Q.v (ξ j) ≤ 1) (one : B.1 0 ⬝ᵥ ξ = 1) {d : InfinitePlace F → Mat Qbar}
    (h : ∀ w, IsInt Q (d w)) (kills : ∀ i, Q.v ((d place *ᵥ ξ) i / Q.p) ≤ 1) (l : ∀ w, Q.v (if w = CM.place then Q.p else 1 : ℕ) ≤ Q.v (d w).det) :
    ∃ U S, IsInt Q U ∧ Q.v U.det = 1 ∧ block d * U = axes B * S ∧ (∀ i, ∀ j ∈ long, Q.v (S i j) ≤ Q.v Q.p) ∧ ∀ i j, i ∉ long → S i j = (1 : Matrix Ix Ix Qbar) i j := by
  obtain ⟨U, T, c, u, t, inv, first, e⟩ := exists_complement b b' int one (h _) kills (by simpa using l place)
  have (w : InfinitePlace F) : ∃ U T, IsInt Q U ∧ IsInt Q T ∧ U * T = 1 ∧ U * d w = (if w = CM.place then updateCol 1 0 c else 1) * if w = CM.place then B.1 else 1 := by
    split_ifs with o
    · exact ⟨U, T, u, t, inv, o ▸ e⟩
    obtain ⟨U, i, e⟩ := (h w).exists_inv (by simpa [o] using l w)
    exact ⟨U, _, i, h w, e, by rw [e, mul_one]⟩
  choose U T u t inv e using this
  refine ⟨block U, block fun w => if w = CM.place then updateCol 1 0 c else 1, isInt_block u,
    (isInt_block u).det_eq (isInt_block t) (mul_eq_one_comm.1 (by simp only [block_mul, inv, block_one])), by simp only [axes_eq, block_mul, e], ?_, ?_⟩ <;>
    rintro ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩ m <;> simp only [block, of_apply, Matrix.ite_apply, updateCol_apply, one_apply, mem_long, Prod.mk.injEq] at m ⊢
  · obtain ⟨rfl, rfl⟩ := m; split_ifs <;> first | (exfalso; grind) | simp [first]
  clear * - m; grind

theorem precedes_neighbour {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (a : α → D × ℝ) (B) (p : 0 < w) (ratio : 1 ≤ modulus g) :
    Precedes W (conf W w a ∅ g B) (fun y : _ × _ => conf W w a ∅ (y.1 * g) y.2) fun P y => Neighbour P B y.1 y.2 := by
  obtain ⟨C, bound⟩ := exists_bounded (polarised ∅ 1 1) p (a · |>.2)
  obtain ⟨N, fine⟩ := exists_fine g a
  obtain ⟨l, l0, int⟩ := exists_multiples_le
  obtain ⟨o, o0, unit⟩ := exists_smul_multiples 1
  obtain ⟨p₁, good⟩ := large_iff.1 (eventually_isInt.and (eventually_all.2 fun i => eventually_all.2 fun j =>
    (eventually_v_le (B.1 i j)).and (eventually_v_le (B⁻¹.1 i j))))
  refine precedes W bound fun δ m => ?_
  obtain ⟨u, X, A, frame⟩ := exists_at (s := ∅) (g := g) (by simp) B a p m.1
  obtain ⟨h, h0, p₀, spec⟩ := Problem.Avoids.specialises X m.1 m.2.le
  refine ⟨u, X, A, frame, h, h0, ?_⟩
  filter_upwards [eventually_lt N, eventually_lt l, eventually_lt p₀, eventually_lt p₁, eventually_lt (l * N * o), eventually_under_inj baseFieldEmbedding₂] with
    P lN ll l₀ l₁ lo inj ⟨k, B'⟩ (h : Neighbour P B k B')
  obtain ⟨Q, has⟩ := P.exists_has
  have lev := h.level fine.pos.ne' lN
  rw [← has.p_eq] at lN l₀ l₁ lo
  obtain ⟨mats, b⟩ := good Q l₁
  obtain ⟨S, injS, close, line⟩ := h.exists_frame has (b · · |>.2)
  obtain ⟨Y, rfl, A', nb⟩ := At.exists_neighbour (h := 1) (by rwa [one_mul]) fine lN lev h.real (has.p_eq ▸ h.modulus) injS
  rw [one_mul, ← one_mul u] at A'
  refine ⟨Q, Y, 1, has, A'.gives W bound (.inr ⟨by grw [map_mul, h.modulus, ← ratio, ← P.p.2.one_le]; simp, line⟩),
    spec Q long Y l₀.le ⟨nb, fun i m j => ?_, frame ▸ close, ?_⟩⟩
  · rw [A.weight, A.weight, ite_eq_left (mem_long.1 m)]; split; exacts [le_rfl, inv_le_one_of_one_le₀ ratio]
  obtain ⟨q, ⟨q0, dvd⟩, mul, det⟩ := ((eventually_dvd l0.bot_lt).and ((eventually_mul_multiples 1 k.1 (mul_ne_zero Q.prime.ne_zero fine.pos.ne')).and
    (h.le_det has (inj h.degree)))).exists
  obtain ⟨d, approx⟩ := exists_sub_multiples q0.ne' k⁻¹.1
  obtain ⟨y, e⟩ : ∃ y, Alg.of FullAdeleRing d * k.1 - 1 = Q.p • y := ⟨Alg.of FullAdeleRing (Q.p : D)⁻¹ * _, by
    rw [← smul_mul_assoc, ← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ (mod_cast Q.prime.ne_zero), map_one, one_mul]⟩
  have my : y ∈ Adelic.multiples D ∅ N := (smul_mem_multiples Q.prime.ne_zero).1 (e ▸ by simpa [sub_mul] using mul _ approx)
  rw [sub_eq_iff_eq_add'] at e
  have cop := (Nat.coprime_of_lt_prime (mul_ne_zero (mul_ne_zero l0 fine.pos.ne') o0) lo Q.prime).symm
  have dk : (l * N * o) • (Alg.of FullAdeleRing d * k.1) ∈ Adelic.multiples D ∅ (l * N * 1) := by
    rw [mul_smul, smul_mem_multiples (mul_ne_zero l0 fine.pos.ne'), e, smul_add]; exact add_mem unit (nsmul_mem (nsmul_mem (Addr.multiples_le (one_dvd _) my) _) _)
  have d0 : d ≠ 0 := fun z => by simpa [z, Q.prime.ne_zero] using det place d approx
  generalize l * N * o = r at cop dk
  have md : d - 1 ∈ lattice 1 := by simpa [mem_lattice] using int (add_mem (Addr.multiples_le dvd approx) (h.level l0 ll))
  obtain ⟨ξ, ξi, one, kills⟩ := h.transversal
  obtain ⟨U, S, u, one, eq, small, rest⟩ := exists_lie (b · · |>.1) (b · · |>.2) (has.integral <| ξi ·) one (d := (matrixRepAtInfinitePlace · d))
    (fun w i j => by simpa using Q.v.map_add_le (mats _ md w i j) (isInt_one i j)) (fun i => by
      have := has.integral (kills (r • d) (by rw [mem_lattice, map_nsmul, smul_mul_assoc]; exact int (Addr.multiples_le (by simp) dk)) i)
      rw [map_nsmul, smul_mulVec] at this; simpa [Q.v_natCast_eq.2 cop, has.p_eq] using this) (det · d approx)
  rw [A.torus, A.lattice, A'.lattice, frame]
  refine ⟨_, block (matrixRepAtInfinitePlace · d⁻¹), U, S, fun _ => ⟨mulHom ∅ 1 d (.inl rfl), ?_, by simp [mat_mulHom]⟩,
    fun _ => ⟨mulHom ∅ 1 d⁻¹ (.inl rfl), fine.leAt_inv my e d0 Q.prime.ne_zero (by simp), by simp [mat_mulHom]⟩,
    by simp only [block_mul, ← map_mul, mul_inv_cancel₀ d0, map_one, block_one], u, one, eq, small, ?_⟩
  · simpa only [one_mul] using fine.leAt (h := 1) (k := k) (φ := (mulHom ∅ 1 d (.inl rfl)).map) (d := d) cop (by simp)
      (by rw [inv_one, Units.val_one, one_mul]; exact Addr.multiples_le (by simp) dk)
  rw [show S.toSquareBlockProp (· ∉ long) = 1 from Matrix.ext fun i j => (rest i j i.2).trans (by simp only [one_apply, Subtype.val_inj]), det_one, map_one]

end SteinbergForms.Legs.Heights
