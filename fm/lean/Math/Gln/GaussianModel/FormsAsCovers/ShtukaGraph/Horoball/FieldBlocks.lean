import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.PlaceOnBand
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.GraphOrders

namespace FormsAsCovers.Graph.Horoball
open Grand Grand.𝔸 Grand.Chain Set Tube NumberField IsDedekindDomain
open Matrix hiding vec diag
noncomputable section
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {B : Blocks n (frank n)} {i : Fin (frank n)} {c c' : Chain n} {a : 𝓞 (Fld n)} {b : (Fld n)ˣ}
  {h H : GL (Fin n) 𝔸} {g : GL (Fin n) ℝ} {π : B.field} {A : Matrix (Fin n) (Fin n) ℤ}

variable (n) in
def scalar : 𝓞 (Fld n) →+* Matrix (Fin n) (Fin n) ℤ := (toInt (coords n).vec).comp (algebraMap _ _)

theorem scalar_eq : scalar n a = toInt (coords n).vec (a • 1) := congrArg (toInt _) (Algebra.algebraMap_eq_smul_one a)

theorem scalar_restrictionIndexEquiv (p q) : scalar n a (restrictionIndexEquiv n p) (restrictionIndexEquiv n q) = if p.1 = q.1 then Algebra.leftMulMatrix (coords n).basis a p.2 q.2 else 0 := by
  have e : (coords n).vec (Pi.single q.1 ((coords n).basis q.2)) = Pi.single (restrictionIndexEquiv n q) 1 := funext <| (restrictionIndexEquiv n).surjective.forall.2 fun r => by
    rw [Coords.vec_restrictionIndexEquiv]
    by_cases e : r.1 = q.1 <;> simp [Pi.single_apply, Prod.ext_iff, e, Finsupp.single_apply, eq_comm (a := q.2)]
  have := congrFun (Tube.scalar_mulVec (e := (coords n).vec) a (Pi.single q.1 ((coords n).basis q.2))) (restrictionIndexEquiv n p)
  rw [e, mulVec_single_one, ← scalar_eq, Coords.vec_restrictionIndexEquiv] at this
  exact this.trans (by by_cases e : p.1 = q.1 <;> simp [e, Algebra.leftMulMatrix_eq_repr_mul])

variable (B) in
structure Fits : Prop where
  blk (p) : B.blk (restrictionIndexEquiv n p) = p.1
  exists_eq : ∃ j, scalar n j = B.M

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem card_block : Finset.card {a | ((restrictionIndexEquiv n).symm a).1 = i} = fdeg n :=
  (Finset.card_equiv (restrictionIndexEquiv n).symm (t := {i} ×ˢ .univ) fun _ => by simp only [Finset.mem_product]; simp).trans (by simp)

variable (n) in
theorem exists_fits [IsGauss (Fld n)] : ∃ B : Blocks n (frank n), Fits B := by
  obtain ⟨j, h⟩ : ∃ j : 𝓞 (Fld n), j = 0 ∧ fdeg n = 1 ∨ j * j = -1 ∧ fdeg n = 2 := by
    obtain h | h := IsGauss.out (Fld n)
    · exact ⟨0, .inl ⟨rfl, h⟩⟩
    exact ⟨_, .inr ⟨(sq _).symm.trans ((IsCyclotomicExtension.zeta_spec 4 ℚ (Fld n)).toInteger_isPrimitiveRoot.pow (a := 2) four_pos rfl).eq_neg_one_of_two_right,
      IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat four_pos)⟩⟩
  refine ⟨⟨fun a => ((restrictionIndexEquiv n).symm a).1, scalar n j, fun {a b} z => by simpa [z] using scalar_restrictionIndexEquiv (a := j) ((restrictionIndexEquiv n).symm a) ((restrictionIndexEquiv n).symm b), fun i => ?_⟩, by simp, j, rfl⟩
  rw [card_block, ← map_mul]
  exact h.imp (.imp_left fun e => by simp [e]) (.imp_left fun e => by simp [e])

structure Sees (c' c : Chain n) (H : GL (Fin n) 𝔸) (a : Fld n) (A : Matrix (Fin n) (Fin n) ℤ) : Prop where
  stab (r : ℝ) : c'.fwd.stab r = (H⁻¹ • c).fwd.stab r
  mul : H.1 * A.map Int.cast = multIn n 𝔸 a * H.1

theorem sees_view (m : h ∈ linearGL n) (a : 𝓞 (Fld n)) : Sees (view c h) c (h * ratGL (coords n).mat) a (scalar n a) := by
  refine ⟨fun _ => rfl, ?_⟩
  obtain rfl | z := eq_or_ne a 0
  · simp
  have e : _ = _ := isInt_mult (b := .mk0 (a : Fld n) (by simpa)) rfl
  rw [scalar_eq, ← e, ← conj_mult m, ← Units.val_mul, mul_assoc _⁻¹, mul_inv_cancel_left, Units.val_mul, val_multGL]; rfl

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem Sees.mirror {a} (S : Sees (H⁻¹ • c) c H a A) : Sees (H⁻¹ • c).mirror c.fieldMirror (twist n * dualGL H) a Aᵀ := by
  refine ⟨fun _ => by rw [Horoball.mirror_stab, fmirror_eq, _root_.mul_inv_rev, mul_smul, inv_smul_smul, map_inv], ?_⟩
  have e := congrArg transpose (SemiconjBy.units_inv_symm_left (a := H) S.mul).eq
  rw [transpose_mul, transpose_mul, transpose_multIn] at e
  rw [Units.val_mul, mul_assoc]
  refine (congrArg _ e.symm).trans ?_
  simp only [← mul_assoc, val_twistIn_mul_self, one_mul]; rfl

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem Sees.atomic {a r} (S : Sees c' c H a A) : c'.Atomic r ↔ c.Atomic r := by rw [Atomic, S.stab, ← Atomic, atomic_smul]

theorem Sees.modular (S : Sees c' c H a B.M) (f : c.IsFixed) (z : c.z = 0) (z' : c'.z = 0) : Modular B c' := by
  have e (x) : H.1 *ᵥ B.mat 𝔸 *ᵥ x = multIn n 𝔸 a *ᵥ H.1 *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, ← S.mul]; rfl
  have core (x) : x ∈ c'.core ↔ H.1 *ᵥ x ∈ c.core := by simp only [mem_core, S.atomic, S.stab, mem_stab_inv]
  refine ⟨z', fun {r x} R => ?_, fun {x} => by simpa only [core, e] using f.mult_mem_core _⟩
  simpa only [S.stab, mem_stab_inv, e, ← (S.atomic.1 R).group_time 1] using f.int_mem_group 1 z a

omit [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem Sees.periodic (S : Sees c' c H b A) (d : GraphBandOrders.Drops c (multGL n b)) (e : B.rot π = A.map Int.cast) : Periodic B c' π := fun r R =>
  (d r (S.atomic.1 R)).imp fun _ => .imp_right fun l u m => by
    rw [mem_ball] at m ⊢
    obtain ⟨x, m, rfl⟩ := m
    refine ⟨A.map Int.cast *ᵥ x, ⟨?_, finite_mulVec _ x ▸ mulVec_mem_of_integral (fun _ _ => intCast_mem _ _) m.2⟩, by ext; simp [e, re_apply, mulVec, dotProduct, Prod.fst_sum]⟩
    rw [S.stab, mem_stab_inv] at m ⊢
    simpa only [mulVec_mulVec, S.mul, val_multGL] using l _ m.1

namespace Fits
variable (F : Fits B)
include F

theorem on {v} (o : ∀ j ≠ i, v j = 0) : B.LiesOnLine i ((coords n).vec v) ∧ B.LiesOnLine i ((coords n).covec v) := by
  constructor <;> exact (restrictionIndexEquiv n).surjective.forall.2 fun p e => by simp [Coords.vec_restrictionIndexEquiv, Coords.covec_restrictionIndexEquiv, o p.1 (F.blk p ▸ e)]

theorem exists_rot (a) : ∃ π, B.rot π = (scalar n a).map Int.cast := by
  have cast (A : Matrix (Fin n) (Fin n) ℤ) (v) : A.map Int.cast *ᵥ int v = int (A *ᵥ v) := by ext; simp [mulVec, dotProduct]
  have on {v} (o : ∀ j ≠ 0, v j = 0) : B.LiesOnLine 0 (int ((coords n).vec v)) := fun b e => by simp [(F.on o).1 b e]
  obtain ⟨j, e⟩ := F.exists_eq
  obtain ⟨π, q⟩ := (on (v := Pi.single 0 1) (by simp +contextual)).exists_rot (by simp) (on (v := a • Pi.single 0 1) (by simp +contextual))
  refine ⟨π, ext_of_mulVec_single fun b => ?_⟩
  obtain ⟨v, f⟩ := (coords n).vec.surjective (Pi.single b 1)
  obtain ⟨E, rfl⟩ : ∃ E : Matrix _ (Fin (frank n)) _, E *ᵥ Pi.single 0 1 = v := ⟨of fun i _ => v i, mulVec_single_one ..⟩
  have comm : Commute ((toInt (coords n).vec E).map Int.cast) (B.mat ℝ) := by
    rw [Blocks.mat, ← e]; exact ((Algebra.commute_algebraMap_right j E).map (toInt _)).map (Int.castRingHom ℝ).mapMatrix
  rw [← int_single, ← f, cast, scalar_eq, Tube.scalar_mulVec, ← mulVec_smul, ← toInt_mulVec, ← toInt_mulVec, ← cast, ← cast, ← q, mulVec_mulVec, mulVec_mulVec, (B.commute_rot comm π).eq]

theorem norm_pow (e : B.rot π = (scalar n a).map Int.cast) : ‖π‖ ^ B.degree i = |(Algebra.norm ℤ a : ℝ)| := by
  have : (B.twist i π).submatrix ((Equiv.prodComm _ _).trans (restrictionIndexEquiv n)) ((Equiv.prodComm _ _).trans (restrictionIndexEquiv n)) =
      blockDiagonal fun j => if j = i then (Algebra.leftMulMatrix (coords n).basis a).map Int.cast else 1 := by
    ext ⟨p, j⟩ ⟨q, l⟩
    by_cases x : l = i <;> by_cases y : j = l <;> simp_all [Blocks.twist_eq, Blocks.proj, scalar_restrictionIndexEquiv, F.blk, blockDiagonal_apply, one_apply]
  rw [← B.det_twist, ← det_submatrix_equiv_self ((Equiv.prodComm _ _).trans (restrictionIndexEquiv n)), this, det_blockDiagonal, Algebra.norm_eq_matrix_det (coords n).basis]
  simp [apply_ite det, Int.cast_det]

theorem exists_frame (m : h ∈ linearGL n) (comm : Commute g.1 (B.mat ℝ)) :
    ∃ k ∈ linearGL n, position k = position h - Real.log |g.1.det| ∧ ∀ c, view c k = move (view c h) g := by
  refine ⟨h * reframe (join g 1), mul_mem m (reframe_mem fun a => ?_), ?_, fun _ => view_reframe⟩
  · obtain ⟨π, e⟩ := F.exists_rot a
    rw [← scalar_eq, join_eq]
    refine Matrix.ext fun p q => Prod.ext ?_ ?_
    · simpa [mul_apply, e, Prod.fst_sum, joinGL] using congrFun₂ (B.commute_rot comm π).eq p q
    · simp [mul_apply, Prod.snd_sum, joinGL, one_apply]
  simp [position, reframe, Horoball.absDet_join, Real.log_mul (absDet_pos h).ne' (abs_ne_zero.2 g.det_ne_zero)]; ring

theorem modular (m : h ∈ linearGL n) (f : c.IsFixed) (z : IsFinite c) : Modular B (view c h) ∧ Modular B.dual (view c h).mirror :=
  let ⟨j, e⟩ := F.exists_eq
  have S := e ▸ sees_view (c := c) m j
  ⟨S.modular f z.1 (by simpa using z.1), Sees.modular (B := B.dual) S.mirror f.isFixed_fieldMirror (by simpa using z.2) ((mirror_sharp _).2 z.2)⟩

theorem exists_periodic (m : h ∈ linearGL n) (f : c.IsFixed) {v} (p : 0 < c.zFin v) (p' : 0 < c.fieldMirror.zFin v) :
    ∃ π, ‖π‖ ^ B.degree i = Real.exp (step v) ∧ Periodic B (view c h) π ∧ Periodic B.dual (view c h).mirror (Blocks.toDual π) := by
  obtain ⟨a, b, o, prime, gen, anomaly⟩ := GraphBandOrders.exists_generator v
  obtain ⟨π, e⟩ := F.exists_rot a
  have S := o ▸ sees_view (c := c) m a
  have d {c : Chain n} (f : c.IsFixed) (p : 0 < c.zFin v) := GraphBandOrders.drops f (GraphBandOrders.sharp_of_pos p) o (anomaly f (GraphBandOrders.sharp_of_pos p) ▸ (mul_pos p GraphBandOrders.step_pos).ne')
  refine ⟨π, ?_, S.periodic (d f p) e, S.mirror.periodic (d f.isFixed_fieldMirror p') (by rw [Blocks.rot_toDual, e]; rfl)⟩
  rw [F.norm_pow e, step, gen, Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, Real.exp_log]
  simpa using prime.ne_zero

end Fits
end
end FormsAsCovers.Graph.Horoball
