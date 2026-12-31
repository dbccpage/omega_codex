import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Twist
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.ConjugateSplittings
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.FullAdeles

noncomputable section

namespace SteinbergRankThree.Forms

open NumberField GaussianFoundations.Ideles Filter Topology Matrix
open Statement hiding adeleAt

variable [Datum]

structure Product where
  ψ : ℚ_[ℓ] ≃+* lam.adicCompletion E
  iso (x) : ‖ψ x‖ = ‖x‖
  J : Adeles E D ≃+* Addr × M3 ℚ_[ℓ]
  continuous : Continuous J.symm
  of (d) : J (Adeles.of E D d) = (addr d, matL d)
  scalar (r : Adele E) : J (algebraMap _ _ r) = (algebraMap _ _ (Away.proj lam r), scalar _ (ψ.symm (ev lam r)))

def product : Product := ⟨equivL.symm, norm_completionEquiv_symm _ _, Full.equiv, Full.continuous_symm,
  fun d => Prod.ext (Full.addr_of d) (Full.mat_of d), fun r => Prod.ext (Full.addr_algebraMap r) (Full.mat_algebraMap r)⟩

namespace Product

variable (P : Product) {v : Place E}

def unit : Addrˣ × GL (Fin 3) ℚ_[ℓ] ≃* (Adeles E D)ˣ := MulEquiv.prodUnits.symm.trans (Units.mapEquiv P.J.symm.toMulEquiv)

theorem val_unit (h s) : P.J (P.unit (h, s)).1 = (h.1, s.1) := P.J.apply_symm_apply _
theorem eq_unit {g : (Adeles E D)ˣ} {h s} (e : P.J g.1 = (h.1, s.1)) : g = P.unit (h, s) := Units.ext (P.J.injective (by rw [e, val_unit]))

theorem continuous_unit : Continuous P.unit := Units.continuous_iff.2
  ⟨P.continuous.comp (Units.continuous_val.prodMap Units.continuous_val), P.continuous.comp (Units.continuous_coe_inv.prodMap Units.continuous_coe_inv)⟩

theorem emb_scalar (ι : Splitting v D) (x) :
    P.J (ι.emb (.scalar _ x)) = (algebraMap _ _ (Scal.single v x), .scalar _ (P.ψ.symm (ev lam (adeleAt v x)))) := by rw [ι.scalar]; exact P.scalar _

theorem emb_eq (ι : Splitting v D) (m) : P.J (ι.emb m) = P.J (ι.emb (.scalar _ 1)) * P.J (ι.emb m) := by rw [← map_mul, ← map_mul, map_one, one_mul]

theorem val_splitting (ι : Splitting v D) {p : ℕ} [Fact p.Prime] (ψ : ℚ_[p] ≃+* _) (m) : (ι.unit (glEquiv ψ m)).1 = 1 + ι.emb (ψ.mapMatrix (m.1 - 1)) := by
  rw [map_sub ψ.mapMatrix, map_one]; rfl

theorem exists_conj_lam (ι : Splitting lam D) : ∃ c, ∀ m, ι.unit (glEquiv P.ψ m) = P.unit (1, c * m * c⁻¹) := by
  obtain ⟨c, h : ∀ m, (P.J (ι.emb (P.ψ.mapMatrix m))).2 = _⟩ := exists_conj
    ((NonUnitalRingHom.snd ..).comp (P.J.toNonUnitalRingHom.comp (ι.emb.comp P.ψ.mapMatrix.toNonUnitalRingHom))) fun x => by
      simpa using congrArg Prod.snd (P.emb_scalar ι (P.ψ x))
  have z m : (P.J (ι.emb m)).1 = 0 := by rw [emb_eq, emb_scalar]; simp [Scal.single]
  refine ⟨c, fun m => P.eq_unit ?_⟩
  rw [val_splitting, map_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add, z, h]
  simp [mul_sub, sub_mul, -coe_units_inv]

theorem exists_conj_at (ι : Splitting v D) {p : ℕ} [Fact p.Prime] {e : Split ℚ_[p]} (a : e.IsAt v) (b : e.Integral)
    (n : ∀ d, ∃ m, (∀ i j, Valued.v (m i j) ≤ 1) ∧ ι.emb m = Statement.adeleAt v 1 • Adeles.of E D (basisD d)) :
    ∃ ψ : ℚ_[p] ≃+* _, (∀ x, ‖ψ x‖ = ‖x‖) ∧ ∃ c ∈ maximalAt p, ∀ m, ι.unit (glEquiv ψ m) = P.unit (e.gl (c * m * c⁻¹), 1) := by
  obtain ⟨ψ, iso, k⟩ := a.exists_ringEquiv
  have k x : e.val (Scal.single v x) = ψ.symm x := ψ.injective (by simp [k])
  obtain ⟨c, i, h : ∀ m, e.mat (P.J (ι.emb (ψ.mapMatrix m))).1 = _⟩ := exists_conj_maximal a b
    (e.mat.toNonUnitalRingHom.comp ((NonUnitalRingHom.fst ..).comp (P.J.toNonUnitalRingHom.comp (ι.emb.comp ψ.mapMatrix.toNonUnitalRingHom))))
    (fun x => by
      show e.mat (P.J (ι.emb (ψ.mapMatrix (.scalar _ x)))).1 = algebraMap _ _ x
      simpa [k] using congrArg (e.mat ·.1) (P.emb_scalar ι (ψ x))) fun d => by
      obtain ⟨m, i, h⟩ := n d
      obtain ⟨m, rfl⟩ := ψ.mapMatrix.surjective m
      refine ⟨m, fun x y => (iso _).symm.trans_le (Valued.toNormedField.norm_le_one_iff.2 (i x y)), show e.mat (P.J (ι.emb (ψ.mapMatrix m))).1 = _ from ?_⟩
      rw [h, Algebra.smul_def, ← ι.scalar, map_mul, emb_scalar, P.of]; simp [k]
  have z m : P.J (ι.emb m) = (e.single (e.mat (P.J (ι.emb m)).1), 0) := (P.emb_eq ι m).trans <| by
    rw [emb_scalar, e.single_mat, a.idem_eq, Algebra.smul_def, ev_adeleAt_ne a.ne_lam.symm]; exact Prod.ext rfl (by simp)
  refine ⟨ψ, iso, c, i, fun m => P.eq_unit ?_⟩
  rw [val_splitting, map_add, z, h, e.val_gl]
  simp [mul_sub, sub_mul, Prod.ext_iff, -coe_units_inv, -map_mul]

variable (f : Eigenform E D)

theorem isEigen : ∃ ω, ∃ N ≠ 0, IsEigen ω N f.α fun h s => f.φ (P.unit (h, s)) := by
  obtain ⟨N, n, l⟩ := exists_level_subset (((P.continuous_unit.comp (Continuous.prodMk_left 1)).tendsto' 1 1 (map_one P.unit)).eventually f.level)
  refine ⟨f.ω.comp ⟨Away.idele, Units.continuous_map (Away.continuous_adele.add continuous_const)⟩, N, n,
    f.continuous.comp P.continuous_unit, fun δ h s => ?_, fun z h s => ?_, fun h s k m => ?_, ?_⟩
  · rw [← Prod.mk_mul_mk, map_mul, ← f.left δ (P.unit (h, s))]; congr 2; exact (P.eq_unit (P.of _)).symm
  · refine Eq.trans ?_ (f.central (Away.idele z) _)
    rw [← one_mul s, ← Prod.mk_mul_mk, map_mul, one_mul]; congr 2
    exact (P.eq_unit ((P.scalar (Away.adele z.1 + adeleAt lam 1)).trans (by simp))).symm
  · rw [← mul_one s, ← Prod.mk_mul_mk, map_mul, mul_one]
    refine l m (P.J.injective ?_) _
    have e : withArch (K := E) 1 0 = (1, 0) := Prod.ext (map_one _) rfl
    rw [← e, map_mul, map_sub, P.scalar, Function.comp_apply, val_unit, map_one, map_zero]
    exact Prod.ext ((Algebra.smul_def ..).symm.trans (Addr.mem_finite.1 m.1.1)) (by simp)
  · filter_upwards [f.S.eventually_cofinite_notMem, eventually_all.2 fun d => f.integral (basisD d)] with v o n p _ e a b h s
    obtain ⟨ψ, iso, c, i, k⟩ := P.exists_conj_at (f.ι v o) a b (n · o)
    have S := hasSatake iso (φ := fun x => f.φ (P.unit (h, s) * (f.ι v o).unit x)) (α := f.α v)
      (fun x k m => by rw [map_mul, ← mul_assoc, f.unramified v o _ k m]) fun x m => by
        simpa only [map_mul, mul_assoc (P.unit _)] using f.eigen v o (P.unit (h, s) * (f.ι v o).unit x) p m (valuation_prime iso)
    convert S.mul_left c⁻¹ using 2 with m
    rw [← S.unramified _ _ i, k, ← map_mul P.unit]; simp [mul_assoc]

include P in
theorem exists_form (h : f.Steinberg lam) : ∃ (F : SteinbergForm) (t : ℝ), ∀ v i, f.α v i = (pnorm v : ℂ) ^ (t * Complex.I) * F.α v i := by
  obtain ⟨ι, a⟩ := h
  obtain ⟨c, k⟩ := P.exists_conj_lam ι
  obtain ⟨ω, N, n, F⟩ := P.isEigen f
  obtain ⟨⟨g, s⟩, z⟩ := P.unit.surjective.exists.1 (Function.ne_iff.1 f.ne_zero)
  let u := atFin lam (.mk0 (P.ψ ℓ) ((map_ne_zero _).2 (NeZero.ne _)))
  refine (F.mul_right (c * reverseAt ℓ)⁻¹).exists_twist n (fun h => ?_) (c := f.ω u) (fun h s => ?_) (g := g) (s := s * (c * reverseAt ℓ))
    (by rwa [mul_inv_cancel_right])
  · convert isCochain P.iso (φ := fun x => f.φ (P.unit (h, (c * reverseAt ℓ)⁻¹) * ι.unit x)) (fun x k m => by rw [map_mul, ← mul_assoc, (a _).1 k m])
      (fun x m e => by rw [← (a _).2 ℓ m (valuation_prime P.iso) e]; simp only [map_mul, mul_assoc]) using 3 with s
    rw [k, ← map_mul P.unit]; simp [mul_assoc]
  · rw [← f.central, rotationAt_pow_three, ← GeneralLinearGroup.scalar_commute, mul_assoc, ← one_mul h, ← Prod.mk_mul_mk, map_mul, one_mul]; congr 2
    have x : Away.proj lam u.1 = 1 := Scal.ext (by rw [Away.inf_proj, map_one]; exact map_one (InfiniteAdeleRing.ringEquiv_mixedSpace E))
      fun w n => by rw [Away.fin_proj, map_one]; exact congrArg Units.val (fin_ne n _)
    have y : ev lam u.1 = P.ψ ℓ := congrArg Units.val (fin_self _)
    exact (P.eq_unit ((P.scalar u.1).trans (by rw [x, y, map_one, P.ψ.symm_apply_apply]; rfl))).symm

end Product

end SteinbergRankThree.Forms
