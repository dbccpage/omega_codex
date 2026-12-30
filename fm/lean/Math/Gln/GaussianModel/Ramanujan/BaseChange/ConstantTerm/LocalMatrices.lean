import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Modulus
import Gln.GaussianModel.Ramanujan.BaseChange.LocalHaarMeasure
import Gln.GaussianModel.Ramanujan.BaseChange.HeckeOperators

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RamanujanBound.Change.Constant
open NumberField MeasureTheory GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Filter Topology
open scoped ENNReal NNReal
variable {n a b d : ℕ} {E : Type} [Field E] [NumberField E] {p : Place E} {h : Hecke n} {m : ℤ}

abbrev LocalIntegers₂ (p : Place E) := p.adicCompletionIntegers E

theorem isUnit_iff {x : LocalIntegers₂ p} : IsUnit x ↔ ‖x.1‖ = 1 := by
  rw [← not_not (a := IsUnit x), Cusp.isUnit_iff_norm, not_lt, (mem_integers.1 x.2).ge_iff_eq]

theorem det_matrixAt (k : GL (Fin n) (Loc p)) : (matrixAt p k).det = atFin p k.det := Units.ext <| Adele.ext
  ((arch.map_det _).trans (congr(($(compArch_matrixAt k)).1.det).trans (det_one.trans (map_one arch).symm))) fun w => ((ev w).map_det _).trans (by
    change (comp w (matrixAt p k)).1.det = _
    obtain rfl | ne := eq_or_ne w p
    · rw [ev_atFin_self, comp_matrixAt]; rfl
    · rw [ev_atFin_other ne]; simp [ne])

theorem ev_det (g : GA n E) : ev p g.1.det = (comp p g).1.det := (ev p).map_det _

theorem detPos_at (k : GL (Fin n) (Loc p)) : detPos (matrixAt p k) = -Real.log ‖k.1.det‖ := by
  rw [detPos, det_matrixAt, pos_mk, inorm_atFin]; rfl

theorem norm_det {k} (m : k ∈ maximalCompact n p) : ‖k.1.det‖ = 1 := by
  obtain ⟨k, rfl⟩ := m
  exact congr(‖$((algebraMap (LocalIntegers₂ p) (Loc p)).map_det k.1)‖).symm.trans (isUnit_iff.1 k.det.isUnit)

def leviAt (p : Place E) : GL (Fin a) (Loc p) × GL (Fin b) (Loc p) →* Levi a b E := (matrixAt p).prodMap (matrixAt p)

theorem leviAt_apply (x : GL (Fin a) (Loc p) × GL (Fin b) (Loc p)) : leviAt p x = (matrixAt p x.1, matrixAt p x.2) := rfl

theorem comp_levi (m : Levi a b E) : comp p (levi m) = levi (comp p m.1, comp p m.2) := map_levi ..

theorem comp_radical (x : Rad a b E) : comp p (radical x) = radical fun i => ev p (x i) := map_radical ..

theorem levi_at (x : GL (Fin a) (Loc p) × GL (Fin b) (Loc p)) : levi (leviAt p x) = matrixAt p (levi x) := by
  refine GA.ext ((map_levi ..).trans ?_) fun w => ?_
  · exact show levi (compArch (matrixAt p x.1), compArch (matrixAt p x.2)) = _ by simp [← Prod.one_eq_mk]
  obtain rfl | ne := eq_or_ne w p <;> simp [comp_levi, leviAt_apply, ← Prod.one_eq_mk, *]

theorem radical_at (x : Fin a × Fin b → Loc p) : matrixAt p (radical x) = radical fun i => adeleAt p (x i) := by
  refine GA.ext (.trans ?_ (map_radical ..).symm) fun w => ?_
  · simp [← Pi.zero_def]
  obtain rfl | ne := eq_or_ne w p <;> simp [comp_radical, ← Pi.zero_def, *]

theorem upper_at (x : Above n → Loc p) : matrixAt p (upper x) = upper fun i => adeleAt p (x i) := by
  refine GA.ext (.trans ?_ (map_upper ..).symm) fun w => .trans ?_ (map_upper ..).symm
  · simp [← Pi.zero_def]
  obtain rfl | ne := eq_or_ne w p <;> simp [← Pi.zero_def, *]

theorem levi_mem {k k'} (m : k ∈ maximalCompact a p) (m' : k' ∈ maximalCompact b p) : levi (k, k') ∈ maximalCompact (a + b) p := by
  obtain ⟨⟨k, rfl⟩, k', rfl⟩ := m, m'
  exact ⟨levi (k, k'), map_levi ..⟩

theorem rho_at (x : GL (Fin a) (Loc p)) (y : GL (Fin b) (Loc p)) : (-rho (leviAt p (x, y))).exp = (√(‖x.1.det‖ ^ b / ‖y.1.det‖ ^ a))⁻¹ := by
  have := norm_pos_iff.2 x.det_ne_zero
  have := norm_pos_iff.2 y.det_ne_zero
  rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos, Real.log_div] <;> try positivity
  simp [rho, leviAt_apply, detPos_at]; ring

def gap (p : Place E) : ℝ := -Real.log ‖(unifUnit (LocalIntegers₂ p) (Loc p)).1‖

theorem log_le_gap : Real.log (pnorm p) ≤ gap p := by
  rw [gap, le_neg, ← Real.log_inv]
  exact Real.log_le_log (by simp) (norm_lt_one_iff.1 ((isUnit_iff_norm p).1 (irreducible_unif _).not_isUnit))

theorem gap_pos : 0 < gap p := (Real.log_pos (one_lt_pnorm' p)).trans_le log_le_gap

theorem hecke_weight (e : HasDegree d h) (w : ℝ → ℂ) (φ : GA n E → ℂ) (g) :
    hecke p h m (fun g => w (detPos g) * φ g) g = w (detPos g + (d - n * m) * gap p) * hecke p h m φ g := by
  obtain ⟨s, c, eq, l⟩ := exists_sum h m (LocalIntegers₂ p) (Loc p)
  simp only [hecke, eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x k => ?_
  obtain ⟨u, q⟩ := Lat.exists_det (LocalIntegers₂ p) x
  rw [mul_left_comm, detPos_mul, detPos_at, ← GeneralLinearGroup.val_det_apply, q, l d e x k]
  simp [gap, isUnit_iff.1 u.isUnit]

theorem hecke_const_mul (z : ℂ) (φ : GA n E → ℂ) (g) : hecke p h m (fun g => z * φ g) g = z * hecke p h m φ g := (atOne _ h m).map_smul z _

end RamanujanBound.Change.Constant
