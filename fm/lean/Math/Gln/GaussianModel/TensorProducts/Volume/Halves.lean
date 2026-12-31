import Gln.GaussianModel.TensorProducts.Volume.Tube
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.WeightedSupremum

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Limit Set Filter Topology MeasureTheory
open FormsAsCovers.Boundary (stopTime cutTime Tiny HasUnits)
open FormsAsCovers.Boundary.Half (atomsOf le_stopTime)
open FormsAsCovers.Tube (ι points_mono)

variable {n : ℕ} {c : Chain n} {r x σ w ε B : ℝ} {φ : Test (Fin n) ℝ} {u : Euc (Fin n)} {A : Test (Fin n) ℝ → ℝ}

theorem clean_iff (z : c.z = 0) (pos : 0 < w) : x ≤ stopTime c w ↔ Clean c w x := by
  have mem {t} {y : (Window.of 1 1).Point n} : y ∈ c.atoms (.of 1 1) t ↔ y.1 ∈ points c t := FormsAsCovers.Tube.mem_atoms
  have zero (a : (Window.of 1 1).Cell n) : a = 0 := FormsAsCovers.Tube.cell_eq a
  refine (le_stopTime pos 1).trans ⟨fun ⟨T, _, h⟩ t l => ⟨T l, fun u m s => by_contra fun ne => ?_⟩,
    fun h => ⟨fun t l => (h t l).1, (Entry.spread_of_sharp z _).trans_le pos.le, fun a ne s => not_lt.1 fun l => ne ?_⟩⟩
  · obtain ⟨a, e, le⟩ := ((atomsOf c 1).sharp z t (T l) (u, 0)).1 (mem.2 m)
    have ne : a ≠ 0 := by rintro rfl; exact ne (by simpa using congrArg Prod.fst e.symm)
    exact l.not_ge ((h a ne ⟨zero _, by simpa [e]⟩).trans (le ne))
  · refine (atomsOf c 1).injective z ((Prod.ext ?_ (zero _)).trans (map_zero _).symm)
    exact (h _ l).2 _ (mem.1 (((atomsOf c 1).sharp z _ (h _ l).1 _).2 ⟨a, rfl, fun _ => le_rfl⟩)) (by simpa using s.2)

theorem dirty_of_le (z : c.z = 0) (pos : 0 < w) (l : stopTime c w ≤ x) : Dirty c w x := fun X => by
  by_contra! no
  obtain ⟨t, lt, T⟩ := ((c.isOpen_times 1).eventually_mem X).exists_gt
  obtain ⟨y, a, b, k⟩ := ((eventually_lt_nhds lt).and ((c.finite_atoms (.sym 1) z T w).eventually_all.2 fun u m =>
    eventually_imp_distrib_left.2 fun ne : u.1 ≠ 0 => FormsAsCovers.Tube.eventually_notMem_points fun h => (no _ h ne).not_ge m.2)).exists_gt
  refine a.not_ge (l.trans' ((clean_iff z pos).2 fun s h => ⟨c.isLowerSet_times 1 (h.trans b).le T, fun u m short => by_contra fun ne => ?_⟩))
  exact k (u, 0) ⟨FormsAsCovers.Tube.mem_atoms.2 (points_mono c (h.trans b).le m), short⟩ ne (points_mono c h.le m)

structure Halved (c : Chain n) (w ε x : ℝ) (A : Test (Fin n) ℝ → ℝ) : Prop where
  sharp : c.z = 0
  clean : Clean c w x
  dirty : Dirty c ε x
  tendsto (φ : Test (Fin n) ℝ) : Tendsto (c.before 1 · φ) (𝓝[<] x) (𝓝 (A φ))

theorem exists_halves {P : Type} [Divisors P] {c : P → Chain n} (h : IsChains c) (pos : 0 < ε) : ∃ w > 0, ∃ A : Chain n → Test (Fin n) ℝ → ℝ,
    (∀ p, (c p).z = 0 → ∃ x, Halved (c p) w ε x (A (c p))) ∧ ∀ φ, ∃ N ≠ 0, ∃ v, IsDivisor v ∧ ∀ p, (c p).z = 0 → (c p).zp N = 0 → v p = A (c p) φ := by
  have dim := FormsAsCovers.Boundary.Half.dim_ne_zero c
  have : NeZero n := ⟨dim⟩
  let _ := ratField n
  have k : HasUnits c := ⟨h.unit, h.bound⟩
  obtain ⟨⟨C, a⟩, ⟨w, z, b⟩, -⟩ := FormsAsCovers.Boundary.isCut dim pos
  refine ⟨w, z, fun c => FormsAsCovers.Boundary.half c ε, fun p s => ⟨_, s, (clean_iff s z).1 (b _), dirty_of_le s pos (by simpa [s] using a (c p)),
    FormsAsCovers.Boundary.Half.tendsto_before z (FormsAsCovers.Boundary.Half.isGauged k p) (b _)⟩, fun φ => ?_⟩
  have : NeZero φ.level := ⟨φ.level_ne_zero⟩
  obtain ⟨H, j, near⟩ := FormsAsCovers.Boundary.Half.exists_nearly_half k (fun _ => OverRat.isFixed _) pos φ.level
  have s : 0 < φ.seminorm j + 1 := by linarith [φ.seminorm_nonneg j]
  obtain ⟨u, cu, a⟩ := near ((0 : ℝ) • φ) (Test.level_smul_dvd ..) (by simp)
  obtain ⟨v, cv, b⟩ := near ((φ.seminorm j + 1)⁻¹ • φ) (Test.level_smul_dvd ..) fun v => by
    rw [Test.smul_apply, smul_eq_mul, abs_mul, mul_left_comm, abs_inv, abs_of_pos s, inv_mul_le_one₀ s]
    exact (φ.le_seminorm j v).trans (by simp)
  obtain ⟨N, ne, C, le⟩ := b.sub a
  refine ⟨N, ne, _, (cv.isDivisor.sub cu.isDivisor).const_mul (φ.seminorm j + 1), fun p x y => ?_⟩
  have := le p
  simp only [FormsAsCovers.Boundary.fibre, x, y, add_zero, mul_zero, abs_nonpos_iff, map_smul, smul_eq_mul] at this
  exact (eq_inv_mul_iff_mul_eq₀ s.ne').1 (by linarith)

namespace Halved
variable (h : Halved c w ε x A)
include h

theorem eq_before (k : Reaches B c σ) (e : finish c σ = x) (l : φ.level ∣ 1) : A φ = c.before 1 x φ := by
  subst e
  rw [before_eq k l ⟨sub_le_self _ k.dwell_pos.le, le_rfl⟩]
  refine tendsto_nhds_unique ((h.tendsto φ).congr' (eventually_of_mem (Icc_mem_nhdsLT (sub_lt_self _ k.dwell_pos)) fun _ => before_eq k l)) ?_
  exact tendsto_nhdsWithin_of_tendsto_nhds (((tendsto_id.sub_const _).const_mul _).const_add _)

theorem exists_mem_points_norm_sub_lt (k : IsLevelOneBump u r φ) (o : φ 0 = 0) (ne : A φ ≠ 0) : ∃ a < x, ∃ v ∈ points c a, ‖v - u‖ < r :=
  let ⟨t, ne, l⟩ := (((h.tendsto φ).eventually_ne ne).and self_mem_nhdsWithin).exists
  (k.exists_of_before h.sharp (h.clean t l).1 o ne).imp fun _ => .imp_left (·.trans l)

theorem exists_mem_perp_norm_sub_lt (k : IsLevelOneBump u r φ) (o : φ 0 = 0) (ne : A (Test.mirror φ) ≠ c.G (Test.mirror φ)) :
    ∃ l ∈ Chain.perp (c.group 1 x), finite l ∈ lattice (Fin n) 1 ∧ ‖real l - u‖ < r := by
  contrapose! ne
  have late : c.before 1 x (Test.mirror φ) = c.G (Test.mirror φ) := Label.before_eq_G h.sharp fun t l ξ p => by
    have m : ξ ∈ Chain.perp (c.group 1 x) := fun v m => p v (c.group_mono 1 l.le m)
    have zero {ξ} (m : ξ ∈ Chain.perp (c.group 1 x)) : φ ξ = 0 := by_contra fun e => (ne ξ m (k.support e).1).not_gt (k.support e).2
    simp [Test.mirror_mirror, zero m, zero (neg_mem m)]
  obtain ⟨t, T⟩ := c.nonempty_times 1
  have int : IntegrableOn (fun t => c.mass 1 t (Test.mirror φ) - Test.mirror φ 0) (Iic x) :=
    ((c.integrableOn_Iic 1 T _).union (((c.integrableOn_Ioi 1 t (by simpa)).mono_set Ioc_subset_Ioi_self).sub
      (integrableOn_const (s := Ioc t x) (by simp)))).mono_set Iic_subset_Iic_union_Ioc
  exact late ▸ tendsto_nhds_unique (h.tendsto _) ((((continuousOn_id.const_mul _).add int.continuousOn_Iic_primitive_Iic) x self_mem_Iic).mono Iio_subset_Iic_self)

end Halved
end GaussianTensorProducts.Volume
