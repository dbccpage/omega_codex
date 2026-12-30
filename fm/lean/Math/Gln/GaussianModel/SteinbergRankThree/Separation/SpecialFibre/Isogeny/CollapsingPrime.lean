import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.DilationDifferences
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Isogeny.TranslateDistance
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.CellPackings

namespace SteinbergRankThree.Separation
open GaussianFoundations Filter Topology

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} {P : Val K} {y : CMPoint}

theorem lattice_mul_integral {u v} (l : v ∈ Addr.lattice 1) (m : u ∈ Addr.multiples 1) : v * u ∈ Addr.lattice 1 :=
  ⟨mem_finite_mul l.1 _, Addr.mul_mem_multiples (N := 1) (M := 1) l.2 m⟩

theorem exists_fixing_pair_difference {ν γ : Gt} (fν : ν • y = y) (fγ : γ • y = y) (dν : 1 ≤ modulus ν.1) (late : ν.1.1 * γ.1.1 - ν.1.1 ∈ Addr.multiples 1) (B : ℝ) :
    ∃ a b : Gt, a • y = y ∧ b • y = y ∧ IsLevelPreservingDegreeLeDouble a ∧ B ≤ modulus b.1 ∧ b.1.1 - ν.1.1 ∈ Addr.multiples 1 ∧ b.1.1 * γ.1.1 - a.1.1 = ν.1.1 := by
  obtain ⟨M, zM, hM⟩ := exists_lattice_mul one_ne_zero ν.1.1 1
  obtain ⟨N, zN, hN⟩ := exists_lattice_mul one_ne_zero ν.1.1 γ.1.1
  obtain ⟨k, near, ⟨a, fa, va, da⟩, big⟩ := ((frequently_dil_sub_one (mul_ne_zero zM zN)).and_eventually ((eventually_dil_mul_sub_one fγ).and
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_dilRatio).eventually_ge_atTop B))).exists
  replace hM := hM _ (lattice_le (dvd_mul_right M N) (addrFinitePart_mem_lattice.2 near))
  replace hN := hN _ (lattice_le (dvd_mul_left N M) (addrFinitePart_mem_lattice.2 near))
  rw [← addrFinitePart_mul_left, ← addrFinitePart_mul_right, addrFinitePart_mem_lattice] at hM hN
  refine ⟨ν * a, ν * dil ^ (-k : ℤ), by rw [mul_smul, fa, fν], by rw [mul_smul, dil_zpow_smul, fν], ⟨fun _ l => lattice_mul_integral l ?_, ?_⟩, ?_, ?_, ?_⟩
    <;> simp only [Subgroup.coe_mul, Units.val_mul, map_mul, va]
  · simpa only [mul_sub, sub_mul, mul_one, mul_assoc, sub_add_sub_cancel] using add_mem hN late
  · exact da.trans (le_mul_of_one_le_left (modulus_pos _).le dν)
  · refine le_trans ?_ (le_mul_of_one_le_left (modulus_pos _).le dν)
    rwa [modulus_dil_zpow, zpow_neg, inv_inv, zpow_natCast]
  · simpa only [mul_one, mul_sub] using hM
  · rw [mul_sub, mul_assoc, sub_sub_cancel, mul_one]

namespace Coords

theorem IsWeil.exists_tiny {e s h γ v} {V : Set Addr} (W : 𝒞.IsWeil P y e s h γ) (𝒲 : 𝒞.Windows good) (g : good P y) (ee : e * e = e)
    (hv : v ∈ 𝒞.collapsed P y) (nz : v * (1 - e) ≠ 0) (hV : V ∈ 𝓝 0) :
    ∃ ν : Gt, ν • y = y ∧ 1 ≤ modulus ν.1 ∧ ∃ w, (w ∈ 𝒞.collapsed P y ∧ w * e = 0) ∧ ν.1.1 - w ∈ V := by
  have comm (a : Gt) (f : a • y = y) : Commute a.1.1 e := by
    have : Commute a.1.1 (1 - e) :=
      tendsto_nhds_unique (W.limit.const_mul a.1.1) ((W.limit.mul_const a.1.1).congr fun n => (commute_of_fixed (W.fixed n) f).eq)
    simpa only [sub_sub_cancel] using (Commute.one_right a.1.1).sub_right this
  let I : Ideal Addr :=
    { carrier := {w | w ∈ 𝒞.collapsed P y ∧ w * e = 0}
      zero_mem' := ⟨𝒲.zero_mem_collapsed g, zero_mul _⟩
      add_mem' a b := ⟨𝒲.add_mem_collapsed g a.1 b.1, by rw [add_mul, a.2, b.2, add_zero]⟩
      smul_mem' u _ a := ⟨𝒲.mul_mem_collapsed g u a.1, by rw [smul_eq_mul, mul_assoc, a.2, mul_zero]⟩ }
  have right {w} (m : w ∈ 𝒞.collapsed P y) {a : Gt} (f : a • y = y) : w * a.1.1 ∈ 𝒞.collapsed P y :=
    ⟨mem_finite_mul m.1 _, fun c b k => by simpa [mul_assoc] using m.2 c (a * b) (by rw [mul_smul, k, f])⟩
  exact exists_fixed_near_ideal (I := I) (I.ne_bot_iff.2 ⟨v * (1 - e),
      ⟨(𝒲.isClosed_collapsed g).mem_of_tendsto (W.limit.const_mul v) (.of_forall fun n => right hv (W.fixed n)), by simp [mul_assoc, sub_mul, ee]⟩, nz⟩)
    (fun w m a f => ⟨right m.1 f, by rw [(comm a f).right_comm, m.2, zero_mul]⟩) hV

theorem collapse (𝒲 : 𝒞.Windows good) (𝒯 : 𝒞.NoTinyMaps good) : 𝒞.Collapse good := by
  intro P y g e s h γ W he ee v hv
  by_contra nz
  obtain ⟨r, pos, tiny⟩ := 𝒯.tiled
  obtain ⟨ν, fν, dν, w, ⟨hw, we⟩, int, small⟩ := W.exists_tiny 𝒲 g ee hv nz (levelCell_mem_nhds one_ne_zero pos)
  obtain ⟨F, sub, tiles⟩ := exists_cosets one_ne_zero ((Addr.isCompact_lattice (N := 1)).image (continuous_mul_const w))
  have hF {f} (m : f ∈ F) : f ∈ 𝒞.collapsed P y := by obtain ⟨u, -, rfl⟩ := sub m; exact 𝒲.mul_mem_collapsed g u hw
  have late := (tendsto_sub_nhds_zero_iff.2 (W.limit.const_mul ν.1.1)).eventually_mem ((Addr.isOpen_multiples one_ne_zero).mem_nhds (zero_mem _))
  obtain ⟨n, late, tiny⟩ := (late.and (tiny P y g F (fun f m => ⟨(hF m).1, by
    have z : 𝒞.drift P 𝒞.ruler y f = 0 := by simpa using (hF m).2 𝒞.ruler 1
    simpa [z] using 𝒲.tendsto_drift g 𝒞.ruler 0 f⟩) s h W.1 W.large)).exists
  obtain ⟨a, b, fa, fb, cheap, big, near, diff⟩ := exists_fixing_pair_difference fν (W.fixed n) dν (by
    have := sub_mem (SetLike.mem_coe.1 late) (Addr.mul_mem_multiples (N := 1) (M := 1) int he.2)
    rwa [sub_mul, we, sub_zero, mul_one_sub, sub_sub, sub_add_cancel] at this) (Real.exp (s n))
  replace diff : realMat (b.1.1 * h n - a.1.1) = realMat ν.1.1 := by simp only [← diff, map_sub, map_mul, W.real]
  refine (ν.1.isUnit.map realMat).ne_zero ?_
  rw [← diff, map_sub, sub_eq_zero]
  refine tiny a b fa fb cheap big (fun u l => ?_) ?_
  · obtain ⟨f, m, c⟩ := tiles (u * w) ⟨u, l, rfl⟩
    refine ⟨f, m, AddSubgroup.mem_inf.2 ⟨sub_mem (mem_finite_mul l.1 _) (hF m).1, ?_⟩⟩
    simpa only [mul_sub, sub_add_sub_cancel, SetLike.mem_coe] using (Addr.multiples 1).add_mem (lattice_mul_integral l (add_mem near int)).2 c
  · rwa [size_eq, map_sub, realPart₂_eq_zero.2 hw.1, sub_zero, ← realPart₂_eq_iff.2 diff, ← size_eq] at small

end Coords
end SteinbergRankThree.Separation
