import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Periods

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
variable {n N M d : ℕ} {c : Chain n} {r t : ℝ} {v : Fin n → ℤ} {x y : Fin n → 𝔸} {g h : GL (Fin n) 𝔸} {A B : Matrix (Fin n) (Fin n) ℤ}

theorem cast_mul_eq (e : A * B = d) : A.map (Int.cast : ℤ → 𝔸) * B.map (Int.cast : ℤ → 𝔸) = d :=
  (map_mul (Int.castRingHom 𝔸).mapMatrix A B).symm.trans (e ▸ map_natCast ..)

theorem exists_isInt (e : A * B = d) (o : d ≠ 0) : ∃ g, IsInt g A :=
  ⟨(isUnit_of_mul_isUnit_left ⟨natScalarGL o, (val_natScalarGL o).trans (cast_mul_eq e).symm⟩).unit, rfl⟩

theorem IsInt.comm (i : IsInt g A) (e : A * B = d) : B * A = d := mulVec_injective <| funext fun v => i.injective <| by
  simp only [mulVec_mulVec, ← mul_assoc, e, Nat.cast_comm]

theorem IsInt.inv_mem (i : IsInt g A) (e : A * B = d) (o : d ≠ 0) (m : finite x ∈ lattice (Fin n) (d * M : ℕ)) : finite (g⁻¹.1 *ᵥ x) ∈ lattice (Fin n) M := by
  have q : (d : ℚ) ≠ 0 := by simpa
  have j : IsInt (g⁻¹ * natScalarGL o) B := by rw [IsInt, Units.val_mul, Units.inv_mul_eq_iff_eq_mul, i, cast_mul_eq e, val_natScalarGL]
  have := j.mem (smul_mem_lattice (d : ℚ)⁻¹ m) (x := (d : ℚ)⁻¹ • x)
  rwa [Units.val_mul, ← mulVec_mulVec, natScalarGL, scalarGL_mulVec, smul_inv_smul₀ q, Nat.cast_mul, inv_mul_cancel_left₀ q] at this

theorem zParameter_mul (s : c.z = 0) (o : d * M ≠ 0) : c.zp (d * M) = c.zp d + c.zp M := by
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 o
  rw [← anomaly_eq s o, Nat.cast_mul, c.anomaly_mul (by simpa) (by simpa), anomaly_eq s a, anomaly_eq s b]

theorem psi_finite {y z : Fin n → 𝔸f} (a : y ∈ lattice (Fin n) 1) (b : z ∈ lattice (Fin n) 1) : psi (0, y ⬝ᵥ z) = 1 :=
  psi_finite_eq_one.2 (by simpa using dotProduct_mem a b)

theorem psi_integral (a : finite y ∈ lattice (Fin n) 1) (b : finite x ∈ lattice (Fin n) 1) : psi (y ⬝ᵥ x) = Real.fourierChar (inner ℝ (real y) (real x)) := by
  rw [psi_dotProduct, psi_finite a b, mul_one]

theorem integral_of_sub (m : finite (x - diag v) ∈ lattice (Fin n) N) : finite x ∈ lattice (Fin n) 1 := by
  simpa using add_mem (lattice_le_one m) (finite_diag_mem v)

theorem Accurate.mono (a : Accurate c N) (l : M ∣ N) : Accurate c M := fun v => (a v).imp fun _ h => ⟨h.1, h.2.1, lattice_le_of_dvd l h.2.2⟩

namespace Accurate
variable (a : Accurate c N) (s : Stays c) (z : N ≠ 0) (l : c.zp N < duration c)
include a s z l

theorem address (ht : t < stop c - c.zp N) (m : x ∈ c.group 1 t) (r : real x = ι v) (i : finite x ∈ lattice (Fin n) 1) :
    finite (x - diag v) ∈ lattice (Fin n) N := by
  obtain ⟨y, k, e, j⟩ := a v
  simpa using add_mem (s.mem_lattice z l (max_lt ht (lt_sub_comm.1 l)) (sub_mem (c.group_mono 1 (le_max_left ..) m) (c.group_mono 1 (le_max_right ..) k))
    (by simp [r, e]) (by rw [map_sub]; exact sub_mem i (integral_of_sub j))) j

protected theorem mirror : Accurate c.mirror N := fun w => by
  have o : (N : ℚ) ≠ 0 := by simpa
  obtain ⟨ξ, m, r, i⟩ := s.mirror.start_mem.2.ge (ι_mem w)
  refine ⟨ξ, m, r, inv_inv (N : ℚ) ▸ (mem_lattice_inv (inv_ne_zero o)).2 fun y j => ?_⟩
  obtain ⟨q, k⟩ := exists_sub_mem_lattice one_ne_zero y
  choose v hv using ratToFinite_mem_lattice.1 (sub_sub_cancel y (ratToFinite q) ▸ sub_mem j (one_le_lattice z k))
  have e : (natScalarGL z).1 *ᵥ rat q = diag v := by rw [natScalarGL, scalarGL_mulVec, ← map_smul, diag_eq]; congr 1; ext; simp [← hv, z]
  obtain ⟨x, m', r', i'⟩ := a v
  obtain ⟨x, rfl⟩ : ∃ y, (natScalarGL z).1 *ᵥ (y + rat q) = x := ⟨(natScalarGL z)⁻¹.1 *ᵥ x - rat q, by rw [sub_add_cancel, mulVec_inv]⟩
  have p := s.orthogonal (lt_sub_iff_add_lt'.1 l) (((s.fixes z).mem_group (isInt_nat z) s l (lt_sub_comm.1 l)).2 m') m
  rw [mulVec_add, e] at r' i'
  rw [add_sub_cancel_right, ← mem_adelicLattice_natGL_iff z, mulVec_mem_adelicLattice_iff] at i'
  rw [map_add, real_diag, add_eq_right, real_eq_zero] at r'
  rw [dotProduct_add, AddChar.map_add_eq_mul, psi_integral i i', r', ← sub_add_cancel ξ (diag w), add_dotProduct, AddChar.map_add_eq_mul, psi_dotProduct,
    show psi (diag w ⬝ᵥ rat q) = 1 by rw [diag_eq, psi_rat]] at p
  rw [← sub_add_cancel y (ratToFinite q), dotProduct_add, ← Prod.zero_mk_add_zero_mk, AddChar.map_add_eq_mul, map_sub, psi_finite (sub_mem i (finite_diag_mem w)) k]
  simpa [r] using p

theorem sub_left (e : A * B = d) (hN : N = d * M) (i : IsInt g A) :
    Stays (g⁻¹ • c) ∧ Accurate (g⁻¹ • c) M ∧ start (g⁻¹ • c) + c.G (g • origin n) ∈ Icc (start c - c.zp d) (start c) ∧
    (∀ v ≠ 0, start (g⁻¹ • c) + c.G (g • origin n) - age (g⁻¹ • c) v = start c - age c (A *ᵥ v)) ∧
    ∀ r, c.Atomic r → c.time 1 r < stop c - c.zp N → (g⁻¹ • c).time 1 r = c.time 1 r - c.G (g • origin n) ∧ (g⁻¹ • c).time 1 r < stop (g⁻¹ • c) := by
  have o : d ≠ 0 := left_ne_zero_of_mul (hN ▸ z)
  have le : c.zp d ≤ c.zp N := by rw [hN, zParameter_mul s.sharp (hN ▸ z)]; simp [fibreWeight_nonneg]
  have early : start c < stop c - c.zp N := lt_sub_comm.1 l
  have w {x} (m : finite x ∈ lattice (Fin n) N) : x ∈ win g := lattice_le_one (i.inv_mem e o (hN ▸ m))
  set κ := c.G (g • origin n)
  have time {r} (R : c.Atomic r) (k : c.time 1 r < stop c - c.zp N) : (g⁻¹ • c).time 1 r = c.time 1 r - κ :=
    eq_sub_of_add_eq (Inside.hour (fun x m p q => w (s.mem_lattice z l k (R.group_time 1 ▸ m) p q)) i s.sharp R)
  have group {t} (k : t < stop c - c.zp N) : t - κ ∈ (g⁻¹ • c).times 1 ∧ ∀ {x}, x ∈ (g⁻¹ • c).group 1 (t - κ) ↔ g.1 *ᵥ x ∈ c.group 1 t := by
    obtain ⟨r, R, rfl⟩ := c.exists_time (s.mem_times (k.trans_le (sub_le_self _ (fibreWeight_nonneg ..))))
    rw [← time R k, R.group_time 1, (atomic_smul.2 R).group_time 1]
    exact ⟨(atomic_smul.2 R).time_mem 1, mem_stab_inv⟩
  have small {t} (k : t < stop c - c.zp N) : points (g⁻¹ • c) (t - κ) ≤ grid n := by
    rintro _ ⟨x, m, rfl, j⟩
    rw [(group k).2] at m
    obtain ⟨v, r⟩ := s.points_le (k.trans_le (sub_le_self _ (fibreWeight_nonneg ..))) ⟨_, m, rfl, i.mem j⟩
    obtain ⟨v, rfl⟩ := i.exists_of_mem (v := v) (by simpa using sub_mem (mulVec_mem_adelicLattice_iff.2 j) (w (a.address s z l k m r.symm (i.mem j))))
    exact ⟨v, (i.real.1 r.symm).symm⟩
  have mem {t v} (k : t ≤ start c) : ι v ∈ points (g⁻¹ • c) (t - κ) ↔ ι (A *ᵥ v) ∈ points c t := by
    replace k := k.trans_lt early
    refine ⟨fun ⟨x, m, r, j⟩ => ⟨_, (group k).2.1 m, i.real.2 r, i.mem j⟩, fun ⟨x, m, r, j⟩ => ?_⟩
    exact ⟨g⁻¹.1 *ᵥ x, by rwa [(group k).2, mulVec_inv], by rwa [← i.real, mulVec_inv],
      mem_window_iff_mem_lattice.1 (by simpa using add_mem (w (a.address s z l k m r j)) (i.diag_mem v))⟩
  have here : start c - κ ∈ stay (g⁻¹ • c) (grid n) :=
    ⟨(group early).1, (small early).antisymm fun _ ⟨v, e⟩ => e ▸ (mem le_rfl).2 (s.start_mem.2.ge (ι_mem _))⟩
  have s' : Stays (g⁻¹ • c) := ⟨by simp [s.sharp], _, here⟩
  have top := le_sub_iff_add_le.1 (start_le here)
  refine ⟨s', fun v => ?_, ⟨sub_le_iff_le_add.2 (s.grid_le_iff.1 ?_), top⟩, fun v o => ?_,
    fun r R k => ⟨time R k, time R k ▸ s'.lt_stop (group k).1 (small k)⟩⟩
  · obtain ⟨x, m, r, j⟩ := s'.start_mem.2.ge (ι_mem v)
    have k := top.trans_lt early
    have := i.inv_mem e o (hN ▸ a.address s z l k ((group k).2.1 (by rwa [add_sub_cancel_right])) (i.real.2 r) (i.mem j))
    exact ⟨x, m, r, by rwa [← i.diag, ← mulVec_sub, inv_mulVec_mulVec] at this⟩
  · rintro _ ⟨v, rfl⟩
    rw [(s.fixes o).mem_points (isInt_nat o) s (le.trans_lt l) (by linarith), ← e, ← mulVec_mulVec, ← mem top, add_sub_cancel_right]
    exact s'.start_mem.2.ge (ι_mem _)
  · have p {t} := @mem t v
    simp only [s'.mem_points o, s.mem_points (i.ne_zero o)] at p
    have := (p ((sub_le_self _ (s'.age_nonneg v)).trans top)).1 (by linarith)
    linarith [(p (sub_le_self _ (s.age_nonneg _))).2 le_rfl]

theorem sub {A B : Matrix (Fin n) (Fin n) ℤ} {d : ℕ} (e : A * B = d) (hN : N = d * M) (hg : g.1 = A.map Int.cast) :
    Stays (g⁻¹ • c) ∧ Accurate (g⁻¹ • c) M ∧ start (g⁻¹ • c) + c.G (g • origin n) ∈ Icc (start c - c.zp d) (start c) ∧
    stop (g⁻¹ • c) + c.G (g • origin n) ∈ Icc (stop c - c.zp d) (stop c) ∧
    (∀ v ≠ 0, start (g⁻¹ • c) + c.G (g • origin n) - age (g⁻¹ • c) v = start c - age c (A *ᵥ v)) ∧
    ∀ v ≠ 0, stop (g⁻¹ • c) + c.G (g • origin n) + age (g⁻¹ • c).mirror v = stop c + age c.mirror (v ᵥ* B) - c.zp d := by
  have i : IsInt g A := hg
  have o : d ≠ 0 := left_ne_zero_of_mul (hN ▸ z)
  have k : c.zp d < duration c := lt_of_le_of_lt (by rw [hN, zParameter_mul s.sharp (hN ▸ z)]; simp [fibreWeight_nonneg]) l
  have b := a.mono ⟨M, hN⟩
  have eq := s.mirror_zp_eq_of_min_lt_duration o (min_lt_of_left_lt k)
  have e' : Bᵀ * Aᵀ = d := by rw [← transpose_mul, e, transpose_natCast]
  obtain ⟨h, j⟩ := exists_isInt e' o
  obtain ⟨s₁, -, i₁, a₁, t₁⟩ := b.sub_left s o k e (mul_one d).symm i
  obtain ⟨-, -, i₂, a₂, t₂⟩ := (b.mirror s o k).sub_left s.mirror o (by rwa [eq, s.duration_mirror]) e' (mul_one d).symm j
  obtain ⟨t, lo, hi⟩ := exists_between (lt_sub_comm.1 k)
  obtain ⟨r, r', R, m, rfl, f⟩ := (s.fixes o).exists_period (isInt_nat o) s k hi
  have := c.fibreWeight_nonneg d
  obtain ⟨S, f₁, f₂⟩ := s.flip_time (m.atomic'.2 R) ⟨by linarith, by linarith⟩
  have p : dualGL (natScalarGL o)⁻¹ = h * dualGL g⁻¹ := Units.ext (by rw [Units.val_mul, j, i.transpose, cast_mul_eq e', val_dualGL, inv_inv, val_natScalarGL, transpose_natCast])
  have m' := ((s.fixes o).next_mirror m).smul (dualGL g⁻¹)
  rw [p, _root_.mul_inv_rev, mul_smul, smul_inv_smul, ← smul_mirror (g := g⁻¹) (by simp [i.absDet])] at m'
  obtain ⟨u₁, u₂⟩ := t₁ r R hi
  have u₃ := (t₂ _ S (by linarith)).1
  have u₄ := m'.time (atomic_smul.2 S)
  have u₅ := (s₁.flip_time (atomic_smul.2 R) ⟨by linarith [i₁.2], u₂⟩).2.1
  obtain ⟨-, -, -, u₆, -, -, u₇, -⟩ := same_data m'.same
  refine ⟨s₁, (a.sub_left s z l e hN i).2.1, i₁, ⟨by linarith [i₂.2], by linarith [i₂.1]⟩, a₁, fun v o => ?_⟩
  rw [← u₇, ← mulVec_transpose]
  linarith [a₂ v o]

end Accurate
end FormsAsCovers.Tube
