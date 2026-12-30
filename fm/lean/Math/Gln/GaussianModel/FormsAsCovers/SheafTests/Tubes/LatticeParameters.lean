import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.GreenFunction

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
variable {n N : ℕ} {c c' : Chain n} {a b r r' t : ℝ} {v : Fin n → ℤ} {x y : Fin n → 𝔸} {g h : GL (Fin n) 𝔸} {A : Matrix (Fin n) (Fin n) ℤ}

@[simp] theorem mulVec_inv (g : GL (Fin n) 𝔸) (x) : g.1 *ᵥ g⁻¹.1 *ᵥ x = x := inv_mulVec_mulVec g⁻¹ x

theorem mem_stab_inv : x ∈ (g⁻¹ • c).fwd.stab r ↔ g.1 *ᵥ x ∈ c.fwd.stab r := by
  rw [← (c.carries_smul g⁻¹).mem_stab_iff (u := g.1 *ᵥ x), inv_mulVec_mulVec]; rfl

@[simp] theorem atomic_smul : (g • c).Atomic r ↔ c.Atomic r := (c.carries_smul g).atomic

theorem upto_smul (φ) : (g • c).upto r φ = c.upto r (g⁻¹ • φ) - φ 0 * c.G (g⁻¹ • origin n) := (c.carries_smul g).upto_eq r φ

theorem integral_act (g : GL (Fin n) 𝔸) (φ : Test (Fin n) ℝ) : ∫ x, (g • φ) x = absDet g * ∫ x, φ x := by
  simp only [Test.act_apply, integral_mulVec, map_inv, inv_inv, smul_eq_mul]

theorem act_zero (g : GL (Fin n) 𝔸) (φ : Test (Fin n) ℝ) : (g • φ) 0 = φ 0 := by simp

theorem mirror_green : (g • c).mirror.fwd.green a b = ENNReal.ofReal (absDet g⁻¹) • (dualGL g • c.mirror).fwd.green a b :=
  congrArg (ENNReal.ofReal (absDet g⁻¹) • ·) (c.mirror.carries_smul (dualGL g) a b)

theorem smul_mirror (e : absDet g = 1) : (g • c).mirror = dualGL g • c.mirror :=
  ext_of_green (by ext a b : 2; simp [mirror_green, e]) rfl rfl

def win (g : GL (Fin n) 𝔸) : AddSubgroup (Fin n → 𝔸) := (lattice (Fin n) 1).comap (.mk' (fun x => finite (g⁻¹.1 *ᵥ x)) (by simp [mulVec_add]))

theorem mem_window_iff_mem_lattice : x ∈ win g ↔ finite (g⁻¹.1 *ᵥ x) ∈ lattice (Fin n) 1 := .rfl
theorem mem_adelicLattice_one_iff : x ∈ win 1 ↔ finite x ∈ lattice (Fin n) 1 := by simp [mem_window_iff_mem_lattice]
theorem mulVec_mem_adelicLattice_iff : g.1 *ᵥ x ∈ win g ↔ finite x ∈ lattice (Fin n) 1 := by rw [mem_window_iff_mem_lattice, inv_mulVec_mulVec]
theorem mulVec_mem_adelicLattice_mul_iff : g.1 *ᵥ x ∈ win (g * h) ↔ x ∈ win h := by
  rw [mem_window_iff_mem_lattice, _root_.mul_inv_rev, Units.val_mul, ← mulVec_mulVec, inv_mulVec_mulVec, mem_window_iff_mem_lattice]

theorem real_inj : real (g.1 *ᵥ x) = real (g.1 *ᵥ y) ↔ real x = real y := by
  refine ⟨fun e => ?_, fun e => by rw [real_mulVec, real_mulVec, e]⟩
  rw [← inv_mulVec_mulVec g x, real_mulVec, e, ← real_mulVec, inv_mulVec_mulVec]

theorem real_eq_zero : real (g.1 *ᵥ x) = 0 ↔ real x = 0 := by simpa using real_inj (g := g) (x := x) (y := 0)

variable (c) in
structure IsLatticeParameter (K : Set (Fin n → 𝔸)) (f : ℝ → ℝ) : Prop where
  sharp : c.z = 0
  compact : IsCompact K
  sub {a b : ℝ} : c.Atomic b → a ≤ b → f b - f a = (c.fwd.green a b).real K
  tendsto : Tendsto (fun a => f a - c.upto a (origin n)) atBot (𝓝 0)

theorem IsLatticeParameter.le {K K' f f'} (k : IsLatticeParameter c K f) (k' : IsLatticeParameter c K' f') (R : c.Atomic r) (l : ∀ x ∈ c.fwd.stab r, x ∈ K → x ∈ K') : f r ≤ f' r := by
  refine sub_nonpos.1 (ge_of_tendsto ((k.tendsto.sub k'.tendsto).trans_eq (by rw [sub_zero])) ((eventually_le_atBot r).mono fun a e => ?_))
  have : (c.fwd.green a r).real K ≤ (c.fwd.green a r).real K' :=
    ENNReal.toReal_mono ((c.fwd.finiteOnCompacts a r).1 k'.compact).ne (measure_mono_ae (((c.beginsSharp k.sharp).ae_mem R a).mono l))
  linarith [k.sub R e, k'.sub R e]

theorem latticeParameter_box_zero (z : c.z = 0) (N : ℕ) [NeZero N] : IsLatticeParameter c (box 0 N) (c.time N) :=
  ⟨z, isCompact_box .., (c.beginsSharp z).time_sub N, ((c.beginsSharp z).timed N).tendsto⟩

variable (c) in
def hour (g : GL (Fin n) 𝔸) (r : ℝ) : ℝ := (g⁻¹ • c).time 1 r + c.G (g • origin n)

@[simp] theorem hour_one : hour c 1 r = c.time 1 r := by simp [hour]

theorem latticeParameter_adelicLattice (z : c.z = 0) (g) : IsLatticeParameter c {x | real x = 0 ∧ x ∈ win g} (hour c g) := by
  have k := latticeParameter_box_zero (c := g⁻¹ • c) (by simpa) 1
  have e : {x | real x = 0 ∧ x ∈ win g} = (g⁻¹.1 *ᵥ ·) ⁻¹' box 0 (1 : ℕ) := by rw [box_eq]; ext; exact and_congr_left' real_eq_zero.symm
  refine ⟨z, e ▸ (mulEquiv g⁻¹).toHomeomorph.isCompact_preimage.2 k.compact, fun {a b} B l => ?_, ?_⟩
  · rw [hour, hour, add_sub_add_right_eq_sub, k.sub (atomic_smul.2 B) l, e, ← map_measureReal_apply (by fun_prop) k.compact.measurableSet, c.carries_smul]; rfl
  · convert k.tendsto.add (c.tendsto_upto_atBot (φ := g • origin n - origin n) (by simp)) using 2
    · rw [upto_smul, hour, inv_inv, map_sub, origin_zero]; ring
    · simp

theorem hour_le (z : c.z = 0) (R : c.Atomic r) (l : ∀ x ∈ c.fwd.stab r, real x = 0 → x ∈ win g → x ∈ win h) : hour c g r ≤ hour c h r :=
  (latticeParameter_adelicLattice z g).le (latticeParameter_adelicLattice z h) R fun x m k => ⟨k.1, l x m k.1 k.2⟩

structure Match (c : Chain n) (r : ℝ) (c' : Chain n) (r' : ℝ) : Prop where
  same : Same c c'
  upto (φ) : c.upto r φ = c'.upto r' φ

theorem exists_match (e : Same c c') (R : c.Atomic r) : ∃ r', Match c r c' r' :=
  ⟨c'.radius 1 (c.time 1 r), e, fun φ => by
    rw [← c'.before_eq_upto 1 (e.times 1 ▸ R.time_mem 1), ← e.before 1, c.before_eq_upto 1 (R.time_mem 1), R.radius_time 1]⟩

namespace Match
variable (m : Match c r c' r')
include m

protected theorem symm : Match c' r' c r := ⟨m.1.symm, fun φ => (m.2 φ).symm⟩
protected theorem smul (g : GL (Fin n) 𝔸) : Match (g • c) r (g • c') r' := ⟨m.1.smul g, fun φ => by rw [upto_smul, upto_smul, m.2, m.1.G]⟩

protected theorem mirror : Match c.mirror (-r) c'.mirror (-r') := ⟨m.1.mirror, fun φ => by
  have a := c.mirror.upto_add_mirror (-r) φ
  rw [m.1.mirror.G, ← c'.mirror.upto_add_mirror (-r')] at a
  simpa [m.2] using a⟩

theorem stab : c.fwd.stab r = c'.fwd.stab r' := by ext; simp only [mem_stab_iff_upto, m.2, m.1.G]
theorem atomic : c.Atomic r ↔ c'.Atomic r' := by rw [Atomic, Atomic, m.stab]

theorem time (R : c.Atomic r) : c.time 1 r = c'.time 1 r' :=
  have R' := m.atomic.1 R
  c'.eq_of_before 1 (m.1.times 1 ▸ R.time_mem 1) (R'.time_mem 1) fun φ => by
    rw [c'.before_eq_upto 1 (R'.time_mem 1), ← m.1.before 1, c.before_eq_upto 1 (R.time_mem 1), R.radius_time 1, R'.radius_time 1, m.2]

end Match

theorem unit_origin (k : GL (Fin n) Zhat) : (join 1 k)⁻¹ • origin n = origin n := by
  ext x
  rw [Test.act_apply, inv_inv, Chain.join, joinGL_mulVec]
  exact origin_congr (by simp) (integralGL_mem_iff ⟨k, rfl⟩)

theorem unit_data (k : GL (Fin n) Zhat) : (Stays (join 1 k • c) ↔ Stays c) ∧ points (join 1 k • c) = points c ∧ enter (join 1 k • c) = enter c ∧
    start (join 1 k • c) = start c ∧ stop (join 1 k • c) = stop c ∧ duration (join 1 k • c) = duration c ∧ age (join 1 k • c) = age c ∧
    age (join 1 k • c).mirror = age c.mirror := by
  have o := @unit_origin n
  have p (c : Chain n) (k : GL (Fin n) Zhat) : points (join 1 k • c) = points c := by ext t u; simpa [o] using points_smul (c := c) (t := t) (u := u) 1 k
  have d (c : Chain n) (k) := data_congr (c.smul_z _) (by ext; simp [mem_times_smul, o]) (p c k)
  obtain ⟨a, b, e, f, g, h⟩ := d c k
  refine ⟨a, p c k, b, e, f, g, h, ?_⟩
  have e : dualGL (join 1 k) = join 1 ⟨k⁻¹.1ᵀ, k.1ᵀ, by rw [← transpose_mul, k.mul_inv, transpose_one], by rw [← transpose_mul, k.inv_mul, transpose_one]⟩ := by
    ext i j : 2
    exact Prod.ext (congrFun₂ (transpose_one (n := Fin n) (α := ℝ)) i j) rfl
  rw [smul_mirror (by simp [Chain.join, absDet_joinGL _ ⟨k, rfl⟩]), e]
  exact (d _ _).2.2.2.2.2

def IsInt (g : GL (Fin n) 𝔸) (A : Matrix (Fin n) (Fin n) ℤ) : Prop := g.1 = A.map Int.cast

theorem exists_diag {q : Fin n → ℚ} (m : finite (rat q) ∈ lattice (Fin n) 1) : ∃ v, diag v = rat q := by
  choose w h using ratToFinite_mem_lattice.1 (finite_rat q ▸ m)
  exact ⟨w, diag_eq.trans (congrArg _ (funext (by simpa using h)))⟩

namespace IsInt
variable (i : IsInt g A)
include i

theorem diag (v) : g.1 *ᵥ diag v = diag (A *ᵥ v) := by rw [i]; ext1; simp [mulVec, dotProduct]
theorem rat (v) : g.1 *ᵥ rat v = rat (A.map Int.cast *ᵥ v) := by rw [i]; ext1; simp [mulVec, dotProduct, -Prod.algebraMap_apply]
theorem real : real (g.1 *ᵥ x) = ι (A *ᵥ v) ↔ real x = ι v := by rw [← real_diag, ← i.diag, real_inj, real_diag]

theorem mem {q} (m : finite x ∈ lattice (Fin n) q) : finite (g.1 *ᵥ x) ∈ lattice (Fin n) q := by
  rw [finite_mulVec, i]; exact mulVec_mem_of_integral (by simp) m

theorem le (m : x ∈ win g) : finite x ∈ lattice (Fin n) 1 := mulVec_inv g x ▸ i.mem m
theorem diag_mem (v) : Tube.diag (A *ᵥ v) ∈ win g := i.diag v ▸ mulVec_mem_adelicLattice_iff.2 (finite_diag_mem v)
theorem injective : Function.Injective (A *ᵥ ·) := fun v w (e : _ = A *ᵥ w) => ι_injective (by rw [← real_diag, ← i.real, i.diag, ← e, real_diag])
theorem ne_zero (z : v ≠ 0) : A *ᵥ v ≠ 0 := fun e => z (i.injective (by simpa using e))
theorem transpose : IsInt (dualGL g⁻¹) Aᵀ := by rw [IsInt, val_dualGL, inv_inv, i]; rfl

theorem dense (m : finite x ∈ lattice (Fin n) 1) : ∃ v, x - Tube.diag v ∈ win g := by
  obtain ⟨q, k⟩ := exists_sub_mem_lattice one_ne_zero (finite (g⁻¹.1 *ᵥ x))
  rw [← finite_rat, ← map_sub, ← mulVec_mem_adelicLattice_iff (g := g), mulVec_sub, mulVec_inv, i.rat] at k
  obtain ⟨v, e⟩ := exists_diag (by simpa only [map_sub, sub_sub_cancel] using sub_mem m (i.le k))
  exact ⟨v, e ▸ k⟩

theorem absDet : absDet g = 1 := by
  have z : (A.det : ℚ) ≠ 0 := Int.cast_ne_zero.2 fun e => let ⟨_, a, b⟩ := exists_mulVec_eq_zero_iff.2 e; i.ne_zero a b
  refine inorm_of_rat (.mk0 _ z) ?_
  rw [GeneralLinearGroup.val_det_apply, i, Units.val_mk0, map_intCast, Int.cast_det]

theorem exists_of_mem (m : Tube.diag v ∈ win g) : ∃ w, A *ᵥ w = v := by
  obtain ⟨q, e⟩ := (mulVec_surjective_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).2 (mulVec_injective_iff_isUnit.1 fun p q e =>
    rat_injective ((mulEquiv g).injective (show g.1 *ᵥ _ = g.1 *ᵥ _ by rw [i.rat, i.rat, e]))) fun i => v i
  rw [diag_eq, ← e, ← i.rat, mulVec_mem_adelicLattice_iff] at m
  obtain ⟨w, k⟩ := exists_diag m
  exact ⟨w, ι_injective (by rw [← real_diag, ← i.diag, k, i.rat, e, ← diag_eq, real_diag])⟩

end IsInt
end FormsAsCovers.Tube
