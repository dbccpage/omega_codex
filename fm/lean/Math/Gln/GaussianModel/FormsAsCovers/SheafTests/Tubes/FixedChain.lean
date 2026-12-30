import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.SmallerLattices
import Mathlib.Topology.Algebra.Semigroup

noncomputable section
namespace FormsAsCovers.Tube
open Grand Grand.𝔸 Grand.Chain Set Filter Topology MeasureTheory
open Matrix hiding vec diag
open NumberField
variable {n N : ℕ} {c : Chain n} {r t : ℝ} {x : Fin n → 𝔸} {g h : GL (Fin n) 𝔸}

theorem mirror_stab : (g • c).mirror.fwd.stab r = (dualGL g • c.mirror).fwd.stab r := by
  have k (c : Chain n) (g : GL (Fin n) 𝔸) {x} (m : x ∈ c.mirror.fwd.stab r) : (dualGL g).1 *ᵥ x ∈ (g • c).mirror.fwd.stab r :=
    Radii.mem_stab_move _ (absDet_pos g⁻¹) m
  ext x
  rw [← inv_inv (dualGL g), mem_stab_inv]
  exact ⟨fun m => by simpa only [inv_smul_smul, map_inv] using k _ g⁻¹ m, fun m => mulVec_inv (dualGL g) x ▸ k c g m⟩

theorem mirror_anomaly (k : ℚ) (o : k ≠ 0) : (g⁻¹ • c).mirror.anomaly k = absDet g * c.mirror.anomaly k := by
  have e (φ : Test (Fin n) ℝ) : g • shrink k φ = shrink k (g • φ) := by ext; simp only [Test.act_apply, shrink_apply o, mulVec_smul]
  have := (g⁻¹ • c).G_shrink o (Test.mirror (origin n))
  simp only [smul_G, inv_inv, e, c.G_shrink o, integral_shrink o, integral_act, act_zero] at this
  simp [shrink_apply o, integral_origin c.dim_ne_zero] at this
  linarith

def Keeps (c : Chain n) (g : GL (Fin n) 𝔸) : Prop := ∀ r, c.Atomic r → ∀ x ∈ c.fwd.stab r, g.1 *ᵥ x ∈ c.fwd.stab r

theorem Keeps.conj (k : Keeps c g) (h) : Keeps (h⁻¹ • c) (h⁻¹ * g * h) := fun r R x m => by
  simpa only [mem_stab_inv, Units.val_mul, ← mulVec_mulVec, mulVec_inv] using k r (atomic_smul.1 R) _ (mem_stab_inv.1 m)

theorem exists_unit [NeZero N] {A : Matrix (Fin n) (Fin n) ℤ} (u : IsUnit (A.det : ZMod N)) :
    ∃ (k : GL (Fin n) Zhat) (e : Zhat), e.1 ∈ multiples N ∧ k.1 = (1 - e) • A.map Int.cast + e • 1 := by
  have : CompactSpace Zhat := isCompact_iff_compactSpace.1 isCompact_Zhat
  let W := Window.int N
  let a := A.map (Int.cast : ℤ → Zhat)
  obtain ⟨b, hb⟩ := u.exists_right_inv
  obtain ⟨b, rfl⟩ := ZMod.ringHom_surjective W.residue b
  have c : IsClosed {x : Zhat | W.residue x = 1} := by
    convert (isCompact_multiples (q := N)).isClosed.preimage (f := fun x : Zhat => (x - 1).1) (by fun_prop) using 1
    ext x
    exact Iff.trans (by simp [sub_eq_zero]) W.residue_eq_zero
  obtain ⟨e, ⟨o, b, m⟩, i⟩ := exists_idempotent_in_compact_subsemigroup (fun _ => by fun_prop) ({x | W.residue x = 1} ∩ range (a.det * ·))
    ⟨a.det * b, (map_mul ..).trans (by rw [← Int.cast_det, map_intCast]; exact hb), b, rfl⟩ ((isCompact_range (by fun_prop)).inter_left c)
    fun x ⟨p, b, m⟩ y ⟨q, _⟩ => ⟨(map_mul ..).trans (by rw [p.out, q.out, mul_one]), b * y, m ▸ (mul_assoc ..).symm⟩
  have : (e • a + (1 - e) • 1) * ((e * b) • a.adjugate + (1 - e) • 1) = 1 := by
    simp only [add_mul, mul_add, smul_mul_smul, mul_adjugate, mul_one, one_mul]
    match_scalars <;> grind
  exact ⟨⟨_, _, this, mul_eq_one_comm.1 this⟩, 1 - e, W.residue_eq_zero.1 (by simp [o.out]), by simp [a]⟩

variable [HasField n] {a : 𝓞 (Fld n)} {b : (Fld n)ˣ} {e : (Fin (frank n) → 𝓞 (Fld n)) ≃+ (Fin n → ℤ)}

variable (e) in
def toInt : Matrix (Fin (frank n)) (Fin (frank n)) (𝓞 (Fld n)) →+* Matrix (Fin n) (Fin n) ℤ where
  toFun M := LinearMap.toMatrix' (AddMonoidHom.mk' (fun u => e (M *ᵥ e.symm u)) (by simp [mulVec_add])).toIntLinearMap
  map_one' := mulVec_injective (by ext1; simp)
  map_zero' := mulVec_injective (by ext1; simp)
  map_add' _ _ := mulVec_injective (by ext1; simp [add_mulVec])
  map_mul' _ _ := mulVec_injective (by ext1; simp [← mulVec_mulVec])

@[simp] theorem toInt_mulVec (M v) : toInt e M *ᵥ e v = e (M *ᵥ v) := by simp [toInt]

theorem scalar_mulVec (a : 𝓞 (Fld n)) (v) : toInt e (a • 1) *ᵥ e v = e (a • v) := by rw [toInt_mulVec, smul_mulVec, one_mulVec]

variable (c e) in
def Acts : Prop := ∀ a : 𝓞 (Fld n), a ≠ 0 → ∃ g, IsInt g (toInt e (a • 1)) ∧ Keeps c g

def Acts.pairs (k : Acts c e) (T : t ∈ c.times 1) (i : IsInt g (toInt e (a • 1))) :
    Submodule (𝓞 (Fld n)) ((Fin (frank n) → 𝓞 (Fld n)) × (Fin (frank n) → 𝓞 (Fld n))) where
  carrier := {v | ∃ x ∈ c.group 1 t, real x = ι (e v.1) ∧ x - diag (e v.2) ∈ win g}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨x, m, r, w⟩ ⟨y, m', r', w'⟩ => ⟨x + y, add_mem m m', by simp [r, r'], by simpa [add_sub_add_comm] using add_mem w w'⟩
  smul_mem' b v := fun ⟨x, m, r, w⟩ => by
    obtain rfl | z := eq_or_ne b 0
    · exact ⟨0, by simp⟩
    obtain ⟨h, j, k⟩ := k b z
    have C : Commute g h := Commute.units_of_val (by
      rw [i, j]; exact ((((Commute.one_left _).smul_left a).map (toInt e)).map (Int.castRingHom 𝔸).mapMatrix))
    rw [c.group_of_mem T] at m ⊢
    refine ⟨_, k _ (c.atomic_radius T) x m, (j.real.2 r).trans (by rw [scalar_mulVec]; rfl), ?_⟩
    rw [Prod.smul_snd, ← scalar_mulVec, ← j.diag, ← mulVec_sub, mem_window_iff_mem_lattice, mulVec_mulVec, C.inv_left.units_val, ← mulVec_mulVec]
    exact j.mem w

def Acts.vectors (k : Acts c e) (T : t ∈ c.times 1) : Submodule (𝓞 (Fld n)) (Fin (frank n) → 𝓞 (Fld n)) where
  carrier := {v | ι (e v) ∈ points c t}
  zero_mem' := by simp
  add_mem' p q := by simpa using add_mem p.out q.out
  smul_mem' b v := fun ⟨x, m, r, w⟩ => by
    obtain rfl | z := eq_or_ne b 0
    · simp
    obtain ⟨h, j, k⟩ := k b z
    exact ⟨_, c.group_of_mem T ▸ k _ (c.atomic_radius T) x (c.group_of_mem T ▸ m), (j.real.2 r).trans (by rw [scalar_mulVec]), j.mem w⟩

theorem Acts.start_le (k : Acts c e) (s : Stays c) (T : t ∈ c.times 1) (m : ∀ i, Pi.single i 1 ∈ k.vectors T) : start c ≤ t :=
  s.grid_le_iff.1 fun _ ⟨u, o⟩ => by
    obtain ⟨v, rfl⟩ := e.surjective u
    exact o ▸ show v ∈ k.vectors T by rw [pi_eq_sum_univ' v]; exact sum_mem fun i _ => Submodule.smul_mem _ _ (m i)

theorem Stays.eventually_mem (s : Stays c) {v} (p : 0 < age c v) : ∀ᶠ t in 𝓝 (start c), ι v ∈ points c t :=
  (eventually_ge_nhds (sub_lt_self _ p)).mono fun _ => (s.mem_points (by rintro rfl; simp at p)).2

theorem Acts.exists_age (k : Acts c e) (s : Stays c) : ∃ i, age c (e (Pi.single i 1)) = 0 := by
  by_contra! z
  obtain ⟨t, l, m⟩ := (eventually_all.2 fun i => s.eventually_mem ((s.age_nonneg _).lt_of_ne' (z i))).exists_lt
  exact l.not_ge (k.start_le s (s.mem_times (l.trans s.start_lt)) m)

theorem Acts.exists_accurate (k : Acts c e) (s : Stays c) (z : N ≠ 0) (l : c.zp N < duration c) :
    ∃ k : GL (Fin n) Zhat, (∀ a : 𝓞 (Fld n), Commute (join 1 k).1 ((toInt e (a • 1)).map Int.cast)) ∧ Accurate ((join 1 k)⁻¹ • c) N := by
  have : NeZero N := ⟨z⟩
  have i : IsInt (natScalarGL z) (toInt e ((N : 𝓞 (Fld n)) • 1)) := by rw [Nat.cast_smul_eq_nsmul, nsmul_one, map_natCast]; exact isInt_nat z
  have p (j) : ∃ w, (Pi.single j 1, w) ∈ k.pairs s.start_mem.1 i := by
    obtain ⟨x, m, r, w⟩ := s.start_mem.2.ge (ι_mem (e (Pi.single j 1)))
    exact (e.surjective.exists.1 (i.dense w)).imp fun _ w => ⟨x, m, r, w⟩
  choose w p using p
  set A := toInt e (of w)ᵀ
  have q (v) : ∃ x ∈ c.group 1 (start c), real x = ι v ∧ x - diag (A *ᵥ v) ∈ win (natScalarGL z) := by
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [toInt_mulVec]
    show (v, (of w)ᵀ *ᵥ v) ∈ k.pairs s.start_mem.1 i
    convert sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ (v j) (p j) using 1
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]; exact pi_eq_sum_univ' v
    · ext1; simp [Prod.snd_sum, mulVec, dotProduct, mul_comm]
  have u : IsUnit (A.map (Int.cast : ℤ → ZMod N)) := by
    refine mulVec_surjective_iff_isUnit.1 (Finite.surjective_of_injective ((injective_iff_map_eq_zero (mulVecLin _)).2 fun v o => ?_))
    obtain ⟨v, rfl⟩ := ZMod.intCast_surjective.comp_left v
    obtain ⟨x, m, r, w⟩ := q v
    obtain ⟨r₀, r₁, R, M, t₀, t₁⟩ := (s.fixes z).exists_period i s l (lt_sub_comm.1 l)
    choose u hu using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (((Int.castRingHom _).map_mulVec A v j).trans (congrFun o j))
    rw [show A *ᵥ v = (N : Matrix _ _ ℤ) *ᵥ u by ext; simp [hu]] at w
    obtain ⟨v, rfl⟩ := M.kernel (isInt_nat z) R (s.points_le (t₁ ▸ lt_sub_iff_add_lt'.1 l)) (by rwa [← R.group_time 1, t₀]) r
      (by simpa only [sub_add_cancel] using add_mem w ((isInt_nat z).diag_mem u))
    ext; simp
  obtain ⟨K, ε, hε, hK⟩ := exists_unit (A := A) (N := N) (by rwa [Int.cast_det, ← isUnit_iff_isUnit_det])
  have val : (join 1 K).1 = (1 - ((1, ε.1) : 𝔸)) • A.map Int.cast + ((1, ε.1) : 𝔸) • 1 := by
    ext i j : 1
    show ((1 : Matrix _ _ ℝ) i j, (K.1 i j).1) = _
    by_cases o : i = j <;> simp [hK, o, Prod.ext_iff, one_apply]
  refine ⟨K, fun a => ?_, fun v => ?_⟩
  · rw [val]
    exact (((((Commute.one_right _).smul_right a).map (toInt e)).map (Int.castRingHom 𝔸).mapMatrix).smul_left _).add_left ((Commute.one_left _).smul_left _)
  obtain ⟨x, m, r, w⟩ := q v
  have inv : (join 1 K)⁻¹ = join 1 K⁻¹ := by simp [Chain.join, joinGL_inv]
  have o : c.G ((join 1 K⁻¹)⁻¹ • origin n) = 0 := by rw [unit_origin, G_origin]
  refine ⟨(join 1 K)⁻¹.1 *ᵥ x, by rwa [inv, mem_group_smul, (unit_data _).2.2.2.1, o, add_zero], by simp [inv, Chain.join, joinGL_inv, joinGL_mulVec, r], ?_⟩
  suffices finite ((join 1 K).1 *ᵥ ((join 1 K)⁻¹.1 *ᵥ x - diag v)) ∈ lattice (Fin n) N by
    rwa [Chain.join, joinGL_mulVec, finite_vec, integralGL_mem_iff ⟨K, rfl⟩] at this
  have f : A.map Int.cast *ᵥ diag v = diag (A *ᵥ v) := by ext1; simp [mulVec, dotProduct]
  rw [mulVec_sub, mulVec_inv, val, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, f]
  convert add_mem ((mem_adelicLattice_natGL_iff z).1 w) (mem_lattice.2 fun j => zsmul_mem hε ((A *ᵥ v) j - v j) : (fun j => ((A *ᵥ v) j - v j) • ε.1) ∈ _) using 1
  ext1; simp; ring

variable [IsPrincipalIdealRing (𝓞 (Fld n))]

theorem transpose_toInt (M) : (toInt (coords n).vec M)ᵀ = toInt (coords n).covec Mᵀ :=
  mulVec_injective <| funext <| (coords n).covec.surjective.forall.2 fun w => dotProduct_eq _ _ <| (coords n).vec.surjective.forall.2 fun v => by
    rw [mulVec_transpose, ← dotProduct_mulVec, toInt_mulVec, toInt_mulVec, Coords.pair, Coords.pair, mulVec_transpose, dotProduct_mulVec]

def reframe : MulAut (GL (Fin n) 𝔸) := .conj (ratGL (coords n).mat)

theorem view_reframe : view c (h * reframe g) = g⁻¹ • view c h := by simp [view, reframe, mul_smul]
theorem view_smul : view (g • c) (g * h) = view c h := by simp [view, mul_smul]
@[simp] theorem view_z : (view c h).z = c.z := smul_z ..
@[simp] theorem view_zParameter : (view c h).zp N = c.zp N := smul_fibreWeight ..

theorem view_mirror_z : (view c h).mirror.z = absDet h * c.mirror.z := by
  rw [view, z, z, mirror_anomaly _ two_ne_zero, ← mul_div_assoc, mul_max_of_nonneg _ _ (absDet_pos h).le]; simp

theorem view_mirror_zParameter : (view c h).mirror.zp N = absDet h * c.mirror.zp N := by
  obtain rfl | z := eq_or_ne N 0
  · simp [zp, anomaly, shrink]
  rw [view, zp, zp, mirror_anomaly _ (by simpa), mul_max_of_nonneg _ _ (absDet_pos h).le]; simp

theorem isInt_mult (o : b.1 = a) : IsInt (reframe.symm (multGL n b)) (toInt (coords n).vec (a • 1)) := by
  have : mult n b.1 * (coords n).mat.1 = (coords n).mat.1 * (toInt (coords n).vec (a • 1)).map (Int.cast : ℤ → ℚ) := ext_of_mulVec_single fun j => by
    obtain ⟨v, e⟩ := (coords n).vec.surjective (Pi.single j 1)
    have f (A : Matrix (Fin n) (Fin n) ℤ) (u : Fin n → ℤ) : (A.map Int.cast *ᵥ fun i => (u i : ℚ)) = fun i => ((A *ᵥ u) i : ℚ) := by ext; simp [mulVec, dotProduct]
    rw [show Pi.single j 1 = fun i => ((coords n).vec v i : ℚ) by ext; simp [e, Pi.single_apply], ← mulVec_mulVec, ← mulVec_mulVec, f, scalar_mulVec,
      Coords.mat_vec, Coords.mat_vec, mult_restrictionCoordinates, o]; rfl
  rw [IsInt, reframe, MulAut.conj_symm_apply, multGL_eq, ← map_inv, ← map_mul, ← map_mul]
  have val (γ : GL (Fin n) ℚ) : (ratGL γ).1 = γ.1.map (algebraMap ℚ 𝔸) := rfl
  rw [val, Units.val_mul, Units.val_mul, val_unitsMulGL, mul_assoc, this, Units.inv_mul_cancel_left]; ext1; simp

theorem reframe_mem (k : ∀ a : 𝓞 (Fld n), Commute g.1 ((toInt (coords n).vec (a • 1)).map Int.cast)) : reframe g ∈ linearGL n := by
  have p {b : (Fld n)ˣ} {a : 𝓞 (Fld n)} (o : b.1 = a) : Commute (reframe g) (multGL n b) := by
    rw [← reframe.apply_symm_apply (multGL n b)]; exact (Commute.units_of_val (isInt_mult o ▸ k a)).map reframe
  refine mem_linearGL.2 fun b => ?_
  obtain ⟨⟨x, y⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 (Fld n))) b.1
  obtain ⟨u, hu⟩ := IsLocalization.map_units (Fld n) y
  simpa using ((p (b := b * u) (a := x) (by rwa [Units.val_mul, hu])).mul_right (p hu).inv_right).eq

theorem conj_mult (m : h ∈ linearGL n) (b) : (h * ratGL (coords n).mat)⁻¹ * multGL n b * (h * ratGL (coords n).mat) = reframe.symm (multGL n b) := by
  rw [mul_assoc, ← mul_assoc _ h, ← mem_linearGL.1 m]; simp [reframe, mul_assoc]

theorem Stays.sharp_view (s : Stays (view c h)) : c.z = 0 ∧ c.mirror.z = 0 :=
  ⟨view_z.symm.trans s.sharp, by simpa [view_mirror_z, (absDet_pos h).ne'] using s.mirror.sharp⟩

theorem keeps_mult (f : c.IsFixed) (z : c.z = 0) (o : b.1 = a) : Keeps c (multGL n b) := fun r R x => by
  rw [← R.group_time 1, val_multGL, o]; exact f.int_mem_group 1 z a

theorem fixes_mult (f : c.IsFixed) (z : c.z = 0) (z' : c.mirror.z = 0) (o : b.1 = a) : Fixes c (multGL n b) (c.fieldAnomaly b) (c.fieldMirror.fieldAnomaly b) :=
  ⟨f.G_mult b, by simp, f.fieldAnomaly_nonneg z (o ▸ c.prime.valuation_le_one a), f.isFixed_fieldMirror.fieldAnomaly_nonneg (by simpa) (o ▸ c.fieldMirror.prime.valuation_le_one a)⟩

namespace Stays
variable (s : Stays (view c h)) (f : c.IsFixed) (m : h ∈ linearGL n)
include s f m

theorem fixes_view (o : b.1 = a) : Fixes (view c h) (reframe.symm (multGL n b)) (c.fieldAnomaly b) (absDet h * c.fieldMirror.fieldAnomaly b) := by
  have := (fixes_mult f s.sharp_view.1 s.sharp_view.2 o).conj (h * ratGL (coords n).mat)
  rwa [conj_mult m, map_mul absDet, absDet_rationalGL, mul_one] at this

theorem acts : Acts (view c h) (coords n).vec := fun a z =>
  ⟨_, isInt_mult (b := .mk0 (a : Fld n) (by simpa using z)) rfl, conj_mult m _ ▸ (keeps_mult f s.sharp_view.1 (a := a) rfl).conj _⟩

theorem acts_mirror : Acts (view c h).mirror (coords n).covec := fun a z => by
  obtain ⟨b, o⟩ : IsUnit (a : Fld n) := by simpa
  refine ⟨dualGL (reframe.symm (multGL n b))⁻¹, by simpa only [transpose_toInt, transpose_smul, transpose_one] using (isInt_mult o).transpose, ?_⟩
  have k := ((keeps_mult f.isFixed_fieldMirror (by simp [s.sharp_view.2]) o).conj (twist n)).conj (dualGL (h * ratGL (coords n).mat))
  have e : (twist n)⁻¹ * multGL n b * twist n = (dualGL (multGL n b))⁻¹ := by
    conv_lhs => rw [← inv_inv (multGL n b), ← inverseTransposeOverField_multGL, inverseTransposeOverField_eq]
    simp [mul_assoc]; simp [← mul_assoc]
  rw [e, twist_inv, twist_fmirror] at k
  simp only [Keeps, Atomic, view, mirror_stab, ← conj_mult m] at k ⊢
  simpa only [map_inv, map_mul, _root_.mul_inv_rev, inv_inv, mul_assoc] using k

theorem exists_left : ∃ i, left (view c h) i = 0 := (s.acts f m).exists_age s
theorem exists_right : ∃ i, right (view c h) i = 0 := (s.acts_mirror f m).exists_age s.mirror

theorem fieldAnomaly_mirror (e : b.1 = a) (l : min (c.fieldAnomaly b) (absDet h * c.fieldMirror.fieldAnomaly b) < duration (view c h)) :
    absDet h * c.fieldMirror.fieldAnomaly b = c.fieldAnomaly b := (s.fixes_view f m e).eq (isInt_mult e) s l

theorem age_smul (e : b.1 = a) (l : c.fieldAnomaly b < duration (view c h)) {v} (z : v ≠ 0) :
    age (view c h) ((coords n).vec (a • v)) = age (view c h) ((coords n).vec v) + c.fieldAnomaly b := by
  rw [← scalar_mulVec, (s.fixes_view f m e).age (isInt_mult e) s l (by simpa)]

theorem exists_accurate (z : N ≠ 0) (l : c.zp N < duration (view c h)) : ∃ k, ratGL (coords n).mat * join 1 k * (ratGL (coords n).mat)⁻¹ ∈ linearGL n ∧
    Accurate ((join 1 k)⁻¹ • view c h) N := ((s.acts f m).exists_accurate s z (by simpa)).imp fun _ => .imp_left reframe_mem

theorem exists_move (z : N ≠ 0) (l : c.zp N < duration (view c h)) (S : Finset (Fin (frank n))) : ∃ h' ∈ linearGL n, absDet h' = absDet h ∧
    Stays (view c h') ∧ term (view c h') = term (view c h) ∧ ∃ r, ∀ i, left (view c h') i = left (view c h) i + (if i ∈ S then c.zp N else 0) - r := by
  obtain ⟨k, mk, acc⟩ := s.exists_accurate f m z l
  have inv : (join 1 k)⁻¹ = join 1 k⁻¹ := by simp [Chain.join, joinGL_inv]
  obtain ⟨s₁, -, -, -, -, d₁, d₂, d₃⟩ := inv ▸ unit_data (c := view c h) k⁻¹
  replace s₁ := s₁.2 s
  have zp : ((join 1 k)⁻¹ • view c h).zp N = c.zp N := by simp
  rw [← d₁, ← zp] at l
  have e : toInt (coords n).vec (diagonal fun i => if i ∈ S then N else 1) * toInt (coords n).vec (diagonal fun i => if i ∈ S then 1 else N) = N := by
    rw [← map_mul, ← map_natCast (toInt (coords n).vec), diagonal_mul_diagonal, ← diagonal_natCast]
    congr 2; ext1; split_ifs <;> simp
  obtain ⟨g, i⟩ := exists_isInt e z
  obtain ⟨s₂, -, -, -, p, q⟩ := acc.sub s₁ z l e (mul_one N).symm i
  have one (i : Fin (frank n)) : (Pi.single i N : _ → 𝓞 (Fld n)) = N • Pi.single i 1 := by rw [← Pi.single_smul, nsmul_one]
  replace p (i) := p ((coords n).vec (Pi.single i 1)) (by simp)
  replace q (i) := q ((coords n).covec (Pi.single i 1)) (by simp)
  simp only [← mulVec_transpose, transpose_toInt, toInt_mulVec, diagonal_transpose, diagonal_mulVec_single, mul_one] at p q
  have a₁ (i) := s₁.age_nsmul (v := (coords n).vec (Pi.single i 1)) z l (by simp)
  have zm := s₁.mirror_zp_eq_of_min_lt_duration z (min_lt_of_left_lt l)
  have a₂ (i) := s₁.mirror.age_nsmul (v := (coords n).covec (Pi.single i 1)) z (by rwa [zm, s₁.duration_mirror]) (by simp)
  simp only [← map_nsmul, ← one, zm, zp] at a₁ a₂
  refine ⟨h * reframe (join 1 k) * reframe g, mul_mem (mul_mem m mk) (reframe_mem fun a => ?_), by simp [reframe, i.absDet, Chain.join, absDet_joinGL _ ⟨k, rfl⟩], ?_⟩
  · rw [i]; exact (((Commute.one_right _).smul_right a).map (toInt _)).map (Int.castRingHom 𝔸).mapMatrix
  simp only [view_reframe, funext_iff, term, left, right, ← d₁, ← d₂, ← d₃]
  refine ⟨s₂, fun j => ?_, start ((join 1 k)⁻¹ • view c h) - start (g⁻¹ • (join 1 k)⁻¹ • view c h) - ((join 1 k)⁻¹ • view c h).G (g • origin n), fun j => ?_⟩ <;>
    specialize p j <;> specialize q j <;> by_cases o : j ∈ S <;> simp only [o, ↓reduceIte, duration] at p q ⊢ <;> linarith [a₁ j, a₂ j]

end Stays
end FormsAsCovers.Tube
