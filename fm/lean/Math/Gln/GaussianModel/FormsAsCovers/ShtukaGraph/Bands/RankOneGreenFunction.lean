import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.DensityTimes
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.ThetaSeriesMinorant
import Gln.GaussianModel.AllRanks.TestFunctions.LocalComponents

namespace FormsAsCovers.Graph.GraphBandOrders
open Grand Grand.𝔸 Grand.Chain Real Set MeasureTheory FormsAsCovers.Tube
open Matrix hiding vec diag
open scoped SchwartzMap RealInnerProductSpace
noncomputable section
variable {d : ℕ} {c : Chain d} {r t σ σ' : ℝ} {u : Euc (Fin d)} {x ξ : Fin d → 𝔸} {φ : Test (Fin d) ℝ} {F : 𝓢(Euc (Fin d), ℝ)} {g : Euc (Fin d) → ℝ}
  {O : Euc (Fin d) ≃ₗᵢ[ℝ] Euc (Fin d)}
local notation "V" => Euc (Fin d)

variable (d) in
def quarter : Matrix (Fin d) (Fin d) ℝ := .of fun i j => (i : ℕ) - (j : ℕ)

structure Turns (c : Chain d) : Prop where
  points {t : ℝ} {u : V} : u ∈ points c t → WithLp.toLp 2 (quarter d *ᵥ u) ∈ points c t
  core : ∃ J : Matrix (Fin d) (Fin d) 𝔸, (d = 1 ∨ d = 2 ∧ J * J = -1) ∧ ∀ x ∈ c.core, J *ᵥ x ∈ c.core

theorem Turns.two (h : Turns c) : d ≤ 2 := by obtain ⟨_, e, -⟩ := h.core; omega

theorem anisotropic {K : Type} [Field K] (n : ∀ s : K, s * s ≠ -1) {J : Matrix (Fin d) (Fin d) K} (h : d = 1 ∨ d = 2 ∧ J * J = -1) {y η : Fin d → K}
    {i} (z : y i ≠ 0) (a : η ⬝ᵥ y = 0) (b : η ⬝ᵥ J *ᵥ y = 0) (j) : η j = 0 := by
  obtain rfl | ⟨rfl, h⟩ := h
  · simpa [dotProduct, Subsingleton.elim 0 i, Subsingleton.elim j i, z] using a
  have e : (J *ᵥ J *ᵥ y) i = -y i := by rw [mulVec_mulVec, h, neg_mulVec, one_mulVec]; rfl
  have k : (J *ᵥ y) i = J i 0 * y 0 + J i 1 * y 1 := by simp [mulVec, dotProduct]
  generalize J *ᵥ y = w at b e k
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at a b e
  by_contra o
  have D : w 0 * y 1 = y 0 * w 1 := mul_left_cancel₀ o (by
    fin_cases j <;> dsimp
    · linear_combination y 1 * b - w 1 * a
    · linear_combination w 0 * a - y 0 * b)
  exact n (w i / y i) (by field_simp; clear h n a b; fin_cases i <;> dsimp at * <;> grind)

theorem eq_zero_of_psi {x : 𝔸} (h : ∀ a, psi (a * x) = 1) : x = 0 := by
  refine Prod.ext (by_contra fun z : x.1 ≠ 0 => ?_) (ext_ev fun p _ => by_contra fun z => ?_)
  · have := h ((2 * x.1)⁻¹, 0)
    rw [psi_of_mem (by simp), 𝔸.fourierChar_eq_one] at this
    obtain ⟨m, e⟩ := this
    have : (2 * m : ℝ) = 1 := by rw [e, Prod.fst_mul]; field_simp
    norm_cast at this; omega
  rw [Prod.snd_zero, map_zero] at z
  have := h (0, 𝔸.single p ((p : ℚ_[p])⁻¹ / ev p x.2))
  rw [Prod.mul_def, zero_mul, psi_finite_eq_one, mem_Zhat_iff] at this
  exact (Fact.out : p.Prime).one_lt.not_ge (by simpa [z] using this p)

theorem ev_of_isLocal {p : ℕ} [k : Fact p.Prime] {y : Fin d → 𝔸f} (l : IsLocal 2 y) (n : p ≠ 2) (i) : ev p (y i) = 0 := by
  have e : ‖(2 : ℚ_[p])‖ = 1 := mod_cast Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes k.out Nat.prime_two).2 n)
  simpa [map_ofNat, e] using (((continuous_ev p).comp (continuous_apply i)).tendsto 0 |>.comp l).norm

theorem two_adic (s : ℚ_[2]) : s * s ≠ -1 := fun h => by
  have n : ‖s‖ * ‖s‖ = 1 := by simpa using congrArg norm h
  let a : ℤ_[2] := ⟨s, by nlinarith [norm_nonneg s]⟩
  exact (by decide : ∀ b : ZMod (2 ^ 2), b * b ≠ -1) (PadicInt.toZModPow 2 a) (by rw [← map_mul, show a * a = -1 from Subtype.ext h, map_neg, map_one])

theorem Turns.perp_line (h : Turns c) {K : Type} [Field K] (n : ∀ s : K, s * s ≠ -1) (f : 𝔸 →+* K) (m : ∀ a : 𝔸, a • x ∈ c.core) {i} (z : f (x i) ≠ 0)
    (p : ξ ∈ perp c.core) (j) : f (ξ j) = 0 := by
  obtain ⟨J, e, k⟩ := h.core
  have o {x} (m : ∀ a : 𝔸, a • x ∈ c.core) : f ∘ ξ ⬝ᵥ f ∘ x = 0 := by
    rw [← f.map_dotProduct, eq_zero_of_psi (x := ξ ⬝ᵥ x) fun a => by simpa [mul_comm] using p _ (m a), map_zero]
  refine anisotropic n (J := f.mapMatrix J) (e.imp_right (.imp_right fun e => by rw [← map_mul, e, map_neg, map_one])) (y := f ∘ x) z (o m) ?_ j
  exact .trans (congrArg _ (funext fun i => (f.map_mulVec J x i).symm)) (o fun a => mulVec_smul J a x ▸ k _ (m a))

theorem Turns.perp_real (h : Turns c) : HasRealLine c.core → ξ ∈ perp c.core → real ξ = 0
  | ⟨u, z, m⟩, p => by
    obtain ⟨i, z⟩ := not_forall.1 (mt PiLp.ext z)
    exact PiLp.ext (h.perp_line (fun s _ => by nlinarith [mul_self_nonneg s]) (.fst ℝ 𝔸f) (x := vec u 0) (fun a => by convert m a.1; ext <;> simp) (i := i) z p)

theorem exists_ev (h : HasLineAt 2 c.core) : ∃ (x : Fin d → 𝔸) (i : _), ev 2 (x i).2 ≠ 0 ∧ ∀ a : 𝔸, a • x ∈ c.core := by
  obtain ⟨y, z, l, m⟩ := h
  obtain ⟨i, z⟩ := Function.ne_iff.1 z
  refine ⟨vec 0 y, i, fun e => z (ext_ev fun p _ => ?_), fun a => by convert m a.2; ext1; exact Prod.ext (by simp) rfl⟩
  obtain rfl | n := eq_or_ne p 2
  · simpa using e
  · simpa using ev_of_isLocal l n i

theorem Turns.perp_two (h : Turns c) (n : ¬HasRealLine c.core) (p : ξ ∈ perp c.core) (j) : ev 2 (ξ j).2 = 0 :=
  have ⟨_, i, z, m⟩ := exists_ev (c.hasLine_core.resolve_left n 2 Nat.prime_two)
  h.perp_line two_adic ((ev 2).comp (.snd ℝ 𝔸f)) m (i := i) z p j

theorem second_half_eq_zero (h : ∀ ξ ∈ perp c.core, Test.mirror φ ξ = 0) : c.late φ = 0 := by
  have k {φ} (h : ∀ ξ ∈ perp c.core, Test.mirror φ ξ = 0) : 0 ≤ c.late φ := c.tailPart_nonneg (by simpa using h 0 (zero_mem _)) fun ξ p => (h ξ p).ge
  exact le_antisymm (by simpa using k (φ := -φ) (by simpa using h)) (k h)

theorem exists_matrix [NeZero d] (σ O) : ∃ g : Matrix (Fin d) (Fin d) ℝ, |g.det| = exp (-σ) ∧ ∀ u : V, WithLp.toLp 2 (g *ᵥ u) = exp (-σ / d) • (O : V ≃ₗᵢ[ℝ] V) u := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have := O.toMatrix_mem_unitaryGroup b b
  refine ⟨exp (-σ / d) • O.toMatrix b.toBasis b.toBasis, ?_, fun u => ?_⟩
  · rw [det_smul, abs_mul, Fintype.card_fin, exp_div_pow, abs_exp, mul_eq_left₀ (exp_ne_zero _)]
    exact (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 (det_of_mem_unitary this).1)
  · rw [smul_mulVec]; exact congrArg (fun w => WithLp.toLp 2 (exp (-σ / d) • w)) (O.toLinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis u)

theorem exists_rotation [NeZero d] (two : d ≤ 2) (n : ‖u‖ = 1) : ∃ O : V ≃ₗᵢ[ℝ] V, (∀ w : V, (O (WithLp.toLp 2 (quarter d *ᵥ w))).ofLp = quarter d *ᵥ O w) ∧
    ∀ v, ∃ a b : ℤ, O (ι v) = a • u + b • WithLp.toLp 2 (quarter d *ᵥ u) := by
  have s := EuclideanSpace.real_norm_sq_eq u
  rw [n] at s
  let j : Fin d := ⟨d - 1, Nat.sub_one_lt (NeZero.ne d)⟩
  let A := u 0 • 1 + u j • quarter d
  have e : d = 1 ∨ d = 2 := by have := NeZero.ne d; omega
  refine ⟨LinearIsometry.toLinearIsometryEquiv ⟨toEuclideanLin A, fun w => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_⟩ rfl, fun w => ?_, fun v => ⟨v 0, v j, ?_⟩⟩
  · change ‖WithLp.toLp 2 (A *ᵥ w)‖ ^ 2 = _
    simp only [EuclideanSpace.real_norm_sq_eq]
    obtain rfl | rfl := e <;> simp [A, j, quarter, mulVec, dotProduct] at s ⊢ <;> grind
  · change A *ᵥ quarter d *ᵥ w = quarter d *ᵥ A *ᵥ w
    simp [A, add_mul, mul_add]
  · change WithLp.toLp 2 (A *ᵥ ι v) = _
    ext i; obtain rfl | rfl := e <;> fin_cases i <;> simp [A, j, quarter, mulVec, dotProduct] <;> ring

variable [NeZero d]

theorem Turns.lattice (h : Turns c) (z : c.z = 0) (m : t ∈ c.times 1) (n : FormsAsCovers.Tube.points c t ≠ ⊥) : ∃ σ O, t ∈ timesAt c σ ∧
    (FormsAsCovers.Tube.points c t : Set V) = range (node σ O) ∧ ∀ w : V, (O (WithLp.toLp 2 (quarter d *ᵥ w))).ofLp = quarter d *ᵥ O w := by
  obtain ⟨w, a, b⟩ := (AddSubgroup.bot_or_exists_ne_zero _).resolve_left n
  obtain ⟨u, ⟨mem, ne, le⟩, least⟩ := exists_min_image {u | u ∈ FormsAsCovers.Tube.points c t ∧ u ≠ 0 ∧ ‖u‖ ≤ ‖w‖} norm
    (((c.finite_atoms (.sym 1) z m ‖w‖).image Prod.fst).subset fun u k => ⟨(u, 0), ⟨mem_atoms.2 k.1, k.2.2⟩, rfl⟩) ⟨w, a, b, le_rfl⟩
  have pos := norm_pos_iff.2 ne
  obtain ⟨O, comm, span⟩ := exists_rotation h.two (norm_smul_inv_norm (𝕜 := ℝ) ne)
  obtain ⟨σ, e⟩ : ∃ σ, exp (-σ / d) = ‖u‖ := ⟨-(d * log ‖u‖), by simp [NeZero.ne, exp_log pos]⟩
  have sub (v) : node σ O v ∈ FormsAsCovers.Tube.points c t := by
    obtain ⟨a, b, k⟩ := span v
    convert add_mem (zsmul_mem mem a) (zsmul_mem (h.points mem) b)
    simp [node, e, k, mulVec_smul, smul_comm ‖u‖ a, smul_comm ‖u‖ b, pos.ne']
  have eq : (FormsAsCovers.Tube.points c t : Set V) = range (node σ O) := Subset.antisymm (fun y k => by
    obtain ⟨y, rfl⟩ : ∃ a, ‖u‖ • O a = y := ⟨O.symm (‖u‖⁻¹ • y), by simp [pos.ne']⟩
    refine ⟨fun i => round (y i), by_contra fun n => ?_⟩
    have s : ‖y - ι fun i => round (y i)‖ ^ 2 ≤ d * (1 / 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact (Finset.sum_le_sum (g := fun _ => (1 / 2) ^ 2) fun i _ => sq_le_sq.2 ((abs_sub_round (y i)).trans (le_abs_self _))).trans (by simp)
    have l : ‖‖u‖ • O y - node σ O fun i => round (y i)‖ < ‖u‖ := by
      rw [node, e, ← smul_sub, ← map_sub, norm_smul, norm_norm, O.norm_map]
      exact mul_lt_of_lt_one_right pos (by nlinarith [show (d : ℝ) ≤ 2 from mod_cast h.two])
    exact l.not_ge (least _ ⟨sub_mem k (sub _), sub_ne_zero.2 (Ne.symm n), l.le.trans le⟩)) (range_subset_iff.2 sub)
  obtain ⟨g, det, k⟩ := exists_matrix σ O
  exact ⟨σ, O, ⟨z, m, g, det, by simp only [eq, spanOf, k]; rfl⟩, eq, comm⟩

def angle (c : Chain d) (σ : ℝ) : V ≃ₗᵢ[ℝ] V := Classical.epsilon fun O => ∀ t ∈ timesAt c σ, (points c t : Set V) = range (node σ O)

theorem points_ne_bot (m : t ∈ timesAt c σ) : points c t ≠ ⊥ := fun e => by
  obtain ⟨a, -, k⟩ := exists_stays m
  have : a.1 *ᵥ ι 1 = a.1 *ᵥ 0 := by simpa [e] using k.ge ⟨1, rfl⟩
  simpa using congrFun (mulVec_injective_of_isUnit a.isUnit this) 0

theorem Turns.points_eq (h : Turns c) (m : t ∈ timesAt c σ) : (FormsAsCovers.Tube.points c t : Set V) = range (node σ (angle c σ)) := by
  obtain ⟨s, O, k, e, -⟩ := h.lattice m.1 m.2.1 (points_ne_bot m)
  obtain rfl := position_eq m k
  exact Classical.epsilon_spec (p := fun O => ∀ t ∈ timesAt c σ, (FormsAsCovers.Tube.points c t : Set V) = range (node σ O)) ⟨O, fun _ k => GraphBandOrders.points_eq m k ▸ e⟩ t m

omit [NeZero d] in
theorem realSpan_eq (m : t ∈ timesAt c σ) : realSpan (c.group 1 t) = ⊤ := by
  obtain ⟨a, -, k⟩ := exists_stays m
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨w, rfl⟩ : ∃ w, WithLp.toLp 2 (a.1 *ᵥ w) = u := ⟨a⁻¹.1 *ᵥ u, by simp⟩
  rw [show WithLp.toLp 2 (a.1 *ᵥ w) = ∑ i, w i • WithLp.toLp 2 (a.1 *ᵥ ι (Pi.single i 1)) by ext; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ((k.ge ⟨Pi.single i 1, rfl⟩).imp fun _ h => ⟨h.1, h.2.1⟩))

omit [NeZero d] in
theorem inTube_of_mem (m : t ∈ timesAt c σ) : c.InTube := (c.inTube_iff (.sym 1)).2 ⟨t, m.2.1, by
  simpa only [c.time_radius m.2.1] using (c.full_of_sharp (.sym 1) m.1 (c.atomic_radius m.2.1)).2 (c.group_of_mem m.2.1 ▸ realSpan_eq m)⟩

theorem Turns.real_eq_zero (h : Turns c) (z : c.z = 0) (n : ∀ σ, densityTime c σ = 0) (R : c.Atomic r) (m : x ∈ c.fwd.stab r) : real x = 0 := by
  have e : FormsAsCovers.Tube.points c (c.time 1 r) = ⊥ := by_contra fun k => have ⟨σ, _, m, _⟩ := h.lattice z (R.time_mem 1) k; densityTime_ne_zero.2 ⟨_, m⟩ (n σ)
  obtain ⟨N, o, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
  have : real (N • x) ∈ FormsAsCovers.Tube.points c (c.time 1 r) := ⟨N • x, R.group_time 1 ▸ nsmul_mem m N, rfl, by
    rwa [← Nat.cast_smul_eq_nsmul ℚ, map_smul, smul_mem_lattice_iff (by simpa), mul_one]⟩
  rw [e, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ] at this
  simpa [o] using this

theorem Turns.mem_mirror (h : Turns c) (z : c.z = 0) (n : ∀ σ, densityTime c σ = 0) (R : c.Atomic r) (u) : vec u 0 ∈ c.mirror.fwd.stab (-r) := by
  refine (mem_stab_iff_upto _).2 fun φ => ?_
  have k (ξ) (o : real ξ = 0) : Test.mirror (Test.translate (vec u 0) φ - φ) ξ = 0 := by
    have e : Test.toComplex (Test.translate (vec u 0) φ) = Test.translate (vec u 0) (Test.toComplex φ) := rfl
    rw [map_sub, Test.sub_apply, Test.mirror_apply, Test.mirror_apply, e, Test.transform_translate, Test.modulate_apply, psi_dotProduct]
    simp [o, Prod.mk_zero_zero]
  rw [← upto_add_mirror _ (-r), mirror_mirror, neg_neg, left_eq_add, c.upto_of_zero (k 0 (map_zero _))]
  have := ae_early z (R.time_mem 1)
  rw [R.radius_time 1, R.group_time 1] at this
  exact integral_eq_zero_of_ae (this.mono fun x m => k x (h.real_eq_zero z n R m))

theorem hasRealLine_of {H : AddSubgroup (Fin d → 𝔸)} (h : ∀ u, vec u 0 ∈ H) : HasRealLine H := (exists_ne (0 : V)).imp fun _ z => ⟨z, fun _ => h _⟩

theorem Turns.not_atomic (h : Turns c) (z : c.z = 0) (n : ∀ σ, densityTime c σ = 0) (R : c.Atomic r) : ¬c.mirror.Atomic (-r) :=
  fun k => k (.inl (hasRealLine_of (h.mem_mirror z n R)))

theorem Turns.hasRealLine (h : Turns c) (z : c.z = 0) (n : ¬HasRealLine c.core) : (∀ σ, densityTime c σ = 0) ∧ HasRealLine c.mirror.core := by
  have o (σ) : densityTime c σ = 0 := by_contra fun k => n (c.hasRealLine_core (inTube_of_mem (densityTime_ne_zero.1 k).some_mem))
  refine ⟨o, by_contra fun n' => ?_⟩
  obtain ⟨-, t, -⟩ | ⟨e, A, C, -⟩ := c.atomic_cases
  · exact n (hasRealLine_of (by simp [t]))
  obtain ⟨-, t, -⟩ | ⟨e', -, C', -⟩ := c.mirror.atomic_cases
  · exact n' (hasRealLine_of (by simp [t]))
  obtain l | l := le_or_gt (-e) e'
  · exact n' (hasRealLine_of fun u => C' ▸ mem_stab_of_forall_gt _ fun a k => neg_neg a ▸ h.mem_mirror z o ((A _).2 (by linarith)) u)
  obtain ⟨x, i, ne, m⟩ := exists_ev (c.mirror.hasLine_core.resolve_left n' 2 Nat.prime_two)
  exact ne (h.perp_two n (fun y k => orthogonal l (C ▸ k) (C' ▸ one_smul 𝔸 x ▸ m 1)) i)

omit [NeZero d] in
theorem mass_eq (z : c.z = 0) (m : t ∈ c.times 1) : c.mass 1 t (Test.cell F 0 1) = ∑' u : (points c t : Set V), F u := by
  let e : c.atoms (.sym 1) t ≃ (points c t : Set V) := ⟨fun x => ⟨x.1.1, mem_atoms.1 x.2⟩, fun u => ⟨(u, 0), mem_atoms.2 u.2⟩,
    fun x => Subtype.ext (Prod.ext rfl (cell_eq _).symm), fun _ => rfl⟩
  rw [← (c.hasSum_mass (.sym 1) z m (fits (by simp))).tsum_eq, ← e.tsum_eq]
  exact tsum_congr fun x => by rw [point_eq, Test.cell_of_mem _ one_ne_zero (by simp)]; rfl

theorem Turns.mass_eq (h : Turns c) (m : t ∈ timesAt c σ) : c.mass 1 t (Test.cell F 0 1) = theta F σ (angle c σ) := by
  rw [GraphBandOrders.mass_eq m.1 m.2.1, h.points_eq m]
  exact tsum_range F ((smul_right_injective _ (exp_ne_zero _)).comp ((angle c σ).injective.comp ι_injective))

theorem Turns.mass_of_not (h : Turns c) (z : c.z = 0) (m : t ∈ c.times 1) (n : ∀ σ, t ∉ timesAt c σ) : c.mass 1 t (Test.cell F 0 1) = F 0 := by
  have e : FormsAsCovers.Tube.points c t = ⊥ := by_contra fun k => have ⟨σ, _, m, _⟩ := h.lattice z m k; n σ m
  rw [GraphBandOrders.mass_eq z m, e, AddSubgroup.coe_bot, tsum_singleton]

omit [NeZero d] in
@[simp] theorem cell_zero : Test.cell F 0 1 0 = F 0 := by rw [Test.cell_of_mem _ one_ne_zero (by simp), map_zero]

omit [NeZero d] in
theorem IsPair.integral_cell (p : IsPair F g) : ∫ x, Test.cell F 0 1 x = g 0 := by simp [Test.integral_cell, p.integral_eq]

theorem Turns.hasSum_mul_theta_angle (h : Turns c) (z : c.z = 0) (p : IsPair F g) (a : F 0 = 0) (b : g 0 = 0) :
    HasSum (fun σ => densityTime c σ * theta F σ (angle c σ)) (c.G (Test.cell F 0 1) - c.late (Test.cell F 0 1)) := by
  obtain ⟨τ, m⟩ := c.nonempty_times 1
  have o := p.integral_cell.trans b
  have i := c.integrableOn_Iic 1 m (Test.cell F 0 1)
  have j := c.integrableOn_Ioi 1 τ o
  rw [c.G_eq 1 τ o, before]
  simp only [cell_zero, a, sub_zero, zero_mul, zero_add, add_sub_cancel_right] at i ⊢
  have M (σ) : MeasurableSet (timesAt c σ) := have ⟨_, _, e⟩ := exists_Ico c σ; e ▸ measurableSet_Ico
  have D : Pairwise (Function.onFun Disjoint (timesAt c)) := fun _ _ n => disjoint_left.2 fun _ a b => n (position_eq a b)
  have : Countable {σ | densityTime c σ ≠ 0} := ((Measure.countable_meas_pos_of_disjoint_iUnion (μ := volume) M D).mono fun σ n =>
    pos_iff_ne_zero.2 (ENNReal.toReal_ne_zero.1 n).1).to_subtype
  have S := hasSum_integral_iUnion (s := fun σ : {σ | densityTime c σ ≠ 0} => timesAt c σ) (M ·) (D.comp_of_injective Subtype.val_injective)
    ((i.union j).mono_set (by simp))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t n => by
    by_cases m : t ∈ c.times 1
    · rw [h.mass_of_not z m fun σ k => n (mem_iUnion.2 ⟨⟨σ, densityTime_ne_zero.2 ⟨t, k⟩⟩, k⟩), a]
    · simp [mass_apply, c.measure_of_notMem 1 m]] at S
  rw [intervalIntegral.integral_Iic_add_Ioi i j, ← hasSum_subtype_iff_of_support_subset (s := {σ | densityTime c σ ≠ 0}) (Function.support_mul_subset_left ..)]
  exact S.congr_fun fun σ => by rw [setIntegral_congr_fun (M σ) fun _ => h.mass_eq, setIntegral_const]; rfl

theorem Turns.hasSum (h : Turns c) (h' : Turns c.mirror) (f : IsFinite c) (p : IsPair F g) (a : F 0 = 0) (b : g 0 = 0) :
    HasSum (fun σ => densityTime c σ * theta F σ (angle c σ)) (c.G (Test.cell F 0 1)) := by
  have late {c : Chain d} {F : 𝓢(V, ℝ)} {g} (h : Turns c) (l : HasRealLine c.core) (p : IsPair F g) (b : g 0 = 0) : c.late (Test.cell F 0 1) = 0 :=
    second_half_eq_zero fun ξ m => by simp [p.mirror_apply, h.perp_real l m, b]
  by_cases l : HasRealLine c.core
  · simpa [late h l p b] using h.hasSum_mul_theta_angle f.1 p a b
  obtain ⟨o, l'⟩ := h.hasRealLine f.1 l
  obtain ⟨G, rfl⟩ := p.symm.schwartz
  have o' (σ) : densityTime c.mirror σ = 0 := by_contra fun k => l (c.hasRealLine_core (c.inTube_mirror.1 (inTube_of_mem (densityTime_ne_zero.1 k).some_mem)))
  have := h'.hasSum_mul_theta_angle f.2 p.symm b a
  simpa [o, o', late h' l' p.symm a, mirror_G, p.symm.mirror] using this

end
end FormsAsCovers.Graph.GraphBandOrders
