import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergForm
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CommutingPlaces

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations.Ideles Filter Topology Matrix MulAction

section
variable {H ι V : Type*} [Group H] [AddCommMonoid V] {K : Subgroup H} {T : Finset ι} {m : ι → H} {x : H}

theorem bijOn_orbit (a : ∀ a ∈ T, ∃ k ∈ K, (k * x)⁻¹ * m a ∈ K) (b : ∀ a ∈ T, ∀ b ∈ T, (m a)⁻¹ * m b ∈ K → a = b)
    (c : ∀ k ∈ K, ∃ a ∈ T, (m a)⁻¹ * (k * x) ∈ K) : Set.BijOn (fun a => (m a : H ⧸ K)) T (orbit K (x : H ⧸ K)) :=
  ⟨fun i t => let ⟨k, h, e⟩ := a i t; ⟨⟨k, h⟩, QuotientGroup.eq.2 e⟩, fun i s j t e => b i s j t (QuotientGroup.eq.1 e),
    fun _ ⟨k, e⟩ => let ⟨i, t, h⟩ := c k k.2; ⟨i, t, e ▸ QuotientGroup.eq.2 h⟩⟩

theorem finsum_out_eq_sum {f : H → V} {S : Set (H ⧸ K)} (i : ∀ s, ∀ k ∈ K, f (s * k) = f s) (b : Set.BijOn (fun a => (m a : H ⧸ K)) T S) :
    ∑ᶠ c ∈ S, f c.out = ∑ a ∈ T, f (m a) := by
  rw [← finsum_mem_coe_finset]
  refine (finsum_mem_eq_of_bijOn _ b fun a _ => ?_).symm
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K (m a)
  rw [e, i _ _ k.2]

end

section
variable {p : ℕ} [Fact p.Prime] {k : GL (Fin 3) ℚ_[p]}

theorem mem_maximalAt : k ∈ maximalAt p ↔ (∀ i j, ‖k.1 i j‖ ≤ 1) ∧ ‖k.1.det‖ = 1 := by
  have d (m : M3 ℤ_[p]) : IsUnit m ↔ ‖(PadicInt.Coe.ringHom.mapMatrix m).det‖ = 1 := by
    rw [isUnit_iff_isUnit_det, PadicInt.isUnit_iff, ← RingHom.map_det]; rfl
  refine ⟨fun ⟨m, e⟩ => e ▸ ⟨fun i j => (m.1 i j).2, (d _).1 m.isUnit⟩, fun ⟨a, b⟩ => ?_⟩
  exact ⟨((d (.of fun i j => ⟨_, a i j⟩)).2 b).unit, Units.ext rfl⟩

theorem mem_maximalAt_iff_inv : k ∈ maximalAt p ↔ (∀ i j, ‖k.1 i j‖ ≤ 1) ∧ ∀ i j, ‖k⁻¹.1 i j‖ ≤ 1 := by
  refine ⟨fun h => ⟨(mem_maximalAt.1 h).1, (mem_maximalAt.1 (inv_mem h)).1⟩, fun ⟨a, b⟩ => ?_⟩
  have i : Function.Injective (PadicInt.Coe.ringHom.mapMatrix : M3 ℤ_[p] → _) := Matrix.map_injective Subtype.val_injective
  exact ⟨⟨.of fun i j => ⟨_, a i j⟩, .of fun i j => ⟨_, b i j⟩, i (by rw [map_mul, map_one]; exact k.mul_inv),
    i (by rw [map_mul, map_one]; exact k.inv_mul)⟩, Units.ext rfl⟩

theorem isOpen_maximalAt : IsOpen (maximalAt p : Set (GL (Fin 3) ℚ_[p])) := by
  have o : IsOpen {k : GL (Fin 3) ℚ_[p] | ∀ i j, ‖k.1 i j‖ ≤ 1} := by
    simp only [Set.ofPred_forall, ← mem_closedBall_zero_iff]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      (IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage (Units.continuous_val.matrix_elem i j)
  convert o.inter o.inv using 1
  exact Set.ext fun _ => mem_maximalAt_iff_inv

theorem isCompact_maximalAt : IsCompact (maximalAt p : Set (GL (Fin 3) ℚ_[p])) :=
  have : CompactSpace (M3 ℤ_[p]) := inferInstanceAs (CompactSpace (Fin 3 → Fin 3 → ℤ_[p]))
  have c : Continuous (PadicInt.Coe.ringHom (p := p)) := continuous_subtype_val
  isCompact_range (X := GL (Fin 3) ℤ_[p]) (Units.continuous_map (continuous_id.matrix_map c))

theorem finite_orbit_maximalAt (c : GL (Fin 3) ℚ_[p] ⧸ maximalAt p) : (orbit (maximalAt p) c).Finite := by
  have := QuotientGroup.discreteTopology (isOpen_maximalAt (p := p))
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  refine ((isCompact_maximalAt (p := p)).image (QuotientGroup.continuous_mk.comp (continuous_mul_const x))).finite_of_discrete.subset ?_
  exact fun _ ⟨k, e⟩ => ⟨k, k.2, e⟩

theorem val_rotationAt : (rotationAt p).1 = !![0, 0, (p : ℚ_[p]); 1, 0, 0; 0, 1, 0] := rfl
theorem det_rotationAt : (rotationAt p).1.det = p := by simp [val_rotationAt, det_fin_three]

theorem rotationAt_pow_three : rotationAt p ^ 3 = .scalar _ (.mk0 (p : ℚ_[p]) (NeZero.ne _)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, val_rotationAt, Matrix.natCast_apply]

theorem val_conj_rotationAt (k : GL (Fin 3) ℚ_[p]) : ((rotationAt p)⁻¹ * k * rotationAt p).1 =
    !![k.1 1 1, k.1 1 2, p * k.1 1 0; k.1 2 1, k.1 2 2, p * k.1 2 0; k.1 0 1 / p, k.1 0 2 / p, k.1 0 0] := by
  rw [mul_assoc, Units.val_mul, Units.inv_mul_eq_iff_eq_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [val_rotationAt, Matrix.mul_apply, Fin.sum_univ_three, mul_div_cancel₀, NeZero.ne p, mul_comm]

theorem norm_div_prime_le {x : ℚ_[p]} : ‖x / p‖ ≤ 1 ↔ ‖x‖ < 1 := by
  rw [norm_div, div_le_one (norm_pos_iff.2 (NeZero.ne _))]
  simpa using Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)

theorem norm_prime_mul_lt {x : ℚ_[p]} : ‖p * x‖ < 1 ↔ ‖x‖ ≤ 1 := by rw [← norm_div_prime_le, mul_div_cancel_left₀ _ (NeZero.ne _)]

theorem conj_rotationAt_mem_maximalAt (h : k ∈ maximalAt p) : (rotationAt p)⁻¹ * k * rotationAt p ∈ maximalAt p ↔ ‖k.1 0 1‖ < 1 ∧ ‖k.1 0 2‖ < 1 := by
  obtain ⟨a, d⟩ := mem_maximalAt.1 h
  have b i j : ‖p * k.1 i j‖ ≤ 1 := (norm_prime_mul_lt.2 (a i j)).le
  rw [mem_maximalAt, and_iff_left (by rwa [Units.val_mul, Units.val_mul, det_units_conj']), val_conj_rotationAt]
  simp [Fin.forall_fin_succ, a, b, norm_div_prime_le, -norm_mul, -norm_div]

private def turn (p : ℕ) [Fact p.Prime] : GL (Fin 3) ℚ_[p] →* GL (Fin 3) ℚ_[p] := .mk' (fun k => (rotationAt p)⁻¹ * k * rotationAt p) fun _ _ => by group

private theorem turn_apply : turn p k = (rotationAt p)⁻¹ * k * rotationAt p := rfl

private theorem mem_three : k ∈ maximalAt p ⊓ (maximalAt p ⊓ (maximalAt p).comap (turn p)).comap (turn p) ↔
    k ∈ maximalAt p ∧ ∀ i j, i < j → ‖k.1 i j‖ < 1 := by
  simp only [Subgroup.mem_inf, Subgroup.mem_comap, turn_apply]
  refine and_congr_right fun h => ?_
  rw [and_congr_right conj_rotationAt_mem_maximalAt, conj_rotationAt_mem_maximalAt h, val_conj_rotationAt]
  simp [Fin.forall_fin_succ, norm_prime_mul_lt, (mem_maximalAt.1 h).1, -norm_mul]

private theorem iwahoriAt_eq : iwahoriAt p = maximalAt p ⊓ (maximalAt p ⊓ (maximalAt p).comap (turn p)).comap (turn p) :=
  (congrArg Subgroup.closure (Set.ext fun _ => mem_three.symm)).trans (Subgroup.closure_eq (maximalAt p ⊓ (maximalAt p ⊓ (maximalAt p).comap (turn p)).comap (turn p)))

theorem mem_iwahoriAt : k ∈ iwahoriAt p ↔ k ∈ maximalAt p ∧ ∀ i j, i < j → ‖k.1 i j‖ < 1 := by rw [iwahoriAt_eq, mem_three]
theorem iwahoriAt_le : iwahoriAt p ≤ maximalAt p := fun _ h => (mem_iwahoriAt.1 h).1

theorem isOpen_iwahoriAt : IsOpen (iwahoriAt p : Set (GL (Fin 3) ℚ_[p])) := by
  have c : Continuous (turn p) := (continuous_const.mul continuous_id).mul continuous_const
  rw [iwahoriAt_eq]; exact isOpen_maximalAt.inter ((isOpen_maximalAt.inter (isOpen_maximalAt.preimage c)).preimage c)

theorem isCompact_iwahoriAt : IsCompact (iwahoriAt p : Set (GL (Fin 3) ℚ_[p])) :=
  isCompact_maximalAt.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ isOpen_iwahoriAt) iwahoriAt_le

theorem conj_rotationAt_mem : (rotationAt p)⁻¹ * k * rotationAt p ∈ iwahoriAt p ↔ k ∈ iwahoriAt p := by
  have e : turn p (turn p (turn p k)) = k := calc
    _ = (rotationAt p ^ 3)⁻¹ * (k * rotationAt p ^ 3) := by simp [turn, pow_succ, mul_assoc]
    _ = _ := by rw [rotationAt_pow_three, ← GeneralLinearGroup.scalar_commute, inv_mul_cancel_left]
  rw [← turn_apply]
  simp only [iwahoriAt_eq, Subgroup.mem_inf, Subgroup.mem_comap, e]; exact and_rotate.symm

theorem rotationAt_mem_normalizer : rotationAt p ∈ Subgroup.normalizer (iwahoriAt p : Set (GL (Fin 3) ℚ_[p])) :=
  Subgroup.mem_normalizer_iff''.2 fun _ => conj_rotationAt_mem.symm

theorem scalar_mem_iwahoriAt {z : ℚ_[p]ˣ} (h : ‖z.1‖ = 1) : .scalar _ z ∈ iwahoriAt p := by
  simp [mem_iwahoriAt, mem_maximalAt, Fin.forall_fin_succ, h]

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] {f g : GL (Fin 3) ℚ_[p] → V}

namespace IsHarmonic

variable (h : IsHarmonic f)
include h

theorem rotation_zpow (n : ℤ) (s) : f (s * rotationAt p ^ n) = f s := by
  induction n with
  | zero => simp
  | succ n i => rw [_root_.zpow_add_one, ← mul_assoc, h.rotation, i]
  | pred n i => rw [← h.rotation, mul_assoc, ← _root_.zpow_add_one, sub_add_cancel, i]

theorem mul_scalar (s) (z : ℚ_[p]ˣ) : f (s * .scalar _ z) = f s := by
  rw [← h.rotation_zpow ((3 : ℕ) * -z.1.valuation), _root_.zpow_mul, zpow_natCast, rotationAt_pow_three, mul_assoc, ← map_zpow, ← map_mul]
  refine h.iwahori _ _ (scalar_mem_iwahoriAt ?_)
  simp [Padic.norm_eq_zpow_neg_valuation z.ne_zero, zpow_ne_zero, NeZero.ne p]

theorem scalar_mul (z : ℚ_[p]ˣ) (s) : f (.scalar _ z * s) = f s := by rw [GeneralLinearGroup.scalar_commute, h.mul_scalar]

theorem mul_left (t) : IsHarmonic fun s => f (t * s) := by
  constructor <;> intro s <;> simp only [← mul_assoc]
  exacts [h.iwahori _, h.rotation _, h.sum _]

theorem map (l : V →+ W) : IsHarmonic fun s => l (f s) :=
  ⟨fun s k m => congrArg l (h.iwahori s k m), fun s => congrArg l (h.rotation s), fun s => by rw [← map_sum, ← map_add, h.sum, map_zero]⟩

theorem add (k : IsHarmonic g) : IsHarmonic fun s => f s + g s :=
  ⟨fun s u m => by rw [h.iwahori s u m, k.iwahori s u m], fun s => by rw [h.rotation, k.rotation],
    fun s => by rw [Finset.sum_add_distrib, add_add_add_comm, h.sum, k.sum, add_zero]⟩

end IsHarmonic

namespace HasSatake

variable [Module ℂ V] [Module ℂ W] {α : Fin 3 → ℂ} (h : HasSatake f α)
include h

theorem sum_eq {ι : Type*} {T : Finset ι} {m : ι → GL (Fin 3) ℚ_[p]} {i : Fin 4}
    (b : Set.BijOn (fun a => (m a : _ ⧸ maximalAt p)) T (orbit (maximalAt p) (minusculeAt p i : _ ⧸ maximalAt p))) (s) :
    ∑ a ∈ T, f (s * m a) = ![1, p * (α 0 + α 1 + α 2), p * (α 0 * α 1 + α 0 * α 2 + α 1 * α 2), α 0 * α 1 * α 2] i • f s :=
  (finsum_out_eq_sum (f := fun x => f (s * x)) (fun x k m => by rw [← mul_assoc, h.unramified _ _ m]) b).symm.trans (h.sum s i)

theorem mul_left (t) : HasSatake (fun s => f (t * s)) α := by
  constructor <;> intro s <;> simp only [← mul_assoc t]
  exacts [h.unramified _, h.sum _]

theorem map (l : V →ₗ[ℂ] W) : HasSatake (fun s => l (f s)) α :=
  ⟨fun s k m => congrArg l (h.unramified s k m), fun s i => by
    rw [← map_smul, ← h.sum]; exact (l.toAddMonoidHom.map_finsum_mem _ (finite_orbit_maximalAt _)).symm⟩

theorem add (k : HasSatake g α) : HasSatake (fun s => f s + g s) α :=
  ⟨fun s u m => by rw [h.unramified s u m, k.unramified s u m],
    fun s i => by rw [finsum_mem_add_distrib (finite_orbit_maximalAt _), h.sum, k.sum, smul_add]⟩

end HasSatake

end

variable [Datum]

theorem exists_level_conj (g : Addrˣ) {N : ℕ} (n : N ≠ 0) : ∃ M ≠ 0, ∀ k ∈ level M, g⁻¹ * k * g ∈ level N := by
  obtain ⟨M, z, s⟩ := exists_level_subset <| Continuous.tendsto' (f := fun k : Addrˣ => (g⁻¹ * k * g).1 - 1) (by fun_prop) 1 0 (by simp)
    ((Addr.isOpen_multiples n).mem_nhds (zero_mem _))
  have a k (m : k ∈ level M) : (g⁻¹ * k * g).1 - 1 ∈ Addr.lattice N := by
    refine ⟨Addr.mem_finite.2 ?_, s m⟩
    rw [show (g⁻¹ * k * g).1 - 1 = g⁻¹.1 * (k.1 - 1) * g.1 by simp [mul_sub, sub_mul], ← smul_mul_assoc, ← mul_smul_comm,
      Addr.mem_finite.1 m.1.1, mul_zero, zero_mul]
  exact ⟨M, z, fun k m => ⟨a k m, by simpa [mul_assoc] using a _ (inv_mem m)⟩⟩

theorem eventually_glAt_mem (g : Addrˣ) : ∀ᶠ v in cofinite, ∀ (p : ℕ) [Fact p.Prime] (e : Split ℚ_[p]), e.IsAt v → e.Integral → e.glAt g ∈ maximalAt p := by
  filter_upwards [Addr.eventually_integral g.1, Addr.eventually_integral g⁻¹.1] with v a b p _ e t i
  have k x (h : ∀ h, ‖Alg.coords (Addr.fin v h x)‖ ≤ 1) : ∀ i j, ‖e.mat x i j‖ ≤ 1 := by
    simpa using (i 1 (e.mat x)).1 (by rw [e.single_mat, t.idem_eq, ← Addr.single_fin t.ne_lam, Addr.single_mem_lattice]; simpa using h _)
  exact mem_maximalAt_iff_inv.2 ⟨k _ a, k _ b⟩

theorem HasSatake.translate {V : Type*} [AddCommGroup V] [Module ℂ V] {p : ℕ} [Fact p.Prime] {e : Split ℚ_[p]} {φ : Addrˣ → V} {α g}
    (a : ∀ h, HasSatake (fun m => φ (h * e.gl m)) α) (i : e.glAt g ∈ maximalAt p) (h) : HasSatake (fun m => φ (h * e.gl m * g)) α := by
  convert (a (h * g)).mul_left (e.glAt g)⁻¹ using 2 with m
  have := e.conj_gl g⁻¹ m
  rw [map_inv e.glAt, inv_inv, inv_inv] at this
  rw [← (a (h * g)).unramified _ _ i, ← this]; group

namespace SteinbergForm

variable (F : SteinbergForm)

theorem continuous_left (s) : Continuous (F.φ · s) := continuous_iff_continuousAt.2 fun h => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
  ((Continuous.tendsto' (f := (h⁻¹ * ·)) (by fun_prop) h 1 (by simp)).eventually (F.uniform ε e)).mono fun k a => by simpa [dist_eq_norm] using a h s

theorem continuous : Continuous fun x : Addrˣ × GL (Fin 3) ℚ_[ℓ] => F.φ x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun x => ((F.continuous_left x.2).comp continuous_fst).continuousAt.congr ?_
  filter_upwards [Continuous.tendsto' (f := fun y : Addrˣ × _ => x.2⁻¹ * y.2) (by fun_prop) x 1 (by simp) (isOpen_iwahoriAt.mem_nhds (one_mem _))] with y m
  simpa using ((F.harmonic y.1).iwahori x.2 _ m).symm

@[fun_prop] theorem continuous_comp {X : Type*} [TopologicalSpace X] {h : X → Addrˣ} {s : X → GL (Fin 3) ℚ_[ℓ]} (a : Continuous h) (b : Continuous s) :
    Continuous fun x => F.φ (h x) (s x) := F.continuous.comp (a.prodMk b)

@[simps φ ω α] def translate (g : Addrˣ) (n : F.φ g 1 ≠ 0) : SteinbergForm where
  φ h s := F.φ (h * g) s
  ne_zero := by rwa [one_mul]
  norm_le _ _ := F.norm_le ..
  uniform ε e := ((Continuous.tendsto' (f := (g⁻¹ * · * g)) (by fun_prop) 1 1 (by simp)).eventually (F.uniform ε e)).mono fun k a h s => by
    simpa [mul_assoc] using a (h * g) s
  left δ h s := by rw [mul_assoc, F.left]
  harmonic _ := F.harmonic _
  ω := F.ω
  centre z h s := by rw [mul_assoc, F.centre]
  N := (exists_level_conj g F.N_ne_zero).choose
  N_ne_zero := (exists_level_conj g F.N_ne_zero).choose_spec.1
  right h s k m := by simpa [mul_assoc] using F.right (h * g) s _ ((exists_level_conj g F.N_ne_zero).choose_spec.2 k m)
  α := F.α
  satake := by
    filter_upwards [F.satake, eventually_glAt_mem g] with v a b p _ e t i h s
    exact HasSatake.translate (φ := (F.φ · s)) (a p e t i · s) (b p e t i) h

end SteinbergForm

end SteinbergRankThree
