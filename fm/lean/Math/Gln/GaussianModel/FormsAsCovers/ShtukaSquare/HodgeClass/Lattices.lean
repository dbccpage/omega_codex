import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Legs
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.PatchesAnyRank
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.EntryTimes
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.GreenFunction
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Basic

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Grand.Limit Chain 𝔸 Set Filter Topology NumberField FormsAsCovers.Tube FormsAsCovers.Tests.Flat FormsAsCovers.Graph
open Matrix hiding vec diag
variable {n : ℕ} {c : Chain n}

theorem IsProper.not_stays (h : IsProper c) : ¬Stays c := fun ⟨_, t, m, e⟩ => by
  refine h.realSpan_ne (c.atomic_radius m) (top_unique ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.span_eq.ge.trans (Submodule.span_mono (range_subset_iff.2 fun i => ?_))))
  obtain ⟨x, k, r, -⟩ : ι (Pi.single i 1) ∈ points c t := e ▸ ⟨_, rfl⟩
  refine ⟨x, c.group_of_mem m ▸ k, r.trans ?_⟩
  ext j; by_cases e : j = i <;> simp [ι, e]

theorem exists_stays (z : c.z = 0) (h : c.InTube) : ∃ g : GL (Fin n) ℝ, Stays ((Chain.join g 1)⁻¹ • c) := by
  obtain ⟨t, m, r⟩ := (c.inTube_iff (.sym 1)).1 h
  obtain ⟨s, A, rfl⟩ := c.exists_time m
  let L := (points c (c.time 1 s)).toIntSubmodule
  obtain ⟨ε, p, gap⟩ := exists_real_gap (c.lineless_group m).closed (c.lineless_group m).no_line 1
  have : DiscreteTopology L := .of_forall_le_norm p fun u o => le_of_not_gt fun l => o <| Subtype.ext <|
    have ⟨x, a, b, d⟩ := u.2; b.symm.trans (gap x a d (b ▸ l))
  have : IsZLattice ℝ L := ⟨top_unique <| ((c.full_of_sharp _ z A).1 r).ge.trans <| Submodule.span_le.2 <| forall_mem_image.2 fun x k => by
    obtain ⟨N, o, l⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 o : (N : ℝ) ≠ 0)).1 (Submodule.subset_span ⟨N • x, (A.group_time 1).symm ▸ nsmul_mem k N, ?_, ?_⟩)
    · rw [map_nsmul, Nat.cast_smul_eq_nsmul]
    · rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (mod_cast o), mul_one]⟩
  let b := Module.finBasisOfFinrankEq ℤ L (n := n) (by simpa using ZLattice.rank ℝ L)
  let std := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let g : GL (Fin n) ℝ := ⟨std.toMatrix (b.ofZLatticeBasis ℝ), (b.ofZLatticeBasis ℝ).toMatrix std, Module.Basis.toMatrix_mul_toMatrix_flip .., Module.Basis.toMatrix_mul_toMatrix_flip ..⟩
  have e (v) : WithLp.toLp 2 (g.1 *ᵥ ι v) = (b.equivFun.symm v).1 := by ext i; simp [g, std, ι, mulVec, dotProduct, Module.Basis.toMatrix_apply, mul_comm]
  refine ⟨g, by simpa, _, (mem_times_smul _ 1 g 1).1 (by rw [smul_inv_smul]; exact m), AddSubgroup.ext fun u => ?_⟩
  rw [← points_smul, smul_inv_smul]
  refine ⟨fun k => ⟨b.equivFun ⟨_, k⟩, ?_⟩, fun ⟨v, k⟩ => k ▸ e v ▸ (b.equivFun.symm v).2⟩
  exact WithLp.ofLp_injective 2 (mulVec_injective_of_isUnit g.isUnit (WithLp.toLp_injective 2 ((e _).trans (by rw [LinearEquiv.symm_apply_apply]))))

theorem anomaly_of_nat (h : ∀ N : ℕ, N ≠ 0 → c.anomaly N = 0) (k) : c.anomaly k = 0 := by
  obtain rfl | z := eq_or_ne k 0
  · simp [Chain.anomaly, shrink]
  have d : (k.den : ℚ) ≠ 0 := by simp
  have := h (k.num.natAbs * k.num.natAbs) (by simpa)
  rw [← Int.cast_natCast, Int.natAbs_mul_self, Int.cast_mul, ← Rat.den_mul_eq_num, c.anomaly_mul (mul_ne_zero d z) (mul_ne_zero d z), c.anomaly_mul d z, h _ k.den_ne_zero] at this
  linarith

variable [HasField n]

theorem zFin_pos_and_mem_of_primeOrder_pos {p : ℕ} (k : p.Prime) (h : 0 < c.zp p) : 0 < c.zFin c.prime ∧ ↑p ∈ c.prime.asIdeal := by
  obtain rfl := (Nat.prime_dvd_prime_iff_eq c.leg_prime k).1 (not_not.1 (mt c.fibreWeight_eq_zero h.ne'))
  exact ⟨c.zFin_prime ▸ div_pos h (neg_pos.2 c.log_leg_neg), c.leg_mem_prime⟩

theorem isProper_of_primeOrder_pos (f : c.IsFixed) (a : 0 < c.zp 2) (b : 0 < c.mirror.zp 3) : IsProper c := by
  obtain ⟨p, u⟩ := zFin_pos_and_mem_of_primeOrder_pos Nat.prime_two a
  obtain ⟨q, v⟩ := zFin_pos_and_mem_of_primeOrder_pos (c := c.fieldMirror) Nat.prime_three (by simpa)
  refine (hasLeg_of_ne f (fun e => c.prime.isPrime.one_notMem ?_) p q).1.1
  convert! sub_mem (e ▸ v) u; norm_num

theorem exists_special_divisors {d : ℕ} {P : Type} [Meets d P] {c : P → Chain n} (U : IsUnits c) (f : ∀ p, (c p).IsFixed) :
    ∃ S : Set (P → ℝ), S.Countable ∧ (∀ D ∈ S, IsDivisor D ∧ 0 ≤ D ∧ cl D * cl (fun p => (c p).zp 2) * cl (fun p => (c p).mirror.zp 3) = 0) ∧
      ∀ p, (∀ D ∈ S, D p = 0) → IsGeneric (c p) := by
  have zp {c : P → Chain n} (U : IsUnits c) (N) : IsDivisor fun p => (c p).zp N := .max (.of_unit (U.unit _)) .zero
  have leg {c : P → Chain n} (U : IsUnits c) {N : ℕ} (o : N ≠ 0) (q) : cl (fun p => |(c p).anomaly N|) * cl (fun p => (c p).zp q) = 0 := by
    have u : (fun p => (c p).anomaly N) ∈ units P := U.unit _
    rw [← sub_zero (cl _), ← cl_unit u, ← map_sub, cl_unit u]
    refine cl_mul_cl (.sub (.abs (.of_unit u)) (.of_unit u)) (zp U q) fun p => (mul_eq_zero.1 ((c p).z_mul_fibreWeight q)).imp_left fun z => ?_
    simp [(c p).anomaly_nat o, z, abs_of_nonneg ((c p).fibreWeight_nonneg N)]
  have patch (g : GL (Fin n) ℝ) : ∃ D : P → ℝ, (IsDivisor D ∧ 0 ≤ D ∧ cl D * cl (fun p => (c p).zp 2) * cl (fun p => (c p).mirror.zp 3) = 0) ∧
      ∀ᶠ h in 𝓝 g, ∀ p, Stays ((Chain.join h 1)⁻¹ • c p) → 0 < D p := by
    obtain ⟨ε, ⟨A, l, div, near, -, eq⟩, pos⟩ := ((U.smul (Chain.join g 1)⁻¹).exists_patch.and eventually_mem_nhdsWithin).exists
    have div := IsDivisor.max div .zero
    refine ⟨_, ⟨div, fun _ => le_max_right .., ?_⟩, ?_⟩
    · refine (Fin.prod_univ_three _).symm.trans (Meets.apart (u := ![fun p => max (A p) 0, fun p => (c p).zp 2, fun p => (c p).mirror.zp 3]) ?_ ?_ fun p => ?_)
      · simp [Fin.forall_fin_succ, div, zp U, zp U.mirror]
      · simp [Fin.forall_fin_succ, Pi.le_def, Chain.fibreWeight_nonneg]
      by_contra! k
      have h := isProper_of_primeOrder_pos (f p) (((c p).fibreWeight_nonneg 2).lt_of_ne' (k 1)) (((c p).mirror.fibreWeight_nonneg 3).lt_of_ne' (k 2)) |>.smul (Chain.join g 1)⁻¹
      exact (h.smul _).not_stays (near.stays (p := p) ⟨h.sharp, by simpa using k 0⟩)
    let label (h : GL (Fin n) ℝ) : Label n := fun i j => (g⁻¹ * h).1 j i
    have t : Tendsto label (𝓝 g) (𝓝 std) := (continuous_pi fun i => continuous_pi fun j => (Units.continuous_val.comp (continuous_const_mul g⁻¹)).matrix_elem j i).tendsto' _ _ <| by
      ext i j; simp [std, Matrix.one_apply, Pi.single_apply]
    filter_upwards [t (Metric.closedBall_mem_nhds _ pos)] with h m p s
    have e : frame (label h) = g⁻¹ * h := (dite_eq_left_of_eq_true (eq_true (g⁻¹ * h).isUnit)).trans (Units.ext rfl)
    have s : Stays (seen ((Chain.join g 1)⁻¹ • c p) (label h)) := by
      rwa [seen, e, smul_smul, ← _root_.mul_inv_rev, Chain.join, Chain.join, joinGL_mul, ← map_mul, mul_inv_cancel_left, mul_one]
    exact lt_max_of_lt_left ((eq p _ m s).2 ▸ s.duration_pos)
  choose D good near using patch
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (GL (Fin n) ℝ) := Units.isEmbedding_embedProduct.secondCountableTopology
  obtain ⟨T, count, cover⟩ := TopologicalSpace.countable_cover_nhds near
  refine ⟨D '' T ∪ ((fun (N : ℕ) p => |(c p).anomaly N|) '' {0}ᶜ ∪ (fun (N : ℕ) p => |(c p).mirror.anomaly N|) '' {0}ᶜ),
    (count.image _).union (((to_countable _).image _).union ((to_countable _).image _)), ?_, fun p h => ?_⟩
  · rintro _ (⟨g, -, rfl⟩ | ⟨N, o, rfl⟩ | ⟨N, o, rfl⟩)
    · exact good g
    · exact ⟨.abs (.of_unit (U.unit _)), fun _ => abs_nonneg _, by rw [leg U o, zero_mul]⟩
    · exact ⟨.abs (.of_unit (U.mirror.unit _)), fun _ => abs_nonneg _, by rw [mul_right_comm, leg U.mirror o, zero_mul]⟩
  have a := anomaly_of_nat fun N o => abs_eq_zero.1 (h _ (.inr (.inl ⟨N, o, rfl⟩)))
  refine ⟨f p, a, anomaly_of_nat fun N o => abs_eq_zero.1 (h _ (.inr (.inr ⟨N, o, rfl⟩))), fun t => ?_⟩
  obtain ⟨k, s⟩ := exists_stays (by simp [Chain.z, a]) t
  obtain ⟨g, m, l⟩ := mem_iUnion₂.1 (cover.ge (mem_univ k))
  exact (l p s).ne' (h _ (.inl ⟨g, m, rfl⟩))

end FormsAsCovers.Blur.Hodge
