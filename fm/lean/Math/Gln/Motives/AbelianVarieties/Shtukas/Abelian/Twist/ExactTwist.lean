import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.ApproximateSummand
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Twist.Liouville
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Prime
import Gln.Motives.AbelianVarieties.Shtukas.Galois.SmallPrimesSpan

noncomputable section
namespace ShtukaTheory.Abelian.Twist
open Matrix Filter Topology Gauge Galois
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {ι κ δ L : Type} [Fintype ι] [Fintype κ] [Fintype δ] [DecidableEq ι] [DecidableEq κ] [DecidableEq δ]
  {ℓ : ℕ} [Fact ℓ.Prime] [NormedField L] [CharZero L]

theorem exists_character [Nonempty κ] {H : Subgroup GalQ} (o : IsOpen (H : Set GalQ)) {α β : GalQ → Matrix κ κ L}
    (one : α 1 = 1 ∧ β 1 = 1) (mul : ∀ σ ∈ H, ∀ τ ∈ H, α (σ * τ) = α σ * α τ ∧ β (σ * τ) = β σ * β τ)
    (ca : ContinuousAt α 1) (cb : ContinuousAt β 1) (span : ∀ U ∈ 𝓝 (1 : GalQ), Submodule.span L (α '' U) = ⊤)
    (h : ∀ σ ∈ H, defect (α σ) (β σ) = 0) :
    ∃ (ϑ : GalQ → L) (i q : _), ∀ᶠ σ in 𝓝 1, Summand (α σ) (ϑ σ • β σ) i q := by
  have near : ∀ᶠ σ in 𝓝 1, σ ∈ H := o.mem_nhds H.one_mem
  have ne : (Fintype.card κ : L) ≠ 0 := by simp
  let ϑ (σ) := (α σ).trace / (β σ).trace
  have ta := (continuous_id.matrix_trace.tendsto _).comp ca
  have tb := (continuous_id.matrix_trace.tendsto _).comp cb
  have db := (continuous_id.matrix_det.tendsto _).comp cb
  simp only [id, one.1, one.2, trace_one, det_one, Function.comp_def] at ta tb db
  have t : Tendsto ϑ (𝓝 1) (𝓝 1) := div_self ne ▸ ta.div tb ne
  have good : ∀ᶠ σ in 𝓝 1, σ ∈ H ∧ ϑ σ ^ Fintype.card κ = (α σ).det / (β σ).det ∧ ϑ σ ≠ 0 := by
    filter_upwards [near, tb.eventually_ne ne, db.eventually_ne one_ne_zero, t.eventually_ne one_ne_zero] with σ m a b c
    refine ⟨m, ?_, c⟩
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ a) b, sub_eq_zero.1 (h σ m), mul_comm]
  have t₀ : Tendsto (fun x : GalQ × GalQ => x.1 * x.2) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := by
    simpa only [mul_one] using (tendsto_fst (f := 𝓝 (1 : GalQ))).mul (tendsto_snd (g := 𝓝 1))
  have hom : ∀ᶠ x : GalQ × GalQ in 𝓝 1 ×ˢ 𝓝 1, ϑ (x.1 * x.2) = ϑ x.1 * ϑ x.2 := by
    have z := (t.comp t₀).div ((t.comp tendsto_fst).mul (t.comp tendsto_snd)) (by simp)
    filter_upwards [(tendsto_finsetSum (.range (Fintype.card κ)) fun k _ => z.pow k).eventually_ne (b₂ := 0) (by simp),
      t₀.eventually good, tendsto_fst.eventually good, tendsto_snd.eventually good] with x s a b c
    refine eq_of_div_eq_one (sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum_mul _ _).trans ?_)).resolve_left s))
    change (ϑ (x.1 * x.2) / (ϑ x.1 * ϑ x.2)) ^ _ - 1 = 0
    rw [sub_eq_zero, div_pow, div_eq_one_iff_eq (pow_ne_zero _ (mul_ne_zero b.2.2 c.2.2)), mul_pow, a.2.1, b.2.1, c.2.1,
      (mul _ b.1 _ c.1).1, (mul _ b.1 _ c.1).2, det_mul, det_mul, div_mul_div_comm]
  obtain ⟨s, hs, hom⟩ := mem_prod_self_iff.1 hom
  obtain ⟨F, _, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (inter_mem hs good)
  let U := F.fixingSubgroup
  obtain ⟨i, q, k⟩ := conj_of_trace (G := U) ⟨⟨fun σ => α σ, one.1⟩, fun σ τ => (mul _ (le σ.2).2.1 _ (le τ.2).2.1).1⟩
    ⟨⟨fun σ => ϑ σ • β σ, by simp [ϑ, one.1, one.2]⟩, fun σ τ => by
      have : ϑ (σ * τ) = ϑ σ * ϑ τ := @hom (σ, τ) ⟨(le σ.2).1, (le τ.2).1⟩
      simp only [Subgroup.coe_mul, this, (mul _ (le σ.2).2.1 _ (le τ.2).2.1).2, smul_mul_smul_comm]⟩
    (by rw [← span U (F.fixingSubgroup_isOpen.mem_nhds U.one_mem), Set.image_eq_range]; rfl)
    fun σ => ((trace_smul _ _).trans (div_mul_cancel₀ _ (div_ne_zero_iff.1 (le σ.2).2.2.2).2)).symm
  exact ⟨ϑ, i, q, mem_of_superset (F.fixingSubgroup_isOpen.mem_nhds U.one_mem) fun σ m => k ⟨σ, m⟩⟩

variable [NormedAlgebra ℚ_[ℓ] L] {H : ℕ → Subgroup GalQ} {S : ℕ → Finset ℕ}

structure Mild (H : Subgroup GalQ) (S : Finset ℕ) (T : GalQ → Matrix ι ι ℚ_[ℓ]) : Prop where
  one : T 1 = 1
  mul (σ τ : H) : T (σ * τ) = T σ * T τ
  continuous : Continuous fun σ : H => T σ
  unramified (v : AlgebraicPrime) : v.p ∉ S → ∀ σ : H, v.IsInertia σ → T σ = 1

variable (ℓ L H S) in
def coeffs : Subalgebra L (ℕ → GalQ → L) where
  carrier := {f | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), ∀ n, ∃ (T : GalQ → Matrix ι ι ℚ_[ℓ]) (c : Matrix ι ι L),
    Mild (H n) (S n) T ∧ ∀ σ, f n σ = ∑ a, ∑ b, T σ a b • c a b}
  algebraMap_mem' c := ⟨Unit, inferInstance, inferInstance, fun n =>
    ⟨fun _ => 1, of fun _ _ => c, ⟨rfl, by simp, continuous_const, by simp⟩, by simp⟩⟩
  add_mem' := by
    rintro f g ⟨ι, _, _, a⟩ ⟨κ, _, _, b⟩
    refine ⟨ι ⊕ κ, inferInstance, inferInstance, fun n => ?_⟩
    obtain ⟨T, c, a, e⟩ := a n
    obtain ⟨T', c', b, e'⟩ := b n
    exact ⟨fun σ => fromBlocks (T σ) 0 0 (T' σ), fromBlocks c 0 0 c', ⟨by simp [a.one, b.one],
      fun σ τ => by simp [a.mul, b.mul, fromBlocks_multiply],
      a.continuous.matrix_fromBlocks continuous_const continuous_const b.continuous,
      fun v h σ i => by simp [a.unramified v h σ i, b.unramified v h σ i]⟩, fun σ => by simp [e, e']⟩
  mul_mem' := by
    rintro f g ⟨ι, _, _, a⟩ ⟨κ, _, _, b⟩
    refine ⟨ι × κ, inferInstance, inferInstance, fun n => ?_⟩
    obtain ⟨T, c, a, e⟩ := a n
    obtain ⟨T', c', b, e'⟩ := b n
    refine ⟨fun σ => T σ ⊗ₖ T' σ, c ⊗ₖ c', ⟨by simp [a.one, b.one], fun σ τ => by simp only [a.mul, b.mul, mul_kronecker_mul],
      continuous_matrix fun x y => (a.continuous.matrix_elem x.1 y.1).mul (b.continuous.matrix_elem x.2 y.2),
      fun v h σ i => by simp [a.unramified v h σ i, b.unramified v h σ i]⟩, fun σ => ?_⟩
    simp only [Pi.mul_apply, e, e', Finset.sum_mul_sum, Fintype.sum_prod_type, kronecker_apply, smul_mul_smul_comm]

theorem mem_coeffs {T : ℕ → GalQ → Matrix ι ι ℚ_[ℓ]} (h : ∀ n, IsRep (H n) (S n) (T n)) (i : ℕ → Matrix ι κ L)
    (q : ℕ → Matrix κ ι L) (x y) : (fun n σ => (q n * (T n σ).map (algebraMap ℚ_[ℓ] L) * i n) x y) ∈ coeffs L ℓ H S :=
  ⟨ι, inferInstance, inferInstance, fun n => ⟨T n, of fun a b => q n x a * i n b y,
    ⟨(h n).one, fun σ τ => (h n).mul σ.2 τ.2, (h n).continuous_hom,
      fun v m σ k => (h n).unramified (v.isPrimeOver k.1) m σ.2 k.toAbs⟩, fun σ => by
      rw [Finset.sum_comm]
      simp only [mul_apply, Finset.sum_mul, map_apply, of_apply, Algebra.smul_def]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring⟩⟩

variable [Chebotarev] {G : Gauge}

theorem eq_zero_of_small (o : ∀ n, IsOpen (H n : Set GalQ)) (u : ∀ n, Unram (S n) (H n))
    (mH : G.Mod fun n => ((H n).index : ℝ)) (mS : G.Mod fun n => logSum (S n)) {f} (h : f ∈ coeffs L ℓ H S) :
    ∃ x : ℕ → ℝ, G.Mod x ∧ ∀ n, (∀ σ ∈ H n, InWindow (S n) (x n) σ → f n σ = 0) → ∀ σ ∈ H n, f n σ = 0 := by
  obtain ⟨ι, _, _, h⟩ := h
  obtain ⟨C, -, k⟩ := span_frob ℓ (Module.finrank ℚ_[ℓ] (Matrix ι ι ℚ_[ℓ]))
  refine ⟨_, (((G.mod_const C).mul mH).mul ((G.mod_const 1).add mS)).pow 24, fun n z σ m => ?_⟩
  obtain ⟨T, c, a, e⟩ := h n
  let ρ : H n →* Matrix ι ι ℚ_[ℓ] := ⟨⟨fun σ => T σ, a.one⟩, a.mul⟩
  let l : Matrix ι ι ℚ_[ℓ] →ₗ[ℚ_[ℓ]] L := ∑ a, ∑ b, (entryLinearMap ℚ_[ℓ] ℚ_[ℓ] a b).smulRight (c a b)
  replace e (σ) : f n σ = l (T σ) := by simp [l, e]
  have := k _ (H n) (S n) ρ _ le_rfl (o n) (u n) (fun l => l.continuous_of_finiteDimensional.comp a.continuous) a.unramified
    le_rfl ⟨σ, m⟩
  refine (e σ).trans ((Submodule.span_le (p := LinearMap.ker l)).2 ?_ this)
  rintro _ ⟨τ, w, rfl⟩
  exact (e τ).symm.trans (z τ τ.2 w)

omit [Chebotarev] in
theorem one_le_norm_mul (m : ℕ) (h : m ≠ 0) : 1 ≤ ‖(m : ℚ_[ℓ])‖ * m := by
  have := (Fact.out : ℓ.Prime).pos
  rw [Padic.norm_eq_zpow_neg_valuation (by simpa), Padic.valuation_natCast, _root_.zpow_neg, one_le_inv_mul₀ (by positivity)]
  exact_mod_cast Nat.le_of_dvd h.bot_lt pow_padicValNat_dvd

variable {E : Type} [Ring E] [Algebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] [IsSemisimpleRing E] [IsAlgClosed L]
  [IsUltrametricDist L]

theorem exists_twist {val : E →ₐ[ℚ_[ℓ]] Matrix δ δ ℚ_[ℓ]} (inj : Function.Injective val) {ρ : GalQ → E}
    {T : ℕ → GalQ → Matrix ι ι ℚ_[ℓ]} (hV : ∀ n, IsRep (H n) (S n) fun σ => val (ρ σ)) (hT : ∀ n, IsRep (H n) (S n) (T n))
    (span : ∀ U ∈ 𝓝 (1 : GalQ), Submodule.span ℚ_[ℓ] (ρ '' U) = ⊤) (u : ∀ n, Unram (S n) (H n))
    (mH : G.Mod fun n => ((H n).index : ℝ)) (mS : G.Mod fun n => logSum (S n)) {φ : ℕ → E →ₗ[ℚ_[ℓ]] Matrix ι ι ℚ_[ℓ]}
    {B η : ℕ → ℝ} (mB : G.Mod B) (sη : G.Small η) (h : ∀ n, Approx val (φ n) ((fun σ => (ρ σ, T n σ)) '' H n) (B n) (η n))
    {y : δ → L} (hy : y ≠ 0) :
    ∃ (n m : ℕ) (_ : NeZero m) (β : GalQ → Matrix (Fin m) (Fin m) L) (ϑ : GalQ → L) (i q s : _) (r : Matrix (Fin m) δ L),
      r *ᵥ y ≠ 0 ∧ ∀ᶠ σ in 𝓝 1, Summand ((T n σ).map (algebraMap ℚ_[ℓ] L)) (β σ) i q ∧
        Summand ((val (ρ σ)).map (algebraMap ℚ_[ℓ] L)) (ϑ σ • β σ) s r := by
  obtain ⟨m, _, α, top, ⟨s, r, ne, sα⟩, occ⟩ := exists_constituent val inj hy
  obtain ⟨i, q, comm, small⟩ := exists_near inj mB sη h α top (occ _ _)
  let β (n σ) := q n * (T n σ).map (algebraMap ℚ_[ℓ] L) * i n
  let f (n σ) := defect (α (ρ σ)) (β n σ)
  have sβ : ∀ᶠ n in hyperfilter ℕ, ∀ σ ∈ H n, Summand ((T n σ).map (algebraMap ℚ_[ℓ] L)) (β n σ) (i n) (q n) :=
    comm.mono fun n k σ m => .of_commute k.1 (k.2 _ ⟨σ, m, rfl⟩)
  have mem : f ∈ coeffs L ℓ H S := by
    convert (defect (R := coeffs L ℓ H S) (of fun a b => ⟨_, mem_coeffs hV (fun _ => s) (fun _ => r) a b⟩)
      (of fun a b => ⟨_, mem_coeffs hT i q a b⟩)).2
    ext n σ
    refine Eq.trans ?_ (map_defect (((Pi.evalRingHom _ σ).comp (Pi.evalRingHom _ n)).comp (coeffs L ℓ H S).val.toRingHom) _ _).symm
    exact congrArg (defect · (β n σ)) (sα _).eq.symm
  obtain ⟨x, mx, enough⟩ := eq_zero_of_small (fun n => (hV n).isOpen) u mH mS mem
  obtain ⟨c, low⟩ := defect_lower (L := L) (κ := Fin m)
    (fun k z => by rw [← map_natCast (algebraMap ℚ_[ℓ] L), norm_algebraMap']; exact one_le_norm_mul k z)
    (Fintype.card δ) (Fintype.card ι)
  have (n : ℕ) : ∃ σ ∈ H n, (InWindow (S n) (x n) σ → f n σ = 0) → ∀ τ ∈ H n, f n τ = 0 := by
    by_contra! k
    obtain ⟨τ, a, b⟩ := (k 1 (one_mem _)).2
    exact b (enough n (fun σ m => (k σ m).1) τ a)
  choose σ hσ worst using this
  obtain ⟨n, sβ, lt⟩ := (sβ.and ((small _ fun n => ⟨σ n, hσ n, rfl⟩).norm.mul (((G.mod_const 2).mul mx).pow c)).lt_one).exists
  have zero := worst n fun ⟨v, w, fr⟩ => by
    by_contra z
    have hv := v.isPrimeOver fr.1
    have k := low v.p _ _ (mod_cast fr.1.two_le)
      ((((hV n).isWeil hv (mem_window.1 w).2.1 (hσ n) fr.toAbs).map _).summand (sα _))
      ((((hT n).isWeil hv (mem_window.1 w).2.1 (hσ n) fr.toAbs).map _).summand (sβ _ (hσ n))) z
    exact lt.not_ge ((k.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_of_mem_window w) c)
      (norm_nonneg _))).trans (le_abs_self _))
  have near : ∀ᶠ σ in 𝓝 1, σ ∈ H n := (hV n).isOpen.mem_nhds (one_mem _)
  have cont {ι : Type} [Fintype ι] [DecidableEq ι] {T : GalQ → Matrix ι ι ℚ_[ℓ]} (h : IsRep (H n) (S n) T)
      (i : Matrix ι (Fin m) L) (q : Matrix (Fin m) ι L) : ContinuousAt (fun σ => q * (T σ).map (algebraMap ℚ_[ℓ] L) * i) 1 :=
    (((continuous_const (y := q)).matrix_mul (continuous_id.matrix_map (continuous_algebraMap ℚ_[ℓ] L))).matrix_mul
      (continuous_const (y := i))).continuousAt.comp (h.continuous.continuousAt near)
  obtain ⟨ϑ, i', q', k⟩ := exists_character (α := fun σ => α (ρ σ)) (β := β n) (hV n).isOpen
    ⟨by rw [inj ((hV n).one.trans (map_one val).symm), map_one], by simpa [β, (hT n).one] using (sβ 1 (one_mem _)).one⟩
    (fun σ a τ b => ⟨by rw [inj (((hV n).mul a b).trans (map_mul val _ _).symm), map_mul], by
      rw [← ((sβ σ a).mul (sβ τ b)).eq, ← Matrix.map_mul, ← (hT n).mul a b]⟩)
    (by simpa only [(sα _).eq] using cont (hV n) s r) (cont (hT n) _ _)
    (fun U hU => by
      rw [eq_top_iff, ← top, Submodule.span_le, ← Set.image_image]
      rintro _ ⟨a, rfl⟩
      exact Submodule.span_subset_span ℚ_[ℓ] L _
        (Submodule.apply_mem_span_image_of_mem_span α.toLinearMap (by rw [span U hU]; trivial))) zero
  refine ⟨n, m, ‹_›, β n, ϑ, i n, q n, s * i', q' * r, fun z => ne ?_, (near.and k).mono fun σ h => ⟨sβ σ h.1, (sα _).trans h.2⟩⟩
  simpa [← Matrix.mul_assoc, mul_eq_one_comm.1 k.self_of_nhds.one] using congrArg (i' *ᵥ ·) z

end ShtukaTheory.Abelian.Twist
