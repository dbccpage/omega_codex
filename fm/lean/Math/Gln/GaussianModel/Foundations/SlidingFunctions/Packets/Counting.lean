import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.AlmostPeriodic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Module Finset ComplexConjugate
open Integers (PrimePlace placesOver window HoldsForMostPlaces)

section
variable {G : Type} [Group G] {H : Subgroup G} {X : Finset (G → ℂ)} {φ χ : G → ℂ}

def packet (d : ℕ) (P : Finset (G → ℂ)) : G → ℂ := ∑ χ ∈ P, (dim χ / d : ℂ) • χ

structure IsPacket [TopologicalSpace G] (H : Subgroup G) (d : ℕ) (P : Finset (G → ℂ)) : Prop where
  unitary : ∀ χ ∈ P, IsUnitary H χ
  sum : ∑ χ ∈ P, dim χ ^ 2 = d ^ 2

variable [Characters G]

theorem mem_translates_sum (irr : ∀ χ ∈ X, IsIrr H χ) {a : (G → ℂ) → ℂ} (m : χ ∈ X) (ne : a χ ≠ 0) : χ ∈ translates H (∑ χ ∈ X, a χ • χ) := by
  obtain ⟨d, ρ, i, e⟩ := irr χ m
  obtain ⟨c, sub, one, zero⟩ := Characters.separate 1 X i
  simp only [mul_one, e] at one zero
  rw [← Submodule.smul_mem_iff _ ne]
  convert Submodule.sum_smul_mem _ (t := c.support) c fun g m => translate_mem (∑ χ ∈ X, a χ • χ) (sub m)
  trans ∑ ψ ∈ X, a ψ • convolve c ψ
  · rw [sum_eq_single_of_mem χ m fun ψ m n => by simp [zero ψ m (irr ψ m) n], one]
  ext σ
  simp only [Finset.sum_apply, Pi.smul_apply, convolve, Finsupp.sum, smul_eq_mul, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun g i => sum_congr rfl fun ψ m => by rw [(irr ψ m).isChar.mem_classes.2 g (sub i), mul_left_comm])

theorem pieces_finset (irr : ∀ χ ∈ X, IsIrr H χ) : pieces H (∑ χ ∈ X, χ) = X.1 := by rw [← Characters.pieces_sum irr, sum_val]; rfl

theorem finrank_finset [H.FiniteIndex] (irr : ∀ χ ∈ X, IsIrr H χ) : finrank ℂ (translates ⊤ (∑ χ ∈ X, χ)) = H.index * ∑ χ ∈ X, dim χ ^ 2 := by
  rw [(Characters.finrank_translates (.sum fun χ m => (irr χ m).isChar) le_top (relIndex_ne_zero H ⊤)).2]
  simp [parts, pieces_finset irr]

end

theorem tight {I J : Type} [Fintype I] {X : Finset J} {n : J → ℕ} {d : I → ℕ} {a : I → J → ℂ}
    (norm : ∑ j ∈ X, ‖∑ i, d i * a i j‖ ^ 2 ≤ ∑ i, (d i : ℝ) ^ 2) (one : ∀ i, d i ≤ ∑ j ∈ X, (a i j).re * n j) (le : ∑ j ∈ X, n j ^ 2 ≤ ∑ i, d i ^ 2) :
    ∑ i, d i ^ 2 ≤ ∑ j ∈ X, n j ^ 2 ∧ (∀ j ∈ X, ∑ i, d i * a i j = n j) ∧ ∀ i, (d i : ℝ) ^ 2 = ∑ j ∈ X, (d i * a i j).re * n j := by
  have each (i) (_ : i ∈ univ) : (d i : ℝ) ^ 2 ≤ ∑ j ∈ X, (d i * a i j).re * n j := by
    simpa [sq, mul_sum, mul_assoc] using mul_le_mul_of_nonneg_left (one i) (d i).cast_nonneg
  have e : ∑ j ∈ X, ‖∑ i, d i * a i j - n j‖ ^ 2 =
      ∑ j ∈ X, ‖∑ i, d i * a i j‖ ^ 2 + ∑ j ∈ X, (n j : ℝ) ^ 2 - 2 * ∑ i, ∑ j ∈ X, (d i * a i j).re * n j := by
    rw [sum_comm]; simp only [Complex.sq_norm, Complex.normSq_sub]
    simp [sum_add_distrib, sq, mul_sum, sum_mul]
  have pos : 0 ≤ ∑ j ∈ X, ‖∑ i, d i * a i j - n j‖ ^ 2 := by positivity
  have all := sum_le_sum each
  rify at le
  refine ⟨by rify; linarith, fun j m => ?_, fun i => (sum_eq_sum_iff_of_le each).1 (by linarith) i (mem_univ i)⟩
  simpa [sub_eq_zero] using (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 (pos.antisymm' (by linarith)) j m

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {H : Subgroup GalQ}
  {t φ ψ : Z → ℂ} {l : Filter ℝ} {u : Ultrafilter ℝ}

theorem volume_subgroup {H : Subgroup Z} [H.FiniteIndex] (o : IsOpen (H : Set Z)) (real : ∀ t, Z.real t ∈ H) {len : ℝ} (pos : 0 ≤ len) :
    (volume.restrict (positionSlab Z 0 len)).real H = len / H.index := by
  have i := relIndex_ne_zero H ⊤
  have mem (g z : Z) : Z.phase g⁻¹ * z ∈ H ↔ g⁻¹ * z ∈ H := by rw [Z.phase_apply, mul_assoc, H.mul_mem_cancel_left (real _)]
  have same (g : Z) : (volume.restrict (positionSlab Z 0 len)).real ((g⁻¹ * ·) ⁻¹' H) = (volume.restrict (positionSlab Z 0 len)).real H := by
    simp only [Measure.real, Measure.restrict_apply' (Z.measurable_pos measurableSet_Ico)]
    rw [← measure_preimage_mul volume (Z.phase g⁻¹) (H ∩ _)]
    congr 2; ext z; exact and_congr (mem g z).symm (by simp)
  have := measureReal_biUnion_finset (μ := volume.restrict (positionSlab Z 0 len)) (s := reps H ⊤) (f := fun g => (g⁻¹ * ·) ⁻¹' H)
    (fun a m b n ne => Set.disjoint_left.2 fun z x y => ne ((existsUnique_reps i (Subgroup.mem_top z)).unique ⟨m, x⟩ ⟨n, y⟩))
    fun g _ => measurable_const_mul _ o.measurableSet
  rw [Set.iUnion₂_eq_univ_iff.2 fun z => by simpa using (existsUnique_reps i (Subgroup.mem_top z)).exists] at this
  simp only [same, sum_const, card_reps i, H.relIndex_top_right, nsmul_eq_mul] at this
  refine eq_div_of_mul_eq (by simpa using i) ((mul_comm ..).trans (this.symm.trans ?_))
  simp [Measure.real, Z.volume_preimage_pos, pos]

theorem Lim.sum {I : Type} [Fintype I] {φ ψ : I → Z → ℂ} (h : ∀ i, Lim l (φ i) (ψ i)) (c : I → ℂ) : Lim l (∑ i, c i • φ i) (∑ i, c i • ψ i) := by
  induction (univ : Finset I) using cons_induction with
  | empty => simp +contextual [lim_iff]
  | cons i s _ k => rw [sum_cons, sum_cons]; exact ((uniformContinuous_const_smul (c i)).comp_tendstoUniformly (h i)).add k

theorem Mean.norm_eq [l.NeBot] [H.FiniteIndex] (h : Mean T l t ψ) (o : IsOpen (H : Set GalQ)) (p : φ ∈ periodic Z) (lim : Lim l φ ψ) {m c : ℝ}
    (norm : HasNorm (pre T H) φ m) (sq : ∀ len ≥ 0, Tendsto (fun P => ∫ ω, ‖t (T.θ ω)‖ ^ 2 ∂window D len P) atTop (𝓝 (len / H.index * c))) :
    m ≤ c ∧ (c ≤ m → TendsToZeroInMeanSquare T l (t - φ)) := by
  have defect {len} (pos) (a) := h.defect p.1 lim (((sq len pos).comp (tendsto_atTop_add_const_right _ a tendsto_id)).mono_left h.le)
  have key {len} (pos) := norm (volume.restrict (positionSlab Z 0 len)) (len / H.index * c) fun g _ => (integral_positionSlab_mul_right (‖φ ·‖ ^ 2) ..).trans_le <|
    lim.symm.integral_positionSlab_norm_sq_mem (lim.periodic p) isClosed_Iic (fun a => sub_nonneg.1 (ge_of_tendsto' (defect pos a) fun _ => by positivity)) _
  have vol {len} := volume_subgroup (len := len) (isOpen_pre T o) (real_mem_pre T)
  have : (0 : ℝ) < H.index := mod_cast Subgroup.FiniteIndex.index_ne_zero.bot_lt
  rw [index_pre] at vol
  refine ⟨le_of_mul_le_mul_left (vol zero_le_one ▸ (key zero_le_one).1) (by positivity), fun le B b => ?_⟩
  have pos : 0 ≤ 2 * B := by positivity
  have eq := lim.integral_positionSlab_norm_sq_mem p isClosed_singleton (len := 2 * B) (S := {2 * B / H.index * c}) (fun a => by
    simpa [integral_positionSlab_mul_right (‖φ ·‖ ^ 2)] using (key pos).2 (by rw [vol pos]; gcongr) _ (real_mem_pre T a)) (-B)
  exact ((h.bdd.op (.of_bounded p.1) (· - ·)).tendsto_err h.le).2 (by simpa only [Set.mem_singleton_iff.1 eq, sub_self] using! defect pos (-B))

structure IsTrace (H : Subgroup GalQ) (d : ℕ) (t : Z → ℂ) (W : Submodule ℂ (Z → ℂ)) : Prop where
  pos : 0 < d
  bdd : Bdd T t
  mem_classes : t ∈ classes ℂ (pre T H)
  unramified : ∀ᶠ p in cofinite, T.inertia p ≤ kernel t
  stable : ∀ φ ∈ W, translates ⊤ φ ≤ W
  means {ξ : ℕ → ℝ} : Tendsto ξ atTop atTop → ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∃ ψ ∈ W, Mean T (map (ξ ∘ k) atTop) t ψ
  existsRecurrentHom : ∀ ε > 0, ∃ g : ℝ → Z, Continuous g ∧ (∀ a b, g (a + b) = g a * g b) ∧ ∃ δ > 0, ∀ᶠ z in cofiniteFrobeniusFilter T,
    dist (Z.phase z) 1 < δ → dist (Z.phase (g (Z.pos z))) 1 < δ → d - ε ≤ (t z).re

variable {T}

theorem IsTrace.le_one {d W} (h : IsTrace T H d t W) (mean : Mean T u t ψ) (lim : Lim u φ ψ) : d ≤ (φ 1).re := by
  refine le_of_forall_sub_le fun ε pos => ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (lim.symm.tendsto_at 1)) (eventually_map.2 ?_)
  obtain ⟨g, c, add, δ, pos, near⟩ := h.existsRecurrentHom ε pos
  obtain ⟨k, -, lim⟩ := Z.isCompact_ker.ultrafilter_le_nhds (u.map fun ξ => Z.phase (g ξ)) (by simp)
  have close := Metric.tendsto_nhds.1 lim (δ / 2) (half_pos pos)
  refine close.mono fun a h => mean.le_re (V := {y | dist (Z.phase y) 1 < δ ∧ dist (Z.phase (g (Z.pos y)) * k) 1 < δ / 2})
    (((isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)).mem_nhds ⟨by simpa [Z.phase_apply, Z.real_neg], ?_⟩)
    near (close.mono fun ξ h z near ⟨x, y⟩ => near (by simpa [show Z.phase (Z.real ξ) = 1 by simp [Z.phase_apply, Z.real_neg]] using x) ?_)
  · rw [← dist_mul_left (Z.phase (g a)), ← mul_assoc, ← map_mul, ← add]
    simpa [show g 0 = 1 by simpa using add 0 0, dist_comm] using h
  rw [← dist_mul_left (Z.phase (g (Z.pos (z * (Z.real ξ)⁻¹)))), ← map_mul, ← add] at h
  simpa using (dist_triangle ..).trans_lt (add_lt_add h y)

variable [Characters Z]

theorem expand {H : Subgroup Z} (o : IsOpen (H : Set Z)) (p : φ ∈ periodic Z) (cls : φ ∈ classes ℂ H) :
    (∀ χ, coefs H φ χ ≠ 0 → IsUnitary H χ ∧ χ ∈ translates ⊤ φ) ∧
      ∀ X, (coefs H φ).support ⊆ X → φ = ∑ χ ∈ X, coefs H φ χ • χ ∧ HasNorm H φ (∑ χ ∈ X, ‖coefs H φ χ‖ ^ 2) := by
  obtain ⟨Y, a, un, eq, norm⟩ := expansion o p.1 p.2 cls
  have irr (χ m) := (un χ m).isIrr
  have e (χ) := eq ▸ coefs_sum (χ := χ) irr a
  have mem {χ} (n : coefs H φ χ ≠ 0) : χ ∈ Y ∧ a χ ≠ 0 := by simpa [e] using n
  refine ⟨fun χ n => ⟨un χ (mem n).1, translates_mono le_top (eq ▸ mem_translates_sum irr (mem n).1 (mem n).2)⟩, fun X sub => ?_⟩
  have same {M : Type} [AddCommMonoid M] (f : _ → ℂ → M) (z : ∀ χ, f χ 0 = 0) : ∑ χ ∈ X, f χ (coefs H φ χ) = ∑ χ ∈ Y, f χ (a χ) := by
    rw [← Finsupp.sum_of_support_subset _ sub f fun χ _ => z χ,
      Finsupp.sum_of_support_subset _ (fun χ m => (mem (Finsupp.mem_support_iff.1 m)).1) f fun χ _ => z χ]
    simp +contextual [e]
  rw [same (fun χ c => c • χ) (by simp), same (fun _ c => ‖c‖ ^ 2) (by simp)]
  exact ⟨eq, norm⟩

variable [H.FiniteIndex] {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} {t : I → Z → ℂ} {W : I → Submodule ℂ (Z → ℂ)} {V : Submodule ℂ (Z → ℂ)}
  [FiniteDimensional ℂ V] (o : IsOpen (H : Set GalQ)) (h : ∀ i, IsTrace T H (d i) (t i) (W i))
  (orth : ∀ i j, ∀ len ≥ 0, Tendsto (fun P => ∫ ω, t i (T.θ ω) * conj (t j (T.θ ω)) ∂window D len P) atTop (𝓝 (if i = j then len / H.index else 0)))
  (sub : ∀ i, W i ≤ V) (le : finrank ℂ V ≤ H.index * ∑ i, d i ^ 2) (sep : H.index * ∑ i, d i ^ 2 ≤ finrank ℂ V → ∀ i j, ∀ φ ∈ W i, φ ∈ W j → φ ≠ 0 → i = j)

omit [Characters Z] [H.FiniteIndex] in
include h orth in
theorem tendsto_sq (c : I → ℂ) (len) (pos : len ≥ 0) :
    Tendsto (fun P => ∫ ω, ‖(∑ i, c i • t i) (T.θ ω)‖ ^ 2 ∂window D len P) atTop (𝓝 (len / H.index * ∑ i, ‖c i‖ ^ 2)) := by
  rw [← tendsto_ofReal_iff]
  convert (tendsto_finsetSum univ fun (x : I × I) _ => (orth x.1 x.2 len pos).const_mul (c x.1 * conj (c x.2))).congr' _
  · simp [Fintype.sum_prod_type, Complex.mul_conj', mul_sum, mul_comm]
  filter_upwards [eventually_all.2 fun x : I × I => ((h x.1).bdd.op (h x.2).bdd fun a b => a * conj b).integrable continuous_one 0 len] with ξ i
  simp only [Pi.one_apply, mul_one, add_zero] at i
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun x _ => (i x).const_mul _, ← integral_complex_ofReal]
  simp [← Complex.mul_conj', Fintype.sum_prod_type, sum_mul_sum, mul_mul_mul_comm]

include o h orth sub le sep

theorem packets_along (top : ↑u ≤ (atTop : Filter ℝ)) {ψ : I → Z → ℂ} (mem : ∀ i, ψ i ∈ W i) (mean : ∀ i, Mean T u (t i) (ψ i)) :
    H.index * ∑ i, d i ^ 2 ≤ finrank ℂ V ∧ ∀ i, ∃ P, IsPacket (pre T H) (d i) P ∧ (∀ χ ∈ P, χ ∈ W i) ∧ TendsToZeroInMeanSquare T u (t i - packet (d i) P) := by
  classical
  have this (i) : ∃ φ ∈ W i, φ ∈ periodic Z ∧ φ ∈ classes ℂ (pre T H) ∧ Lim u φ (ψ i) := by
    have p : ψ i ∈ periodic Z := ⟨(mean i).mem_bounded, Submodule.finiteDimensional_of_le (((h i).stable _ (mem i)).trans (sub i))⟩
    have cls := (mean i).mem_classes o (h i).mem_classes ((h i).unramified.and (unramified T p))
    obtain ⟨φ, lim⟩ := exists_lim p (u.map (-·))
    have m := lim.mem p (V := classes ℂ (pre T H)) fun ξ =>
      ⟨fun z n => cls.1 _ (by simpa using n), fun g m z => by beta_reduce; rw [mul_assoc, cls.2 g m, mul_assoc, Z.real_comm, mul_assoc]⟩
    exact ⟨φ, (h i).stable _ (mem i) m.1, lim.periodic p, m.2, by simpa [-Filter.map_neg, Function.comp_def] using lim.symm⟩
  choose φ mem per cls lim using this
  have ex (i) := expand (isOpen_pre T o) (per i) (cls i)
  let a (i) := coefs (pre T H) (φ i)
  let X := univ.biUnion fun i => (a i).support
  have inside (i) : (a i).support ⊆ X := subset_biUnion_of_mem (fun i => (a i).support) (mem_univ i)
  have member {i χ} (n : a i χ ≠ 0) : IsUnitary (pre T H) χ ∧ χ ∈ W i := ((ex i).1 χ n).imp_right ((h i).stable _ (mem i) ·)
  have occurs {χ} (m : χ ∈ X) : ∃ i, a i χ ≠ 0 := by simpa [X] using m
  have norm (c : I → ℂ) := by
    have p := Submodule.sum_smul_mem _ (t := univ) c fun i _ => per i
    refine (Mean.sum univ top fun i => (mean i).smul (c i)).norm_eq T o p (.sum lim c) (m := ∑ χ ∈ X, ‖∑ i, c i * a i χ‖ ^ 2) ?_ (tendsto_sq h orth c)
    simpa using ((expand (isOpen_pre T o) p (Submodule.sum_smul_mem _ c fun i _ => cls i)).2 X (by
      simpa using Finsupp.support_finsetSum.trans (biUnion_mono fun i _ => Finsupp.support_smul (b := c i) (g := a i)))).2
  have rank : H.index * ∑ χ ∈ X, dim χ ^ 2 ≤ finrank ℂ V := by
    rw [← index_pre T, ← finrank_finset fun χ m => (member (occurs m).choose_spec).1.isIrr]
    refine Submodule.finrank_mono (translates_le.2 fun g k => ?_)
    convert V.sum_mem (t := X) fun χ m => sub _ ((h _).stable _ (member (occurs m).choose_spec).2 (translate_mem χ k)) using 1
    ext; simp
  obtain ⟨full, sum, sq⟩ := tight (X := X) (n := dim) (d := d) (a := fun i => a i) (by simpa using (norm (d ·)).1)
    (fun i => ((h i).le_one (mean i) (lim i)).trans_eq (by
      conv_lhs => rw [((ex i).2 X (inside i)).1, Finset.sum_apply, Complex.re_sum]
      exact sum_congr rfl fun χ m => by simp [← (member (occurs m).choose_spec).1.isIrr.isChar.cast_dim, a]))
    (Nat.le_of_mul_le_mul_left (rank.trans le) Subgroup.FiniteIndex.index_ne_zero.bot_lt)
  have full := (Nat.mul_le_mul_left _ full).trans rank
  refine ⟨full, fun i => ?_⟩
  have ne := (h i).pos.ne'
  have val {χ} (m : χ ∈ (a i).support) : a i χ = dim χ / d i := by
    have k := member (Finsupp.mem_support_iff.1 m)
    rw [← sum χ (inside i m), Fintype.sum_eq_single i fun j n => mul_eq_zero_of_right _ <| by_contra fun z =>
      n (sep full j i χ (member z).2 k.2 k.1.isIrr.ne_zero)]
    simp [ne]
  have total : ∑ χ ∈ (a i).support, (dim χ : ℝ) ^ 2 = d i ^ 2 := by
    rw [sq i, ← sum_subset (inside i) (by simp +contextual)]
    exact sum_congr rfl fun χ m => by simp [val m, mul_div_cancel₀, ne, _root_.sq]
  refine ⟨(a i).support, ⟨fun χ m => (member (Finsupp.mem_support_iff.1 m)).1, mod_cast total⟩, fun χ m => (member (Finsupp.mem_support_iff.1 m)).2, ?_⟩
  have eq : ∑ χ ∈ (a i).support, a i χ • χ = packet (d i) (a i).support := sum_congr rfl fun χ m => by rw [val m]
  rw [← ((ex i).2 _ subset_rfl).1.trans eq]
  have := (norm (Pi.single i 1)).2
  simp only [Pi.single_apply, ite_mul, ite_smul, one_mul, zero_mul, one_smul, zero_smul, sum_ite_eq', mem_univ, ite_true] at this
  refine this ?_
  rw [← sum_subset (inside i) (by simp +contextual), sum_congr (s₁ := (a i).support) rfl fun χ m => by rw [val m]]
  simp [div_pow, ← sum_div, total, ne, apply_ite (‖·‖ : ℂ → ℝ)]

theorem exists_packets : ∃ P : I → Finset (Z → ℂ), (∀ i j, ∀ χ ∈ P i, χ ∈ P j → i = j) ∧
    ∀ i, IsPacket (pre T H) (d i) (P i) ∧ TendsToZeroInMeanSquare T atTop (t i - packet (d i) (P i)) := by
  have along (S : Set ℝ) (often : ∃ᶠ ξ in atTop, ξ ∈ S) : ∃ u : Ultrafilter ℝ, ↑u ≤ (atTop : Filter ℝ) ∧ S ∈ u ∧ ∀ i ∈ univ, ∃ ψ ∈ W i, Mean T u (t i) ψ := by
    obtain ⟨ξ, top, m, all⟩ : ∃ ξ : ℕ → ℝ, Tendsto ξ atTop atTop ∧ (∀ n, ξ n ∈ S) ∧ ∀ i ∈ univ, ∃ ψ ∈ W i, Mean T (map ξ atTop) (t i) ψ := by
      induction (univ : Finset I) using cons_induction with
      | empty => simpa using exists_seq_forall_of_frequently often
      | cons i s _ k =>
        obtain ⟨ξ, top, m, all⟩ := k
        obtain ⟨k, sub, new⟩ := (h i).means top
        exact ⟨_, top.comp sub, fun _ => m _, (forall_mem_cons ..).2 ⟨new, fun j m => (all j m).imp fun _ => .imp_right (·.mono (tendsto_map.comp sub))⟩⟩
    obtain ⟨u, le⟩ := Ultrafilter.exists_le (map ξ atTop)
    exact ⟨u, le.trans top, le (univ_mem' (f := atTop) m), fun i m => (all i m).imp fun _ => .imp_right (·.mono le)⟩
  choose u top inside ψ mem mean using along
  have main (S often) := packets_along o h orth sub le sep (top S often) (fun i => mem S often i (mem_univ i)) fun i => mean S often i _
  have fin : {χ | IsIrr (pre T H) χ ∧ χ ∈ V}.Finite := LinearIndependent.finite (R := ℂ) (f := fun χ : {χ // _ ∧ χ ∈ V} => (⟨χ, χ.2.2⟩ : V))
    (.of_comp V.subtype ((Characters.independent (pre T H)).mono (t := {χ | IsIrr (pre T H) χ ∧ χ ∈ V}) fun _ h => h.1))
  have this (i) := exists_tendsToZeroInMeanSquare (T := T) (P := packet (d i) '' {P | IsPacket (pre T H) (d i) P ∧ ∀ χ ∈ P, χ ∈ W i}) (h i).bdd.1
    (.image _ (fin.toFinset.powerset.finite_toSet.subset fun P k => mem_powerset.2 fun χ m => fin.mem_toFinset.2 ⟨(k.1.1 χ m).isIrr, sub i (k.2 χ m)⟩))
    (Set.image_subset_iff.2 fun P k => Submodule.sum_smul_mem (periodic Z) _ fun χ m => (k.1.1 χ m).periodic (isOpen_pre T o)) fun S often =>
      have ⟨P, a, b, c⟩ := (main S often).2 i
      ⟨_, top S often, inferInstance, inside S often, _, ⟨P, ⟨a, b⟩, rfl⟩, c⟩
  simp only [Set.exists_mem_image] at this
  choose P k fade using this
  exact ⟨P, fun i j χ m n => sep (main .univ (.of_forall Set.mem_univ)).1 i j χ ((k i).2 χ m) ((k j).2 χ n) ((k i).1.1 χ m).isIrr.ne_zero,
    fun i => ⟨(k i).1, fade i⟩⟩

end GaussianFoundations.SlidingFunctions.Packets
