import Gln.GaussianModel.SteinbergForms.Lamination.CanonicalBundles
import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.PeakSets
import Gln.GaussianModel.SteinbergForms.Variety.Cell.Basic
import Gln.GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.Generation

noncomputable section

namespace SteinbergForms.Lam.Carry
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Q Q' : Terms σ Hs₂ LeafGroup} {u v w : Width} {ι κ : Type}

structure HasWidth (Q : Terms σ Hs₂ LeafGroup) (w : Width) : Prop where
  nonneg : 0 ≤ w
  mem : Q.In (canonical w)
  le : Q.IsBoundedByWeight (metric w · 1)

theorem hasWidth_one : HasWidth (σ := σ) .one 0 := ⟨le_rfl, canonical_zero (σ := σ) ▸ Terms.in_one, by simp [Terms.IsBoundedByWeight]⟩

namespace HasWidth

theorem mul (h : HasWidth Q v) (k : HasWidth Q' w) (e : u = v + w) : HasWidth (Q.mul Q') u :=
  e ▸ ⟨add_nonneg h.1 k.1, (h.mem.mul k.mem).same (canonical_add h.1 k.1).symm, (h.le.mul k.le).mono ((metric_add h.1 k.1).mono fun _ e z => (e 1 z).ge)⟩

theorem pow (h : HasWidth Q w) : ∀ a : ℕ, HasWidth (Q.pow a) (a * w)
  | 0 => by simpa [Terms.pow] using hasWidth_one
  | a + 1 => h.mul (h.pow a) (by push_cast; ring)

theorem op_mem (h : HasWidth Q v) {L : SteinbergRankThree.Lam.Label K Hs₂ Γ LeafGroup} {s} (k : s ∈ L.sections (canonical w)) (p : 0 ≤ w) (e : u = v + w) :
    Q.op L.toCuts s ∈ L.sections (canonical u) := h.mem.op_mem (e ▸ canonical_add h.1 p) k

end HasWidth

theorem exists_nets : ∃ k : ℕ, ∀ a : Fin 2 → ℕ, (∀ j, a j ≠ 0) → ∃ N : Net Hs₂ Γ LeafGroup, N.m = k ∧ (∀ z, N.ω z = ∏ j, (canon (z j) ^ peakDeg m) ^ a j) ∧
    ∀ γ z, N.factor γ z = ∏ j, (jacobian j γ z ^ peakDeg m) ^ a j := by
  obtain ⟨W, o, one, b⟩ := exists_isOpen_mem_isCompact_closure (1 : LeafGroup)
  obtain ⟨R, h⟩ := exists_colouring polarisation o ⟨1, one⟩ b
  obtain ⟨T, cover⟩ := exists_crests (m := m) R
  have ev {ε : ℝ≥0} (p : 0 < ε) := eventually_all.2 fun γ : T => ((isPeak_slash (m := m)).choose_spec γ).eventually_mem p
  obtain ⟨R', r⟩ := (ev (inv_pos.2 ell_pos)).exists
  obtain ⟨C, mem, apart⟩ := h R'
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin C.m × (Fin 2 → T))
  refine ⟨k, fun a p => ?_⟩
  let ω (z : Hs₂) := ∏ j, (canon (z j) ^ peakDeg m) ^ a j
  let J (γ z) := ∏ j, (jacobian j γ z ^ peakDeg m) ^ a j
  let θ (c) (z : Hs₂) := ∏ j, slash (peakDeg m) ((e.symm c).2 j).1 peak (z j) ^ a j
  have keeps (γ : Γ) (z) : ‖J γ z‖₊ * ω (γ⁻¹ • z) = ω z := by simp only [J, ω, nnnorm_prod, nnnorm_pow, ← Finset.prod_mul_distrib, ← mul_pow, canon_inv_smul]
  have mul (γ δ : Γ) (z) : J (γ * δ) z = J γ z * J δ (γ⁻¹ • z) := by simp only [J, jacobian_mul, mul_pow, Finset.prod_mul_distrib]
  have large {ε : ℝ≥0} {c z} {γ : Γ} (h : ε * ω z < ‖J γ z * θ c (γ⁻¹ • z)‖₊) (j) :
      ε * canon ((γ⁻¹ • z) j) ^ peakDeg m < ‖slash (peakDeg m) ((e.symm c).2 j).1 peak ((γ⁻¹ • z) j)‖₊ := by
    rw [← keeps γ, nnnorm_mul, mul_left_comm] at h
    replace h := lt_of_mul_lt_mul_left' h
    generalize γ⁻¹ • z = y at h ⊢
    contrapose! h
    obtain ⟨b, q⟩ := Nat.exists_eq_succ_of_ne_zero (p j)
    simp only [θ, ω, nnnorm_prod, nnnorm_pow]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), q, pow_succ', pow_succ', ← mul_assoc, ← mul_assoc]
    gcongr ?_ * ?_ ^ _ * ∏ _ ∈ _, ?_ ^ _ <;> exact slash_peak_le ..
  refine ⟨{
    ω, factor := J, mul, keeps, m := k, α := Γ, Z c γ := γ • C.Z (e.symm c).1, θ c γ z := J γ z * θ c (γ⁻¹ • z)
    pos _ := Finset.prod_pos fun _ _ => pow_pos (pow_pos (canon_pos _) _) _
    nef := by simp only [ω, Fin.prod_univ_two]; exact (((nef_canon_apply ⊥ 0).pow (peakDeg m)).pow (a 0)).mul (((nef_canon_apply ⊥ 1).pow (peakDeg m)).pow (a 1))
    isFn_factor _ := by simp only [J]; is_fn
    one := by simp [J]
    measurable _ γ := by lamination_instances Hs₂ Γ LeafGroup; exact (C.measurable _).const_smul γ
    isFn c γ := .mul (by simp only [J]; is_fn) (.prod fun j _ => (((isPeak_slash (m := m)).choose_spec _).isFn.comp ((isFn_apply j).comp (isFn_gamma_smul isFn_id γ⁻¹))).pow _)
    le c γ z := by rw [← keeps γ z, nnnorm_mul]; gcongr; simp only [θ, ω, nnnorm_prod, nnnorm_pow]; gcongr; exact slash_peak_le ..
    permutes γ := ⟨.mulLeft γ, fun c a => by simp [mul_smul, mul, mul_assoc]⟩
    small c R D ε d q := ?_, cover g z := ?_, apart {c x y g z} h k l n := ?_ }, rfl, fun _ => rfl, fun _ _ => rfl⟩
  · obtain ⟨R', r, l⟩ := ((ev q).and (eventually_ge_atTop R)).exists
    filter_upwards [(IsLamination.proper (P := Hs₂) (Γ := Γ) R' (d.union C.bounded)).eventually_cofinite_notMem]
    rintro γ n ⟨_, ⟨g, a, rfl⟩, b⟩ z y
    exact not_lt.1 fun h => n ⟨⟨g, .inr (subset_closure (C.subset _ a)), .inl b⟩, _, mem_region_pi.2 fun j => r _ _ (large h j), by
      rw [smul_inv_smul]; exact region_mono l y⟩
  · obtain ⟨c, γ, x, y⟩ := C.cover g z
    choose δ t crest using fun j => cover _ (mem_region_pi.1 (mem c _ ((mul_lt_of_lt_one_left (polarisation.pos _) (inv_lt_one_of_one_lt₀ one_lt_ell)).trans_eq y.symm)) j)
    refine ⟨e (c, fun j => ⟨δ j, t j⟩), γ⁻¹, Set.mem_inv_smul_set_iff.2 (by simpa using x), ?_⟩
    rw [← keeps γ⁻¹ z, nnnorm_mul]; simp only [θ, ω, nnnorm_prod, nnnorm_pow, inv_inv, e.symm_apply_apply, mem_crest.1 (crest _)]
  · rw [Set.mem_smul_set_iff_inv_smul_mem] at h k
    exact (inv_mul_eq_one.1 (apart _ (y⁻¹ * x) _ h (by rwa [mul_smul, smul_inv_smul]) _ (mem_region_pi.2 fun j => r _ _ (large l j))
      (by rw [mul_smul, smul_inv_smul]; exact mem_region_pi.2 fun j => r _ _ (large n j)))).symm

variable (σ K ι) in
def Spans (u v : Width) : Prop := ∃ Q : ι → Terms σ Hs₂ LeafGroup, (∀ c, HasWidth (Q c) u) ∧ ∀ L : SteinbergRankThree.Lam.Label K Hs₂ Γ LeafGroup, ∀ w ≥ v,
  L.sections (canonical (u + w)) ≤ ⨆ c, (L.sections (canonical w)).map ((Q c).op L.toCuts)

theorem Spans.mul (p : 0 ≤ w) : Spans σ K ι u v → Spans σ K κ w v → Spans σ K (ι × κ) (u + w) v := fun ⟨Q, q, h⟩ ⟨Q', q', k⟩ => by
  refine ⟨fun c => (Q c.1).mul (Q' c.2), fun c => (q _).mul (q' _) rfl, fun L x l => ?_⟩
  rw [add_assoc]
  refine (h L _ (le_add_of_nonneg_of_le p l)).trans (iSup_le fun c => Submodule.map_le_iff_le_comap.2 ((k L x l).trans ?_))
  exact iSup_le fun b => Submodule.map_le_iff_le_comap.2 fun s y => Submodule.mem_iSup_of_mem (c, b) ⟨s, y, Terms.op_mul ..⟩

theorem spans_of_net (N : Net Hs₂ Γ LeafGroup) {a : Fin 2 → ℕ} (weight : ∀ z, N.ω z = ∏ j, (canon (z j) ^ peakDeg m) ^ a j)
    (factor : ∀ γ z, N.factor γ z = ∏ j, (jacobian j γ z ^ peakDeg m) ^ a j) {x : ℝ} (p : 0 < x) (l : ∀ j, (N.m + 1) * (a j * x) < v j) :
    Spans σ K (Fin N.m) (a · * x) v := by
  have d : (0 : ℝ) < peakDeg m := by unfold peakDeg; positivity
  have ex (y : ℝ) : ∀ᶠ i : σ in σ.𝒰, ∀ j, expo (a j * y) i = peakDeg m * a j * expo (y / peakDeg m) i :=
    eventually_all.2 fun j => (eventually_exponent_nat_mul (peakDeg m * a j) (y / peakDeg m)).mono fun i e => by rw [← e]; congr 1; push_cast; field_simp
  have same (y : ℝ) : (N.cocycle (σ := σ) (y / peakDeg m)).Same (canonical (a · * y)) := fun _ => (ex y).mono fun i e => by
    ext; simp only [Net.cocycle_toFun, canonical_toFun, factor, e, pow_mul, Finset.prod_pow]
  have s := N.isScalar (σ := σ) (div_pos p d)
  refine ⟨fun c => ⟨_, _, _, (s c).measurable, fun a _ => (N.isFn c a).pow _, (s c).isMult, (s c).small⟩,
    fun c => ⟨fun _ => mul_nonneg (by simp) p.le, .same (fun γ => ?_) (same x), fun b R => (ex x).mono fun i e z _ => ?_⟩, fun L w k => ?_⟩
  · exact (N.permutes γ).imp fun e h a => ⟨(h c a).1, by simp [(h c a).2, mul_pow]⟩
  · dsimp only; grw [nnnorm_pow, N.le]; simp only [metric, weight, e, pow_mul, Finset.prod_pow, le_refl]
  obtain ⟨w, rfl⟩ : ∃ u : Width, u + (a · * ((N.m + 1) * x)) = w := ⟨_, sub_add_cancel ..⟩
  have q : w.Pos := fun j => by linarith [l j, show v j ≤ w j + _ from k j]
  have e {y : ℝ} (o : 0 ≤ y) : L.T (canonical w * N.cocycle (y / peakDeg m)) (metric w * N.weight (y / peakDeg m)) = L.sections (canonical (w + (a · * y))) :=
    (Label.T_eq_sections ((isMetric_metric _).mul ((N.nef.isMetric N.pos).power (.expo _))) ((keeps_metric _).mul (N.keeps_weight _))).trans
      (Label.sections_congr (((Cocycle.Same.refl _).mul (same y)).trans (canonical_add q.le fun _ => mul_nonneg (by simp) o).symm))
  have h := (N.regular L (isWide_metric q) (keeps_metric _)).eq_iSup (v := (N.m + 1) * x / peakDeg m) (by positivity) (div_pos p d)
    (by dsimp only; rw [mul_div_assoc]; linarith [div_pos p d])
  rw [← add_div, e (by positivity), e (by positivity)] at h
  exact le_trans (le_of_eq (congrArg (L.sections <| canonical ·) (by ext; dsimp; ring))) h.le

theorem exists_spans : ∃ C : ℝ, ∀ a : ℕ, ∃ (ι : Type) (_ : Fintype ι), ∀ (σ : Scale) (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (u : Width), u.Pos →
    Spans σ K ι (a * u) (C • u) := by
  obtain ⟨k, h⟩ := exists_nets
  refine ⟨k + 2, fun a => ?_⟩
  induction a with
  | zero =>
    refine ⟨Unit, inferInstance, fun σ K _ _ _ u _ => ⟨fun _ => .one, by simpa using hasWidth_one, fun L w _ s x => ?_⟩⟩
    rw [Nat.cast_zero, zero_mul, zero_add] at x
    exact Submodule.mem_iSup_of_mem () ⟨s, x, (Terms.op_one _ s).trans (Label.mem_sections.1 x).1⟩
  | succ a ih =>
  obtain ⟨ι, _, ih⟩ := ih
  refine ⟨(Fin k × Fin k) × ι, inferInstance, fun σ K _ _ _ u p => ?_⟩
  have one (b : Fin 2 → ℕ) (z : ∀ j, b j ≠ 0) {x : ℝ} (q : 0 < x) (l : ∀ j, b j * x ≤ u j) : Spans σ K (Fin k) (b · * x) ((k + 2 : ℝ) • u) := by
    obtain ⟨N, rfl, w, f⟩ := h b z
    exact spans_of_net N w f q fun j => by grw [l]; dsimp; linarith [p j]
  obtain ⟨b, big⟩ := exists_nat_gt (1 ⊔ (u 0 / u 1 ⊔ u 1 / u 0))
  rw [sup_lt_iff, sup_lt_iff, div_lt_iff₀ (p 1), div_lt_iff₀ (p 0)] at big
  have z : b ≠ 0 := by rintro rfl; norm_num at big
  have d : 0 < (b : ℝ) ^ 2 - 1 := by nlinarith
  obtain ⟨x, y, x0, y0, e⟩ : ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ ∀ j, (![1, b] j : ℕ) * x + (![b, 1] j : ℕ) * y = u j :=
    ⟨_, _, div_pos (sub_pos.2 big.2.1) d, div_pos (sub_pos.2 big.2.2) d, fun j => by fin_cases j <;> simp <;> field⟩
  convert Spans.mul (mul_nonneg a.cast_nonneg p.le) (.mul (fun j => mul_nonneg (![b, 1] j).cast_nonneg y0.le)
    (one ![1, b] (by simp [z]) x0 fun j => e j ▸ le_add_of_nonneg_right (by positivity))
    (one ![b, 1] (by simp [z]) y0 fun j => e j ▸ le_add_of_nonneg_left (by positivity))) (ih σ K u p) using 1
  ext j; rw [Pi.add_apply, Pi.add_apply, e]; simp; ring

end SteinbergForms.Lam.Carry
