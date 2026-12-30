import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Basic
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.ShearAverage.Chains

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic MeasureTheory Matrix
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {n r m p₀ : ℕ} {ψ : AddChar (Adele k) Circle}
  {F W W' : G k n → ℂ} {y : ℝ}

namespace Sharp
variable {s : ℕ} {Y : Mat k s r → G k n}

def term (Y : Mat k s r → G k n) (F : G k n → ℂ) (g a : G k n) : ℂ := ∫ x, F (a * Y x * g) ∂cellMeasure k s r

def kind (ψ : AddChar (Adele k) Circle) (Y : Mat k s r → G k n) (a : G k n) : Set (Mat k s r × ℂ) :=
  {p | ∃ u ∈ Uni k n, a * Y p.1 = u * a ∧ generic ψ u = p.2}

theorem kind_mul {u : G k n} (hu : u ∈ Uni k n) (a : G k n) : kind ψ Y (u * a) = kind ψ Y a := by
  have key {u : G k n} (hu : u ∈ Uni k n) (a : G k n) : kind ψ Y a ⊆ kind ψ Y (u * a) := fun p ⟨w, hw, eq, gen⟩ =>
    ⟨u * w * u⁻¹, mul_mem (mul_mem hu hw) (inv_mem hu), by rw [mul_assoc, eq]; group, by
      rw [generic_mul (mul_mem hu hw) (inv_mem hu), generic_mul hu hw, mul_right_comm, ← generic_mul hu (inv_mem hu)]
      simpa⟩
  exact subset_antisymm (by simpa using key (inv_mem hu) (u * a)) (key hu a)

theorem good_iff {a : G k n} : Good ψ Y a ↔ ∀ p ∈ kind ψ Y a, p.2 = 1 :=
  ⟨fun h _ ⟨u, hu, eq, gen⟩ => gen ▸ h _ u hu eq, fun h x u hu eq => h (x, _) ⟨u, hu, eq, rfl⟩⟩

theorem isPeriodic_term (hF : IsPeriodic F) (g : G k n) : IsPeriodic (term Y F g) := fun u hu a => by
  simp only [term, mul_assoc, hF u hu]

theorem exists_finset_terms (cont : Continuous Y) (hF : CompactMod (Uni k n) F) (g : G k n) :
    ∃ t : Finset (Cosets (MirabolicSubgroup₄ k n)), (∀ c ∉ t, term Y F g c.out.1 = 0) ∧ ∀ᵐ x ∂cellMeasure k s r, ∀ c ∉ t, F (c.out.1 * Y x * g) = 0 := by
  obtain ⟨C, hC, ae⟩ := exists_compact_cellMeasure k r s
  have fin := finite_cosets (MirabolicSubgroup₄ k n) hF (hC.image (f := fun x => Y x * g) (by fun_prop))
  have : ∀ᵐ x ∂cellMeasure k s r, ∀ c ∉ fin.toFinset, F (c.out.1 * Y x * g) = 0 := ae.mono fun x hx c hc =>
    not_not.1 fun ne => hc (fin.mem_toFinset.2 ⟨Y x * g, ⟨x, hx, rfl⟩, by rwa [← mul_assoc]⟩)
  exact ⟨_, fun c hc => integral_eq_zero_of_ae (this.mono fun x h => h c hc), this⟩

theorem exists_integral_eq_sum (hF : IsCompactWhittaker ψ F) (cont : Continuous Y) (g : G k n) :
    ∃ t : Finset (Cosets (MirabolicSubgroup₄ k n)), (∀ c ∉ t, term Y F g c.out.1 = 0) ∧ ∀ w : G k n → ℂ,
      ∫ x, ∑' c : Cosets (MirabolicSubgroup₄ k n), w c.out.1 * F (c.out.1 * Y x * g) ∂cellMeasure k s r = ∑ c ∈ t, w c.out.1 * term Y F g c.out.1 := by
  obtain ⟨t, zero, ae⟩ := exists_finset_terms cont hF.compact g
  refine ⟨t, zero, fun w => ?_⟩
  have := hF.continuous
  simp only [term, ← integral_const_mul]
  rw [← integral_finsetSum]
  · exact integral_congr_ae (ae.mono fun x h => tsum_eq_sum fun c hc => by rw [h c hc, mul_zero])
  · exact fun c _ => integrable_cellMeasure (by fun_prop)

theorem kind_mul_right (add : ∀ x x', Y (x + x') = Y x * Y x') (a x) : kind ψ Y (a * Y x) = kind ψ Y a := by
  have comm (x') : a * Y x * Y x' = a * Y x' * Y x := by rw [mul_assoc, mul_assoc, ← add, ← add, add_comm]
  simp only [kind, comm, ← mul_assoc, mul_left_inj]

theorem integral_kind_eq_zero (hψ : IsChar p₀ ψ) (hF : IsWhittaker ψ F) (add : ∀ x x', Y (x + x') = Y x * Y x')
    (rat : ∀ η, Y (ofRat η) ∈ global k n ⊓ MirabolicSubgroup₄ k n) (g : G k n) {p : Mat k s r × ℂ} (ne : p.2 ≠ 1)
    (w : Set (Mat k s r × ℂ) → ℂ) (hw : ∀ τ, p ∉ τ → w τ = 0) :
    ∫ x, ∑' c : Cosets (MirabolicSubgroup₄ k n), w (kind ψ Y c.out.1) * F (c.out.1 * Y x * g) ∂cellMeasure k s r = 0 := by
  have per : IsPeriodic fun a => w (kind ψ Y a) * F (a * g) := fun u hu a => by
    simp only [kind_mul hu.2, mul_assoc, hF.isPeriodic hψ u hu]
  have := integral_cell_add (φ := fun x => orbitSum (MirabolicSubgroup₄ k n) (fun a => w (kind ψ Y a) * F (a * g)) (Y x))
    (fun η x => by simp only [add, orbitSum_mul per (rat η)]) p.1
  have twist (a x) : w (kind ψ Y a) * F (a * Y (p.1 + x) * g) = p.2 * (w (kind ψ Y a) * F (a * Y x * g)) := by
    by_cases h : p ∈ kind ψ Y a
    · obtain ⟨u, hu, eq, gen⟩ := h
      rw [add, ← mul_assoc a, eq, mul_assoc u, mul_assoc u, hF u hu, gen, mul_left_comm]
    · simp [hw _ h]
  simp only [orbitSum, kind_mul_right add, twist, tsum_mul_left, integral_const_mul] at this
  exact eq_zero_of_mul_eq_self_left ne this

theorem sum_eq_of_fibres {ι κ : Type} [DecidableEq κ] (t : Finset ι) (τ : ι → κ) (P : κ → Prop) (f f' : ι → ℂ)
    (good : ∀ i, P (τ i) → f' i = f i) (bad : ∀ i, ¬P (τ i) → f' i = 0)
    (zero : ∀ x, ¬P x → ∑ i ∈ t, (if τ i = x then 1 else 0) * f i = 0) : ∑ i ∈ t, f i = ∑ i ∈ t, f' i := by
  have fib := fun f : _ → ℂ => Finset.sum_fiberwise_of_maps_to (s := t) (fun c hc => Finset.mem_image_of_mem τ hc) f
  refine (fib _).symm.trans ((Finset.sum_congr rfl fun x _ => ?_).trans (fib _))
  by_cases h : P x
  · exact Finset.sum_congr rfl fun c hc => (good c (by rwa [(Finset.mem_filter.1 hc).2])).symm
  · rw [Finset.sum_eq_zero (f := f') fun c hc => bad c (by rwa [(Finset.mem_filter.1 hc).2])]
    simpa [Finset.sum_filter] using zero x h

open Classical in
theorem integral_eq_good (hψ : IsChar p₀ ψ) (hF : IsCompactWhittaker ψ F) (cont : Continuous Y) (add : ∀ x x', Y (x + x') = Y x * Y x')
    (rat : ∀ η, Y (ofRat η) ∈ global k n ⊓ MirabolicSubgroup₄ k n) (g : G k n) : ∫ x, orbitSum (MirabolicSubgroup₄ k n) F (Y x * g) ∂cellMeasure k s r =
      orbitSum (MirabolicSubgroup₄ k n) (fun a => if Good ψ Y a then term Y F g a else 0) 1 := by
  obtain ⟨t, zero, sum⟩ := exists_integral_eq_sum hF cont g
  have all := sum fun _ => 1
  simp only [one_mul] at all
  simp only [orbitSum, ← mul_assoc, all, mul_one]
  rw [tsum_eq_sum (s := t) fun c hc => by rw [zero c hc, ite_self]]
  refine sum_eq_of_fibres t (fun c => kind ψ Y c.out.1) (fun τ => ∀ p ∈ τ, p.2 = 1) _ _
    (fun c h => ite_eq_left (good_iff.2 h)) (fun c h => ite_eq_right (mt good_iff.1 h)) fun τ h => ?_
  obtain ⟨p, hp, ne⟩ := not_forall₂.1 h
  rw [← sum fun a => if kind ψ Y a = τ then 1 else 0]
  exact integral_kind_eq_zero hψ hF.whittaker add rat g ne (fun τ' => if τ' = τ then 1 else 0) fun τ' h' => ite_eq_right (by rintro rfl; exact h' hp)

theorem exists_embedding {ι : Type} {H : Subgroup (G k n)} (γ : ι → G k n) (mem : ∀ i, γ i ∈ global k n ⊓ H)
    (inj : ∀ i j, γ j * (γ i)⁻¹ ∈ Uni k n → i = j) :
    ∃ f : ι → Cosets H, f.Injective ∧ ∀ i, ∃ u ∈ global k n ⊓ Uni k n, γ i = u * (f i).out.1 := by
  let a (i) : ↥(global k n ⊓ H) := ⟨γ i, mem i⟩
  let f (i) : Cosets H := ⟦a i⟧
  exact ⟨f, fun i j h => inj i j ((cosets_eq (a := a i) (b := a j)).1 h), fun i => ⟨γ i * (f i).out.1⁻¹,
    ⟨(global k n).mul_mem (mem i).1 (inv_mem (f i).out.2.1), (cosets_eq (b := a i)).1 (f i).out_eq⟩, (inv_mul_cancel_right _ _).symm⟩⟩

variable (e : r + (m + 1) = n)

theorem shear_ofRat_mem (η : Fin m → Fin r → k) : shear e (ofRat η) ∈ global k n ⊓ MirabolicSubgroup₄ k n :=
  ⟨(shear_mem_global e _).2 fun _ _ => ⟨_, rfl⟩, shear_mem_Mir e _⟩

def chain (i : Cosets (MirabolicSubgroup₄ k (m + 1)) × Cosets (⊤ : Subgroup (G k r)) × (Fin m → Fin r → k)) : G k n :=
  block e i.2.1.out.1 0 i.1.out.1 * shear e (ofRat i.2.2)

theorem chain_mem (i) : chain e i ∈ global k n ⊓ MirabolicSubgroup₄ k n :=
  mul_mem ⟨(block_mem_global e _ _ _).2 ⟨i.2.1.out.2.1, fun _ _ => ⟨0, map_zero _⟩, i.1.out.2.1⟩,
    (block_mem_Mir e _ _ _ m.succ_pos).2 ⟨fun _ _ _ => rfl, i.1.out.2.2⟩⟩ (shear_ofRat_mem e _)

theorem out_inj {H : Subgroup (G k n)} {c c' : Cosets H} (h : c'.out.1 * c.out.1⁻¹ ∈ Uni k n) : c = c' := by
  simpa only [Quotient.out_eq] using cosets_eq.2 h

theorem chain_inj (i j) (h : chain e j * (chain e i)⁻¹ ∈ Uni k n) : i = j := by
  obtain ⟨a, b, η⟩ := i
  obtain ⟨a', b', η'⟩ := j
  obtain ⟨x, eq⟩ : ∃ x, chain e (a', b', η') * (chain e (a, b, η))⁻¹ = block e (b'.out.1 * b.out.1⁻¹) x (a'.out.1 * a.out.1⁻¹) := by
    simp only [chain, shear, block_mul, block_inv, mul_one]
    exact ⟨_, rfl⟩
  obtain ⟨h1, rfl, h2⟩ := (block_mem_Uni e _ _ _).1 (eq ▸ h)
  obtain rfl := out_inj h1
  obtain rfl := out_inj h2
  rw [mul_inv_cancel, mul_inv_cancel, block_one, mul_inv_eq_one, chain, chain, mul_right_inj, shear, shear, block_inj] at eq
  rw [ofRat_injective (show ofRat η' = ofRat η from funext₂ fun i j => by simpa [-ofRat_apply] using congrFun₂ eq.2.1 i.castSucc j)]

theorem chain_surj (hψ : IsChar p₀ ψ) {γ : G k n} (hγ : γ ∈ global k n ⊓ MirabolicSubgroup₄ k n) (good : Good ψ (shear e) γ) :
    ∃ i, γ * (chain e i)⁻¹ ∈ Uni k n := by
  obtain ⟨u, hu, h, x, g, eq⟩ := exists_block_of_good hψ e hγ good
  have mem : block e h x g ∈ global k n ⊓ MirabolicSubgroup₄ k n := eq ▸ mul_mem ⟨hu.1, Uni_le_Mir hu.2⟩ hγ
  obtain ⟨hh, -, hg⟩ := (block_mem_global e _ _ _).1 mem.1
  have mir := ((block_mem_Mir e _ _ _ m.succ_pos).1 mem.2).2
  obtain ⟨z, hz⟩ : ∃ z, (block e h 0 g)⁻¹ * block e h x g = block e 1 z 1 := by
    simp only [block_inv, block_mul, inv_mul_cancel]
    exact ⟨_, rfl⟩
  replace mem : block e 1 z 1 ∈ global k n ⊓ MirabolicSubgroup₄ k n := hz ▸ mul_mem (inv_mem ⟨(block_mem_global e _ _ _).2
    ⟨hh, fun _ _ => ⟨0, map_zero _⟩, hg⟩, (block_mem_Mir e _ _ _ m.succ_pos).2 ⟨fun _ _ _ => rfl, mir⟩⟩) mem
  choose η hη using ((block_mem_global e _ _ _).1 mem.1).2.1
  have sh : block e 1 z 1 = shear e (ofRat fun i => η i.castSucc) := congrArg (block e 1 · 1) (Matrix.ext fun i j => by
    induction i using Fin.lastCases <;> simp [((block_mem_Mir e _ _ _ m.succ_pos).1 mem.2).1 (Fin.last m) j rfl, hη])
  let a : Cosets (MirabolicSubgroup₄ k (m + 1)) := ⟦⟨g, hg, mir⟩⟧
  let b : Cosets (⊤ : Subgroup (G k r)) := ⟦⟨h, hh, trivial⟩⟧
  refine ⟨(a, b, fun i => η i.castSucc), (Subgroup.mul_mem_cancel_left _ hu.2).1 ?_⟩
  rw [← mul_assoc, eq, inv_mul_eq_iff_eq_mul.1 hz, sh, chain, _root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel_right,
    block_inv, block_mul, block_mem_Uni]
  exact ⟨cosets_eq.1 b.out_eq, by simp, cosets_eq.1 a.out_eq⟩

theorem norm_sharp_le_card {Z : Set (G k n)} (hZ : IsClosed Z) (inv : ∀ u ∈ Uni k n, ∀ g ∈ Z, u * g ∈ Z) {A B : ℝ}
    (count : ∀ g, ∃ s : Finset (Cosets (MirabolicSubgroup₄ k n)), s.card ≤ B ∧ ∀ c : Cosets (MirabolicSubgroup₄ k n), c.out.1 * g ∈ Z → c ∈ s)
    (sub : Function.support F ⊆ Z) (le : ∀ g, ‖F g‖ ≤ A) (g : G k n) : ‖sharp e F g‖ ≤ A * (B * (volume (cell k m r)).toReal) := by
  classical
  have hA := (norm_nonneg _).trans (le 1)
  have hB := (Nat.cast_nonneg _).trans (count 1).choose_spec.1
  have := countable_field k
  let Φ := Z.indicator fun _ => ENNReal.ofReal A
  have meas : Measurable Φ := measurable_const.indicator hZ.measurableSet
  have per : IsPeriodic Φ := fun u hu g => if_congr ⟨fun h => by simpa using inv _ (inv_mem hu.2) _ h, inv u hu.2 g⟩ rfl rfl
  let a : Cosets (MirabolicSubgroup₄ k (m + 1)) := ⟦1⟧
  obtain ⟨g, rfl⟩ := mul_left_surjective (block e 1 0 a.out.1) g
  rw [sharp_block_mul_eq_tsum e a.out.2.2 (absDet_of_mem_global a.out.2.1), ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm]
  calc _ ≤ ∑' c : Cosets (⊤ : Subgroup (G k r)), ∫⁻ y, Φ (block e c.out.1 0 a.out.1 * shear e y * g) :=
        enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun c => (enorm_integral_le_lintegral_enorm _).trans
          (lintegral_mono fun y => Set.le_indicator_apply (fun _ => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (le _))
            fun h => by simp [not_not.1 (mt (@sub _) h)]))
    _ = ∫⁻ y in cell k m r, ∑' i, Φ (chain e (a, i) * (shear e y * g)) := by
        have meas' (b : G k n) : Measurable fun y => Φ (b * (shear e y * g)) := meas.comp (Continuous.measurable (by fun_prop))
        rw [lintegral_tsum fun i => (meas' _).aemeasurable, ENNReal.tsum_prod']
        refine tsum_congr fun c => ?_
        rw [lintegral_eq_tsum_cell]
        simp only [chain, shear_add, mul_assoc]
    _ ≤ ∫⁻ _ in cell k m r, .ofReal B * .ofReal A := lintegral_mono fun y => by
        obtain ⟨s, card, mem⟩ := count (shear e y * g)
        obtain ⟨f, inj, hf⟩ := exists_embedding (chain (k := k) e) (chain_mem e) (chain_inj e)
        choose u hu eq using hf
        simp only [eq, mul_assoc, per _ (hu _)]
        refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun i => f (a, i)) (inj.comp (Prod.mk_right_injective a))
          fun c => Φ (c.out.1 * (shear e y * g))).trans ?_
        rw [tsum_eq_sum (s := s) fun c hc => Set.indicator_of_notMem (mt (mem c) hc) _]
        refine (Finset.sum_le_card_nsmul _ _ (.ofReal A) fun c _ => Set.indicator_le_self Z _ _).trans ?_
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast]
        gcongr
    _ = _ := by
        rw [setLIntegral_const, ENNReal.ofReal_mul hA, ENNReal.ofReal_mul hB, ENNReal.ofReal_toReal volume_cell_ne_top]
        ring

variable (k) in
theorem exists_closed_sharp : ∃ C ≥ (0 : ℝ), ∀ y ≥ 0, ∃ Z, IsClosed Z ∧ supp k n y ⊆ Z ∧ ∀ (F : G k n → ℂ) (A : ℝ),
    Function.support F ⊆ Z → (∀ g, ‖F g‖ ≤ A) → ∀ g, ‖sharp e F g‖ ≤ A * Real.exp (C * (y + 1)) := by
  obtain ⟨C, hC, h⟩ := exists_closed_count k n
  refine ⟨C + (volume (cell k m r)).toReal, by positivity, fun y hy => ?_⟩
  obtain ⟨Z, hZ, sub, inv, count⟩ := h y hy
  refine ⟨Z, hZ, sub, fun F A sub le g => (norm_sharp_le_card e hZ inv (count _) sub le g).trans ?_⟩
  have hA := (norm_nonneg _).trans (le 1)
  rw [add_mul C, Real.exp_add]
  gcongr
  nlinarith [Real.add_one_le_exp ((volume (cell k m r)).toReal * (y + 1)), (volume (cell k m r)).toReal_nonneg]

end Sharp
open Sharp

theorem norm_le_of_forall_mem_Rad (hψ : IsChar p₀ ψ) (hF : IsCompactWhittaker ψ F) (hr : 0 < r) (hn : r < n) {g : G k n} {w : ℂ} {ε : ℝ}
    (h : ∀ u ∈ radical k n r, ‖orbitSum (MirabolicSubgroup₄ k n) F (u * g) - w‖ ≤ ε) : ‖w‖ ≤ ε := by
  obtain ⟨m, e⟩ : ∃ m, r + (m + 1) = n := ⟨n - r - 1, by omega⟩
  have cont : Continuous (upper (k := k) e) := continuous_transp.comp (continuous_block e continuous_const continuous_id continuous_const)
  have zero := integral_eq_good hψ hF cont (fun x x' => by simp [upper, ← transp_mul, block_mul, add_comm])
    (fun η => ⟨transp_mem_global ((block_mem_global e _ _ _).2 ⟨one_mem _, fun i j => ⟨_, rfl⟩, one_mem _⟩),
      Uni_le_Mir (Rad_le_Uni (upper_mem e _))⟩) g
  replace zero := zero.trans ((tsum_congr fun c => ite_eq_right (not_good_upper hψ e hr (mul_mem c.out.2 (one_mem _)))).trans tsum_zero)
  have := norm_integral_le_of_norm_le_const (μ := cellMeasure k (m + 1) r) (.of_forall fun x => h _ (upper_mem e x))
  have cW := continuous_orbitSum (MirabolicSubgroup₄ k n) hF.compact hF.continuous
  rw [integral_sub (integrable_cellMeasure (by fun_prop)) (integrable_const _), zero] at this
  simpa using this

theorem integral_orbitSum_shear (hψ : IsChar p₀ ψ) (e : r + (m + 1) = n) : ∃ c : ℝ, 0 < c ∧ ∀ F : G k n → ℂ, IsCompactWhittaker ψ F →
    ∀ h x g, ∫ y, orbitSum (MirabolicSubgroup₄ k n) F (shear e y * block e h x g) ∂cellMeasure k m r =
      c * orbitSum (MirabolicSubgroup₄ k (m + 1)) (fun g => sharp e F (frame e h (x (Fin.last m)) g)) g := by
  refine ⟨(volume (cell k m r))⁻¹.toReal, ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 volume_cell_ne_top)
    (ENNReal.inv_ne_top.2 volume_cell_ne_zero), fun F hF h x g => ?_⟩
  classical
  have per := isPeriodic_term (Y := shear e) (hF.whittaker.isPeriodic hψ) (block e h x g)
  have good (i) : Good ψ (shear e) (chain e i) := by rw [chain, shear.eq_1, block_mul]; exact good_block e _ _ _
  have sum : Summable fun i => term (shear e) F (block e h x g) (chain e i) := by
    obtain ⟨t, zero, -⟩ := exists_finset_terms (continuous_shear e) hF.compact (block e h x g)
    obtain ⟨f, inj, hf⟩ := exists_embedding (chain (k := k) e) (chain_mem e) (chain_inj e)
    choose u hu eq using hf
    refine (Summable.comp_injective (summable_of_ne_finset_zero zero) inj).congr fun i => ?_
    rw [eq, per _ (hu i), Function.comp_apply]
  rw [integral_eq_good hψ hF (continuous_shear e) (shear_add e) (shear_ofRat_mem e),
    orbitSum_eq_tsum (F := fun a => if Good ψ (shear e) a then term (shear e) F (block e h x g) a else 0)
      (fun u hu a => if_congr (by rw [good_iff, good_iff, kind_mul hu.2]) (per u hu a) rfl)
      (chain e) (chain_mem e) (chain_inj e)
      fun a ha ne => chain_surj e hψ ha (by simpa using (ite_ne_right_iff.1 ne).1)]
  simp only [mul_one, good, ite_true]
  rw [sum.tsum_prod, orbitSum, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  rw [(sum.prod_factor a).tsum_prod, ← sharp_mirabolic_mul_block e a.out.2.2, sharp_block_mul_eq_tsum e a.out.2.2 (absDet_of_mem_global a.out.2.1),
    ← tsum_mul_left]
  refine tsum_congr fun c => ?_
  have int : Integrable fun y => F (block e c.out.1 0 a.out.1 * shear e y * block e h x g) := by
    obtain ⟨s, Y, hY, zero⟩ := exists_finite_shear e hF.compact (isCompact_singleton (x := block e 1 0 a.out.1 * block e h x g))
    refine (hF.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport (.intro
      (hY.image (f := fun y i j => ∑ l, (a.out.1⁻¹ : G k _) i.castSucc l.castSucc * y l j) (by fun_prop)) fun y hy => ?_)
    have eq := mul_shear e a.out.2.2 y
    generalize (fun (i : Fin m) j => ∑ l : Fin m, a.out.1 i.castSucc l.castSucc * y l j) = y' at eq
    have := (zero _ rfl).1 c.out.1 y' fun mem => hy ⟨y', mem, by
      have back := mul_shear e (inv_mem a.out.2.2) y'
      rw [show block e 1 0 a.out.1⁻¹ = (block e 1 0 a.out.1)⁻¹ by simp [block_inv], eq_mul_inv_iff_mul_eq, mul_assoc, ← eq,
        inv_mul_cancel_left, shear, shear, block_inj] at back
      exact funext₂ fun i j => by simpa only [of_apply, Fin.snoc_castSucc] using (congrFun₂ back.2.1 i.castSucc j).symm⟩
    rwa [← mul_assoc, mul_assoc _ (shear e y'), ← eq, ← mul_assoc, block_mul, mul_one, one_mul, Matrix.zero_mul, Matrix.mul_zero, add_zero] at this
  rw [integral_eq_tsum_cell int, ← tsum_mul_left]
  simp only [term, integral_cellMeasure, chain, shear_add, mul_assoc]

variable (e : r + (m + 1) = n)

variable (k) in
theorem tame_sharp : ∃ C ≥ (0 : ℝ), ∀ y ≥ 0, ∀ (F : G k n → ℂ) (d : ℕ) (A : ℝ), IsSmooth F →
    Function.support F ⊆ supp k n y → Tame d A F → Tame d (A * Real.exp (C * (y + 1))) (sharp e F) := by
  obtain ⟨C, hC, h⟩ := exists_closed_sharp k e
  refine ⟨C, hC, fun y hy F d A sm sub tame L hL => ?_⟩
  obtain ⟨Z, hZ, sub', h⟩ := h y hy
  rw [(isSmooth_sharp e sm (Sharp.compactMod_of_supp sub)).2]
  exact h _ A (support_derivs_subset hZ (sub.trans sub') L) (tame L hL)

end AutomorphicGLn.Family
