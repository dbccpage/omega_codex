import Gln.GaussianModel.AbcAndZeta.Foundations.Sections.RiemannRoch
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.Reduction

open Finset Filter Topology MetricLattice CompleteMetricLattice ValuedModule RankModule ParabolicBundle
open RealFiltration (indicator lovasz)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

namespace LineFamily

def stair {L S : Type*} [SemilatticeInf L] [OrderTop L] [Bot S] (C : ℝ → S → L) (Y : ℝ → S) (t σ b : ℝ) (N : ℕ) : L :=
  C t ⊥ ⊓ (range N).inf fun i => C (t + (i + 1) * σ) (Y (b - (i + 1) * σ))

variable {K ι : Type} [Field K] {M : RankModule K} [Fintype ι] {s : OnePoint K} {z : M.Filtration} {R e m : ℕ}

def jetsIn (s : OnePoint K) (e m : ℕ) (Y : M.Sub Unit) : M.Sub (Fin e) :=
  (Sub.box fun j : Fin e => if j < m then Y else ⊤).comap (jetMatrix s e e)

theorem hasIntegerJumps_indicator {L : Type*} [CompleteMetricLattice L] (Y : L) : (indicator Y).HasIntegerJumps 1 := by
  refine ⟨fun a => ?_, ?_⟩
  · simp only [RealFiltration.step_indicator]
    norm_cast
    simp [Int.ceil_le]
  · constructor <;> intro a <;>
      simp only [RealFiltration.step_indicator, RealFiltration.step_translate, RealFiltration.step_zero, Nat.cast_one] <;>
      split_ifs <;> first | exact le_top | exact bot_le | linarith

theorem step_smul_indicator (Y : M.Sub Unit) (m j : ℕ) :
    ((m : ℝ≥0) • indicator Y).step (m - j) = if j < m then Y else ⊤ := by
  obtain rfl | pos := m.eq_zero_or_pos
  · simp [EuclideanCone.zero_smul, RealFiltration.step_zero]
  have pos' : (0 : ℝ) < m := by positivity
  rw [RealFiltration.step_smul (by positivity), RealFiltration.step_indicator]
  by_cases h : j < m <;> simp [div_le_iff₀ pos', h, not_lt.1]

theorem jetsIn_eq (Y : M.Sub Unit) : jetsIn s e m Y = parabolicSectionsAt s ((m : ℝ≥0) • indicator Y) m e := by
  simp only [parabolicSectionsAt, step_smul_indicator, jetsIn]

variable [Infinite K] {x y : Subbundle M}

def lag (s : OnePoint K) (z : M.Filtration) (x : Subbundle M) : ℝ :=
  ⟪indicator (Subbundle.fibre s x), z⟫ - BundleFiltration.localDegree s z (indicator x)

def values (s : OnePoint K) (z : M.Filtration) (x : Subbundle M) (a : ℝ) : M.Sub Unit :=
  sectionValues (x.sections ⊓ parabolicSectionsAt s z a) s

theorem values_le (a : ℝ) : values s z x a ≤ Subbundle.fibre s x ⊓ z.step a := iSup_le fun e =>
  le_inf ((Sub.map_mono _ inf_le_left).trans (x.map_evalMatrix_sections_le s e))
    ((Sub.map_mono _ inf_le_right).trans map_evalMatrix_parabolicSectionsAt_le_step)

theorem values_mono {z' : M.Filtration} {a a' : ℝ} (le : x ≤ y) (h : ∀ j : ℕ, z.step (a - j) ≤ z'.step (a' - j)) :
    values s z x a ≤ values s z' y a' := iSup_mono fun e =>
  Sub.map_mono _ (inf_le_inf ((Subbundle.gc_span_sections e).monotone_u le) (parabolicSectionsAt_mono h))

theorem sum_val_fibre_sub_values_le_lag (hz : z.HasIntegerJumps R) (hx : x ∈ Subbundle.finiteDegree M) (b : ℝ) (m : ℕ) :
    ∑ j ∈ range m, (val (Subbundle.fibre s x ⊓ z.step (b - j)) - val (values s z x (b - j))) ≤ lag s z x := by
  obtain ⟨R', k, large, eq, room⟩ : ∃ R' k : ℕ, R ≤ R' ∧ ⌈b⌉ = R' - k ∧ k + m ≤ 2 * R' :=
    ⟨R + m + ⌈b⌉.natAbs, (R + m + ⌈b⌉.natAbs - ⌈b⌉).toNat, by omega⟩
  have same (j : ℕ) : z.step (b - j) = z.step (R' - (k + j : ℕ)) := by
    rw [← hz.step_ceil, Int.ceil_sub_natCast, eq]
    simp [sub_sub]
  have nonneg (a) : 0 ≤ val (Subbundle.fibre s x ⊓ z.step a) - val (values s z x a) := sub_nonneg.2 (val_mono (values_le a))
  rw [lag, localDegree_indicator (hz.mono large) hx, RealFiltration.inner_indicator_eq_lovasz_val_inf,
    (hz.mono large).lovasz_eq_sum (by simp [val_eq_dim, dim_bot]), inf_top_eq, MetricLatticeHom.val_map, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 room) fun _ _ _ => nonneg _)
  rw [sum_range_add]
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => nonneg _) (sum_le_sum fun j _ => ?_)
  rw [same]
  exact sub_le_sub_left (val_mono (values_mono le_rfl fun i => by simpa [sub_sub, add_assoc] using (same (j + i)).ge)) _

theorem sectionWeightDefect_nonneg (hz : z.HasIntegerJumps R) (hx : x ∈ Subbundle.finiteDegree M) : 0 ≤ lag s z x := by
  simpa using sum_val_fibre_sub_values_le_lag hz hx 0 0

theorem relVal_sections_le {a : ℝ} (top : z.step (a - m) = ⊤) (e : ℕ) :
    relVal (y.sections e) (parabolicSectionsAt s z a e) ≤ ∑ j ∈ range m, (val y - val (values s z y (a - j))) := by
  induction m generalizing a e with
  | zero => simp [relVal, parabolicSectionsAt_eq_top_of_step_eq_top (by simpa using top : z.step a = ⊤)]
  | succ m ih =>
    obtain ⟨t, ne⟩ := exists_ne s
    have mono : Monotone fun e => relVal (y.sections e) (parabolicSectionsAt s z a e) := monotone_nat_of_le_succ fun e => by
      have h1 := (y.isSaturatedAt_sections t).dim_map_evalMatrix (e + 1)
      have h2 := ((y.isSaturatedAt_sections t).inf (isSaturatedAt_parabolicSectionsAt (z := z) (a := a) ne.symm)).dim_map_evalMatrix (e + 1)
      have h3 := val_mono (Sub.map_mono (evalMatrix t (e + 1)) (inf_le_left (a := y.sections _) (b := parabolicSectionsAt s z a _)))
      rw [Nat.add_sub_cancel] at h1 h2
      simp only [relVal, val_eq_dim, Pi.inf_apply] at h2 h3 ⊢
      linarith
    rw [sum_range_succ']
    refine ge_of_tendsto (((tendsto_dim_map_inf (.of_forall y.isSaturatedAt_sections) _).const_sub _).const_add _)
      ((eventually_ge_atTop e).mono fun k le => (mono (le.trans k.le_succ)).trans ?_)
    have h0 := ih (a := a - 1) (by simpa [sub_sub, add_comm] using top) k
    have h1 := (y.isSaturatedAt_sections s).dim_map_evalMatrix (k + 1)
    have h2 := (y.isSaturatedAt_sections s).dim_inf_parabolicSectionsAt_succ (z := z) a k
    have h3 := val_mono (y.span_sections_le (k + 1))
    rw [Nat.add_sub_cancel, y.dim_map_evalMatrix_sections] at h1
    simp only [relVal, val_eq_dim, Nat.cast_zero, sub_zero, Nat.cast_succ, sub_sub, add_comm (1 : ℝ)] at h0 ⊢
    linarith

theorem relVal_stair_le (hz : z.HasIntegerJumps R) (hx : x ∈ Subbundle.finiteDegree M) (le : x ≤ y) {t σ v : ℝ} (ht : 0 ≤ t)
    (hσ : 0 ≤ σ) (hv : val y ≤ v) (b : ℝ) (N : ℕ) :
    relVal (y.sections e) (stair (fun τ => jetsIn s e ⌊τ⌋₊) z.step t σ b N) ≤
      (t + 1) * v + (σ + 1) * ∑ i ∈ range N, (v - val (Subbundle.fibre s x ⊓ z.step (b - i * σ))) + lag s z x := by
  obtain ⟨z', hz'⟩ : ∃ z' : M.Filtration, ∀ a, z'.step a = if a ≤ b - ⌈σ⌉₊ * N then ⊤ else if a ≤ b then z.step a else ⊥ :=
    ⟨z ⊓ .const b ⊔ .const (b - ⌈σ⌉₊ * N), fun a => by
      split_ifs <;> simp [RealFiltration.step_sup, RealFiltration.step_inf, RealFiltration.step_const, *]⟩
  have t1 := Nat.le_ceil t
  have σ1 := Nat.le_ceil σ
  have inside : parabolicSectionsAt s z' (b + ⌈t⌉₊) e ≤ stair (fun τ => jetsIn s e ⌊τ⌋₊) z.step t σ b N := by
    refine le_inf ?_ (Finset.le_inf fun i hi => ?_) <;> refine Sub.comap_mono _ (Sub.box_mono fun j => ?_) <;>
      split_ifs with h <;> try exact le_top
    all_goals replace h := Nat.lt_of_lt_floor h
    · have : (0 : ℝ) ≤ ⌈σ⌉₊ * N := by positivity
      rw [hz', if_neg (by linarith), if_neg (by linarith)]
    · have : ((i + 1) * σ : ℝ) ≤ N * ⌈σ⌉₊ := by gcongr; exact_mod_cast mem_range.1 hi
      rw [hz', if_neg (by linarith)]
      split_ifs
      exacts [z.antitone_step (by linarith), bot_le]
  refine (relVal_mono le_rfl inside).trans ((relVal_sections_le (m := ⌈t⌉₊ + ⌈σ⌉₊ * N) (by simp [hz']) e).trans ?_)
  have v0 := (val_nonneg y).trans hv
  have nonneg (a) : 0 ≤ v - val (Subbundle.fibre s x ⊓ z.step a) :=
    sub_nonneg.2 ((val_mono inf_le_left).trans ((MetricLatticeHom.val_map ..).trans_le ((val_mono le).trans hv)))
  rw [sum_range_add, add_assoc]
  refine add_le_add ((sum_le_card_nsmul _ _ v fun j _ => (sub_le_self _ (val_nonneg _)).trans hv).trans ?_) ?_
  · grw [card_range, nsmul_eq_mul, (Nat.ceil_lt_add_one ht).le]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hσ).le (sum_nonneg fun _ _ => nonneg _))
    (sum_val_fibre_sub_values_le_lag hz hx b (⌈σ⌉₊ * N)))
  rw [← sum_range_mul_div, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h1 := val_mono (values_mono (s := s) (z := z) (z' := z') (a := b - j) (a' := b - j) le fun i => by
    rw [hz', if_pos (c := b - j - i ≤ b) (by linarith [j.cast_nonneg (α := ℝ), i.cast_nonneg (α := ℝ)])]
    split_ifs <;> simp)
  have h2 := val_mono (inf_le_inf_left (Subbundle.fibre s x) (z.antitone_step (sub_le_sub_left
    (show ((j / ⌈σ⌉₊ : ℕ) * σ : ℝ) ≤ j from (mul_le_mul_of_nonneg_left σ1 (Nat.cast_nonneg _)).trans (mod_cast j.div_mul_le_self _)) b)))
  rw [Nat.cast_add, ← sub_sub, add_sub_cancel_right]
  linarith

theorem le_val_inf (hx : x ∈ Subbundle.finiteDegree M) (C : ι → M.Sub (Fin e)) :
    e * val x - (x.quotientDegree + ∑ i, relVal (x.sections e) (C i)) ≤ val (x.sections e ⊓ univ.inf C) := by
  have h1 : e * val x - val (x.sections e) ≤ x.quotientDegree := le_ciSup hx e
  have h2 := relVal_finset_inf_le_sum univ (x.sections e) C
  rw [relVal] at h2
  linarith

theorem exists_hull (ν : ι ↪ OnePoint K) (Y : ι → M.Sub Unit) (x : Subbundle M) {e' : ℕ} (le : e ≤ e') (pos : 0 < e')
    (many : 0 < Fintype.card ι * m) {v d : ℝ} (v0 : 0 ≤ v) (hY : ∀ i, val (Y i) ≤ v)
    (hd : e' * val x - d ≤ val (x.sections e' ⊓ univ.inf fun i => jetsIn (ν i) e' m (Y i))) :
    ∃ y, x ≤ y ∧ (univ.inf fun i => jetsIn (ν i) e m (Y i)) ≤ y.sections e ∧
      val y ≤ v + e' / (Fintype.card ι * m) + d / e' := by
  have jumps (i) : (indicator (Y i)).HasIntegerJumps 1 := hasIntegerJumps_indicator _
  let D : ParabolicStructure M ι := ⟨ν, fun i => (m : ℝ≥0) • indicator (Y i), fun _ => m, fun i => by simpa using (jumps i).natCast_smul m⟩
  have eq (e) : (univ.inf fun i => jetsIn (ν i) e m (Y i)) = D.sections e := by
    simp only [jetsIn_eq, inf_univ_eq_iInf]; rfl
  rw [eq] at hd ⊢
  refine ⟨x ⊔ .span (D.sections e'), le_sup_left,
    (Subbundle.gc_span_sections e).le_u (le_sup_of_le_right (D.monotone_span_sections le)), ?_⟩
  have h1 : val x - val (x ⊓ .span (D.sections e')) ≤ d / e' := by
    have := hd.trans (Subbundle.dim_le_mul_val_span.trans (mul_le_mul_of_nonneg_left (val_mono
      (le_inf ((Subbundle.gc_span_sections e').l_le inf_le_left) (Subbundle.span_mono inf_le_right))) e'.cast_nonneg))
    rw [le_div_iff₀ (by positivity)]
    linarith
  have total : dim (D.sections (Fintype.card ι * m)) ≤ Fintype.card ι * m * v := by
    rw [D.sections_eq_comap (m := fun _ => m) fun i => (step_smul_indicator _ m m).trans (by simp),
      dim_comap_jointJetMatrix _ (by simp), dim_box]
    simpa [D, step_smul_indicator, val_eq_dim] using sum_le_sum (s := univ) fun (c : Σ _ : ι, Fin m) _ => hY c.1
  have one : val (Subbundle.span (D.sections e')) ≤ 1 := (val_le_mass _).trans Subbundle.mass_eq_one.le
  have lower (E : ℕ) : E * val (Subbundle.span (D.sections e')) ≤ dim (D.sections E) + e' := by
    obtain le | le := le_total E e'
    · exact le_add_of_nonneg_of_le (val_nonneg (D.sections E)) ((mul_le_of_le_one_right E.cast_nonneg one).trans (Nat.cast_le.2 le))
    induction E, le using Nat.le_induction with
    | base => exact le_add_of_nonneg_of_le (val_nonneg (D.sections e')) (mul_le_of_le_one_right e'.cast_nonneg one)
    | succ E le ih =>
      have := (val_mono (D.monotone_span_sections (le.trans E.le_succ))).trans_eq (D.val_span_sections (E + 1))
      rw [Nat.add_sub_cancel] at this
      rw [Nat.cast_succ]
      linarith
  have h2 : val (Subbundle.span (D.sections e')) - v ≤ e' / (Fintype.card ι * m) := by
    rw [le_div_iff₀ (mod_cast many)]
    linarith [Nat.cast_mul (α := ℝ) _ _ ▸ lower (Fintype.card ι * m)]
  linarith [ValuedLattice.val_sup_add_val_inf x (.span (D.sections e'))]

theorem val_app_inf_le {O k : Type} [CommRing O] [Algebra O K] [Field k] [Infinite k] {σ : O →+* k} {N : RankModule k}
    (r : M.Reduction σ N) (le : x ≤ y) {H : M.Sub (Fin e)} (hH : H ≤ y.sections e) (A : M.Sub Unit) :
    val (r.app H ⊓ r.app (A.pow (Fin e))) ≤
      e * (val y - val x + val (r.subbundleHom x ⊓ r.subbundleHom (Subbundle.const M A))) := by
  refine Subbundle.dim_le_mul_val_span.trans (mul_le_mul_of_nonneg_left ((val_mono (le_inf
    ((Subbundle.gc_span_sections e).l_le (inf_le_of_left_le ((r.isLax.monotone hH).trans (r.app_le_sections y e))))
    ((Subbundle.gc_span_sections e).l_le (inf_le_of_right_le
      (Subbundle.sections_const (e := e) A ▸ r.app_le_sections (Subbundle.const M A) e))))).trans ?_) e.cast_nonneg)
  have := relVal_mono (a := r.subbundleHom x) (a' := r.subbundleHom y) (r.subbundleHom.mono le) (le_refl (r.subbundleHom (Subbundle.const M A)))
  simp only [relVal, MetricLatticeHom.val_map] at this
  linarith

theorem localDegree_le_add (hz : z.HasIntegerJumps R) (hx : x ∈ Subbundle.finiteDegree M) (s t : OnePoint K) :
    BundleFiltration.localDegree s z (indicator x) ≤ x.quotientDegree + ⟪indicator (Subbundle.fibre t x), z⟫ := by
  let D : ParabolicStructure M Unit := ⟨.punit s, fun _ => z, fun _ => R, fun _ => hz⟩
  have eq : z.map (Subbundle.const M) = D.harderNarasimhanFiltration := by
    refine EuclideanCone.eq_of_norm_sq_add_norm_sq_le_two_mul_inner ?_
    have h1 := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) D.norm_harderNarasimhanFiltration_le 2
    have h2 := D.isGradientOn_harderNarasimhanFiltration.le_inner _ (BundleFiltration.HasFiniteDegreeSteps.const hz.isFinite)
    have h3 : _ ≤ BundleFiltration.localDegree s z (z.map (Subbundle.const M)) := (one_mul _).ge.trans ((localPairing s).inner_le ..)
    rw [ParabolicStructure.degree, BundleFiltration.degree_const, sub_zero] at h2
    rw [Fintype.sum_unique] at h1 h2
    replace h3 := h3.trans h2
    rw [EuclideanCone.inner_self] at h3
    rw [RealFiltration.norm_map] at h3 ⊢
    change _ ≤ ‖z‖ ^ 2 at h1
    linarith [EuclideanCone.inner_comm D.harderNarasimhanFiltration (z.map (Subbundle.const M))]
  have := (D.degree_indicator_le_inner hx).trans ((RealFiltration.isNormPreservingContraction_map (Subbundle.fibre t)).inner_le_inner_map ..)
  rwa [D.degree_indicator, ← eq, Fintype.sum_unique, RealFiltration.map_indicator, sub_le_iff_le_add',
    show (z.map (Subbundle.const M)).map (Subbundle.fibre t) = z from RealFiltration.ext fun a => Subbundle.fibre_const _] at this

end LineFamily

end FontaineMazurTheory.Transfer
