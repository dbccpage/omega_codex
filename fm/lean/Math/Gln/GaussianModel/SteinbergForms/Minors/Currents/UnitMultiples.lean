import Gln.GaussianModel.SteinbergForms.Minors.Currents.LocalClasses

noncomputable section
namespace SteinbergForms.Minors
open SteinbergRankThree.Half SteinbergRankThree.Picard Finset Filter Topology
open SteinbergRankThree.Bundles (IsUnitFn lg ell_rpow_strictMono)
open ExteriorAlgebra (algebraMapInv)
open scoped NNReal MatrixGroups

variable [Datum] {ι P : Type} [Fintype ι] [Leaf P] {M : Mesh (ι × Fin 2) (Fin (m + 1))} {k : ℕ}

structure Trop (ρ : P → ℝ≥0) : Prop where
  pos (z) : 0 < ρ z
  ratio (R) : Ratio R ρ

variable (P) in
def ratioLogs (R : ℕ) : Set (region P R → ℝ) := {f | ∃ F : P → ℝ, Ratio R (ℓ ^ F ·) ∧ (F ·.1) = f}

theorem Trop.of_isLogPiecewiseLinear {ρ : P → ℝ≥0} (h : ∀ R, IsLogPiecewiseLinear (ratioLogs P R) (ρ ·.1)) : Trop ρ := by
  refine ⟨fun z => (pow_unbounded_of_one_lt (height z) one_lt_ell).elim fun R l => (h R).1 ⟨z, mem_region_iff_height.2 l.le⟩, fun R => ?_⟩
  suffices ∀ {f}, IsPiecewiseLinear₃ (ratioLogs P R) f → f ∈ ratioLogs P R from
    let ⟨F, r, e⟩ := this (h R).2; r.congr fun z s => by rw [congrFun e ⟨z, s⟩, rpow_lb ((h R).1 _)]
  intro f h
  induction h with
  | one => exact ⟨_, .of_isTrop .one R, rfl⟩
  | of_mem h => exact h
  | smul c _ h =>
    obtain ⟨F, r, rfl⟩ := h
    refine ⟨(c * F ·), (le_total 0 c).elim (fun p => (r.rpow p).congr ?_) fun p => ((r.inv fun _ => NNReal.rpow_pos ell_pos).rpow (neg_nonneg.2 p)).congr ?_, rfl⟩ <;>
      simp [← NNReal.rpow_neg, ← NNReal.rpow_mul, mul_comm]
  | add _ _ h k => obtain ⟨⟨F, r, rfl⟩, G, s, rfl⟩ := And.intro h k; exact ⟨F + G, (r.mul s).congr (by simp [NNReal.rpow_add ell_pos.ne']), rfl⟩
  | sup _ _ h k => obtain ⟨⟨F, r, rfl⟩, G, s, rfl⟩ := And.intro h k; exact ⟨F ⊔ G, (r.sup s).congr fun _ _ => ell_rpow_strictMono.monotone.map_max.symm, rfl⟩

theorem tame_of_isFn {y : P → Hs m} (h : IsFn ⊥ y) (R) : Tame (ratioLogs P R) (y ·.1) := by
  refine ⟨(h.exists_mapsTo R).elim fun _ k => ⟨_, fun z => mem_region_iff_height.1 (k z.2)⟩, fun a => ?_⟩
  obtain rfl | n := eq_or_ne a 0
  exacts [by simpa [lg] using IsPiecewiseLinear₃.zero, .of_mem ⟨_, .of_isTrop (.lg (isUnitFn_form h n)) R, rfl⟩]

theorem trop_size {y : P → Hs m} (h : IsFn ⊥ y) {a} (n : a ≠ 0) : Trop fun z => size (y z) a := .of_isLogPiecewiseLinear fun R => (tame_of_isFn h R).size n

abbrev Mesh.faces (M : Mesh (ι × Fin 2) (Fin (m + 1))) (x : Fin k → M.V) := ⋃ i, (M.pt (x i)).face

theorem exists_monomial (x : Fin (k + 1) → M.V) {Z} (h : IsTile Z) :
    ∃ t ∈ verticalIdeal ι, (fun g _ p => (sweep (M.faces x) Z).indicator 1 g * M.monomial x p, t) ∈ families M (k + 1) := by
  classical
  choose t v l using fun i => exists_hat (x i) h.1
  have e (g) : g ∈ sweep (M.faces x) Z ↔ ∀ i, g ∈ sweep (M.pt (x i)).face Z := by
    refine ⟨fun ⟨γ, f, z⟩ i => ⟨γ, fixes_anti (Set.subset_iUnion (fun i => (M.pt (x i)).face) i) f, z⟩, fun s => ?_⟩
    choose γ f z using s
    exact ⟨γ 0, mem_faceStabiliser.2 fun j k s => (Set.mem_iUnion.1 s).elim fun i => h.eq (f i) (f 0) (z i) (z 0) ▸ mem_faceStabiliser.1 (f i) j k, z 0⟩
  refine ⟨∏ i, t i, Ideal.prod_mem _ (mem_univ 0) (v 0), fun o => (eventually_all.2 (l · o)).mono fun g l => ?_⟩
  convert! prod_mem_pow (s := univ) fun i _ => Submodule.subset_span (R := ℝ) (l i) using 1
  · simp [Germ.deg]
  · ext <;> simp only [Prod.fst_prod, Prod.snd_prod, map_prod, Finset.prod_apply, prod_mul_distrib, Set.indicator_apply, e, Pi.one_apply, Fintype.prod_boole]
    congr

theorem Above.size {γ : ι → Γ} {z p} (h : Above (γ • z) p) (α : SL(m + 1, ℚ_[ℓ])) (j : ι × Fin 2) :
    size (α • z j.1 j.2) = size ((α * (mats γ j)⁻¹) • SteinbergForms.Hs.pt (p j)) := size_congr <| by
  rw [mul_smul, SteinbergForms.Lam.spread_sl_smul, ← SteinbergForms.Lam.spread_sl_smul (mats γ j), smul_inv_smul, ← mats_smul]; exact (h j).spread_eq (SteinbergForms.Hs.over_pt _)

namespace Germ
variable (o : Germ ι) {ρ : (ι → Hs₂) → ℝ≥0}

def cl (ρ : (ι → Hs₂) → ℝ≥0) : o.R := Classical.epsilon fun c => ∃ E, o.Has E ρ c

variable {o} {x : (o.stab → Spot ι → ℝ) × o.R}

theorem Has.cl {E c} (h : o.Has E ρ c) : o.cl ρ = c := (Classical.epsilon_spec (p := fun c => ∃ E, o.Has E ρ c) ⟨c, E, h⟩).elim fun _ k => k.unique h

theorem _root_.SteinbergForms.Minors.Trop.has (h : Trop ρ) : o.Has 0 ρ (o.cl ρ) := (exists_has_zero (o := o) h.2 h.1).elim fun _ k => k.cl ▸ k

theorem cl_size (α : SL(m + 1, ℚ_[ℓ])) (j : ι × Fin 2) : o.cl (fun z => size (α • z j.1 j.2) lastRow) = (m + 1 : ℝ)⁻¹ • o.line ⟨_, canon_mem j.1 j.2⟩ := by
  have h := (trop_size (isFn_half j) lastRow_ne_zero).has (o := o)
  have k (i : ℕ) : o.Has 0 (fun z => size (z j.1 j.2) lastRow ^ i) (i • o.cl fun z => size (z j.1 j.2) lastRow) := by
    induction i with
    | zero => simpa using Has.one
    | succ i k => rw [succ_nsmul]; exact k.mul h
  rw [(trop_size (SteinbergForms.Hs.isFn_sl_smul (isFn_half j) α) lastRow_ne_zero).has.eq_of_unit h (isUnitFn_form (isFn_half j) (vecMul_ne_zero lastRow_ne_zero α))
    (by simp only [size_smul]; simp [size]), ← (k (m + 1)).unique (has_line (.of_forall fun g z _ => by
      simpa [size] using (NNReal.rpow_inv_natCast_pow _ (Nat.succ_ne_zero m)).symm)), ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_succ, inv_smul_smul₀ (by positivity)]

theorem unit_mem_deg {u} (h : u ∈ Submodule.span ℝ (unitLogs m (ι × Fin 2))) (δ : ι → Γ) : (fun γ => (u (mats (γ.1 * δ⁻¹))).1, 0) ∈ o.deg M 1 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain rfl | ⟨j, α, β, rfl⟩ := h
    · exact lin_le one_mem_lin
    have k (α) : (fun γ => (unitAt j (α * (mats γ.1 j)⁻¹)).1, o.cl fun z => size (α • z j.1 j.2) lastRow) ∈ o.lin M :=
      have t := trop_size (SteinbergForms.Hs.isFn_sl_smul (isFn_half j) α) lastRow_ne_zero
      ⟨fun γ => ⟨(((tame_pt j).smul (α * (mats γ.1 j)⁻¹).toGL).size lastRow_ne_zero).2, affine_le M (Subtype.prop _)⟩, _,
        t.has.congr fun z _ => (rpow_lb (t.1 z)).symm, fun γ z p a => congr(lb ($(a.size α j) _))⟩
    simpa [cl_size, mul_assoc] using! lin_le (sub_mem (k (α * mats δ j)) (k (β * mats δ j)))
  | zero => exact zero_mem _
  | add _ _ _ _ a b => simpa using! add_mem a b
  | smul c _ _ a => simpa using! Submodule.smul_mem _ c a

theorem glue {a : (Fin (k + 1) → M.V) → o.stab → Spot ι → ℝ}
    (h : ∀ x (δ : o.stab), ∃ u, (u, 0) ∈ o.deg M 1 ∧ ∀ γ : o.stab, γ.1 * δ.1⁻¹ ∈ fixes (M.faces x) → a x γ = u γ) :
    (fun γ p => ∑ x, M.monomial x p * a x γ p, 0) ∈ o.deg M (k + 2) := by
  suffices ∀ x, (fun γ p => M.monomial x p * a x γ p, 0) ∈ o.deg M (k + 2) by
    convert sum_mem (t := univ) fun x _ => this x using 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  intro x
  obtain ⟨N, Z, tile, cover⟩ := exists_tiles (M.faces x)
  choose t _ f using fun j => exists_monomial x (tile j)
  obtain ⟨g, f⟩ := (eventually_all.2 (f · o)).exists
  choose! δ mem using fun j => @id (∃ δ : o.stab, δ.1 • g ∈ sweep (M.faces x) (Z j))
  choose u d e using fun j => h x (δ j)
  convert sum_mem (t := univ) fun j _ => mul_mem_deg (f j) (d j) using 1
  refine Prod.ext (funext₂ fun γ p => ?_) (by simp [Prod.snd_sum])
  obtain ⟨j, a, b⟩ := cover (γ.1 • g)
  simp only [Prod.fst_sum, Finset.sum_apply]
  rw [Fintype.sum_eq_single j fun i n => by simp [mt (b i) n],
    e j γ ((tile j).mem_fixes (Set.subset_iUnion_of_subset 0 le_rfl) (γ * (δ j)⁻¹).2 (mem j ⟨γ, a⟩) a)]
  simp [a]

theorem deg_eq_zero (h : x ∈ o.deg M (k + 1)) (l : ∀ γ, x.1 γ ∈ M.poly ℝ k) : x.2 = 0 := by
  suffices d : (x.1, 0) ∈ o.deg M (k + 1) from let ⟨_, _, _, _, e⟩ := exists_expansion M k; (e o).elim fun _ e => (e _ h).trans (e _ d).symm
  have c (c : ℝ) : (fun _ _ => c, 0) ∈ o.deg M 1 := by simpa [Pi.smul_def] using (o.deg M 1).smul_mem c (lin_le one_mem_lin)
  obtain _ | k := k
  · convert c (x.1 1 (.corner o.corner)) using 4 with γ p
    exact (M.eq_const (l γ) le_rfl ..).trans (deg_congr h (by simp))
  convert glue (M := M) (k := k) (a := fun y γ _ => ryserPolarForm (M.pt ∘ y) (x.1 γ)) fun y δ => ⟨_, c (ryserPolarForm (M.pt ∘ y) (x.1 δ)), fun γ f => ?_⟩ using 4 with γ p
  · exact (M.sum_ryserPolarForm (l γ) p).symm
  · simp only [ryserPolarForm_apply, deg_congr h (fixes_anti (Pos.face_mix _ (M.pt ∘ y)) f)]

end Germ

def invariants (S : Set ((ι × Fin 2) × Fin (m + 1))) : Submodule ℝ ((ι → LeafGroup) → Forms m (ι × Fin 2)) :=
  ⨅ g : ι → LeafGroup, (glued mats S).toSubmodule.comap (.funLeft ℝ _ (· • g))

variable {S : Set ((ι × Fin 2) × Fin (m + 1))} {W : (ι → LeafGroup) → Forms m (ι × Fin 2)}

omit [Fintype ι] in
theorem mem_invariants : W ∈ invariants S ↔ ∀ g, (fun δ => W (δ • g)) ∈ glued mats S := Submodule.mem_iInf _

theorem exists_unitLog (h : W ∈ invariants S) {p : Spot ι} (s : p.face ⊆ S) (g) :
    ∃ u ∈ Submodule.span ℝ (unitLogs m _), ∀ δ ∈ fixes S, ∀ q, algebraMapInv (contract q (W (δ • g))) = (u (mats δ)).1 q := by
  classical
  have k (g) (s : Finset _) : ∃ u ∈ Submodule.span ℝ (unitLogs m _), ∀ δ ∈ s, δ ∈ fixes S → ∀ q, algebraMapInv (contract q (W (δ • g))) = (u (mats δ)).1 q := by
    obtain ⟨ω, w, e⟩ := mem_invariants.1 h g s
    obtain ⟨u, k, f⟩ := exists_linear w
    exact ⟨u, k, fun δ a b q => by rw [← f, ← e δ a b]⟩
  have inv {u} (h : u ∈ Submodule.span ℝ (unitLogs m _)) {γ : ι → Γ} (f : γ ∈ fixes .univ) (δ) : u (mats (γ * δ)) = u (mats δ) := by
    refine Submodule.span_induction ?_ rfl (by simp +contextual [-map_mul]) (by simp +contextual [-map_mul]) h
    rintro _ (rfl | ⟨j, α, β, rfl⟩)
    · rfl
    ext q
    have := size_congr (spread_of_faceStabiliser (p := q) (faceStabiliser_anti (Set.subset_univ _) (inv_mem (Subgroup.mem_comap.1 f))) j)
    simp [mul_smul, size_smul α, size_smul β, size_smul (mats δ j)⁻¹, ← this]
  obtain ⟨t, -, rep⟩ := exists_chambers (ι := ι) (isCompact_univ_pi fun _ => isCompact_iUnion SteinbergForms.Hs.isCompact_stab)
  obtain ⟨u, a, e⟩ := k g t
  refine ⟨u, a, fun δ f q => ?_⟩
  obtain ⟨γ, d, r⟩ := rep δ fun j _ => Set.mem_iUnion.2 ((p j).exists_ne_zero.imp (mem_faceStabiliser.1 (fixes_anti s f) j))
  obtain ⟨v, b, c⟩ := k (δ • g) {1, γ}
  have i := fixes_anti S.subset_univ d
  rw [← inv a d, ← e _ r (mul_mem i f)]
  rw [mul_smul, c γ (by simp) i, ← mul_one γ, inv b d, ← c 1 (by simp) (one_mem _), one_smul]

theorem contract_mem_families {w : _ → Spot ι → _} (h : ∀ v, w v ∈ M.sections invariants (k + 1) (hull [v])) :
    (fun g v p => algebraMapInv (contract p (w v p g)), 0) ∈ families M (k + 2) := fun o => .of_forall fun g => by
  replace h := h o.corner
  rw [← Pos.face_corner] at h
  convert o.glue (M := M) (k := k) (a := fun x γ p => algebraMapInv (contract p (ryserPolarForm (M.pt ∘ x) (w o.corner) (γ.1 • g)))) fun x δ => ?_ using 2
  · ext γ p; dsimp only; rw [← M.sum_ryserPolarForm h.1 p]; simp
  · simp
  obtain ⟨u, a, e⟩ := exists_unitLog (S := M.faces x ∪ _) (ryserPolarForm_mem (q := M.pt ∘ x) fun p f => mem_invariants.2 fun g =>
    glued_mono (Set.union_subset_union_left _ f) (mem_invariants.1 (h.2 p trivial) g)) Set.subset_union_right (δ.1 • g)
  refine ⟨_, o.unit_mem_deg a δ, fun γ f => funext fun p => ?_⟩
  rw [← e _ (mem_faceStabiliser.2 fun j i s => s.elim (mem_faceStabiliser.1 f j i) (mem_faceStabiliser.1 (γ * δ⁻¹).2 j i)), mul_smul, inv_smul_smul]

variable (M k) in
def negligible : AddSubmonoid ((ι → LeafGroup) → (ι × Fin 2 → Fin (m + 1)) → Spot ι → ℝ) where
  carrier := {F | ∃ y : ℕ → _, (∀ i, y i ∈ families M k ∧ (y i).2 ∈ verticalIdeal ι) ∧
    ∀ v p, Tendsto (fun q : ℕ × _ => (y q.1).1 q.2 v p - F q.2 v p) (atTop.comap Prod.fst) (𝓝 0)}
  zero_mem' := ⟨0, by simp, by simp [tendsto_const_nhds]⟩
  add_mem' := fun ⟨x, a, s⟩ ⟨y, b, t⟩ => ⟨x + y, fun i => ⟨add_mem (a i).1 (b i).1, add_mem (a i).2 (b i).2⟩,
    fun v p => by simpa [add_sub_add_comm] using (s v p).add (t v p)⟩

theorem mem_negligible {f : Spot ι → _} (h : f ∈ M.sections invariants (k + 1) ∅)
    (tame : ∀ x : Fin (k + 1) → M.V, letI c (g) := algebraMapInv (ryserPolarForm (M.pt ∘ x) f g); Measurable c ∧ ∃ C, ∀ g, |c g| ≤ C) :
    (fun g _ p => algebraMapInv (f p g)) ∈ negligible M (k + 1) := by
  classical
  convert sum_mem (t := univ) fun (x : Fin (k + 1) → M.V) _ => (?_ : (fun g _ p => algebraMapInv (ryserPolarForm (M.pt ∘ x) f g) * M.monomial x p) ∈ negligible M (k + 1))
    using 1
  · ext g v p; rw [← M.sum_ryserPolarForm h.1 p]; simp [mul_comm]
  have inv (γ) (s : γ ∈ fixes (M.faces x)) (g) : algebraMapInv (ryserPolarForm (M.pt ∘ x) f (γ • g)) = algebraMapInv (ryserPolarForm (M.pt ∘ x) f g) := by
    obtain ⟨ω, w, e⟩ := (mem_invariants (S := M.faces x)).1 (ryserPolarForm_mem (q := M.pt ∘ x) fun p f => mem_invariants.2 fun g =>
      glued_mono (by simpa using f) (mem_invariants.1 (h.2 p trivial) g)) g {1, γ}
    obtain ⟨c, k⟩ := exists_scalar w
    simpa [k] using ((congrArg algebraMapInv (e γ (by simp) s)).trans (k _)).trans ((congrArg algebraMapInv (e 1 (by simp) (by simp))).trans (k _)).symm
  obtain ⟨c, e⟩ : ∃ c : _ → ℝ, ∀ g, algebraMapInv (ryserPolarForm (M.pt ∘ x) f g) = c g := ⟨_, fun _ => rfl⟩
  obtain ⟨meas, C, le⟩ := tame x
  simp only [e] at meas le inv ⊢
  obtain ⟨N, Z, tile, cover⟩ := exists_tiles (M.faces x)
  let r (i : ℕ) (g) : ℤ := ⌊(i + 1) * c g⌋
  choose t v fam using fun i a j => exists_monomial x ((tile j).inter (A := {g | r i g = a}) ((meas.const_mul _).floor (measurableSet_singleton a)))
  refine ⟨fun i => ∑ a ∈ Icc ⌊(i + 1) * -C⌋ ⌊(i + 1) * C⌋, (a / (i + 1) : ℝ) • ∑ j, (_, t i a j),
    fun i => ⟨sum_mem fun a _ => Submodule.smul_mem _ _ (sum_mem fun j _ => fam i a j), ?_⟩, fun v p => ?_⟩
  · simpa only [Prod.snd_sum, Prod.smul_snd] using sum_mem fun a _ => Submodule.smul_of_tower_mem _ _ (sum_mem fun j _ => v i a j)
  have s (i a g) : ∑ j, (sweep (M.faces x) (Z j ∩ {g | r i g = a})).indicator 1 g = if r i g = a then (1 : ℝ) else 0 := by
    have e (j) : g ∈ sweep (M.faces x) (Z j ∩ {g | r i g = a}) ↔ g ∈ sweep (M.faces x) (Z j) ∧ r i g = a := by
      simp +contextual [sweep, r, inv, ← exists_and_right, and_assoc]
      exact exists_congr fun γ => and_congr_right fun f => by rw [inv γ f]
    obtain ⟨j, u, w⟩ := cover g
    rw [Fintype.sum_eq_single j fun i n => by simp [e, mt (w i) n]]; simp [Set.indicator_apply, e, u]
  have w (i : ℕ) (g) : r i g ∈ Icc ⌊(i + 1) * -C⌋ ⌊(i + 1) * C⌋ := by have ⟨_, _⟩ := abs_le.1 (le g); simp only [mem_Icc, r]; constructor <;> gcongr
  simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← sum_mul, s, ← mul_assoc, mul_boole, sum_ite_eq, w, ite_true, ← sub_mul]
  refine zero_mul (M.monomial x p) ▸ (squeeze_zero_norm (fun q => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_comap)).mul_const _
  rw [div_sub' (by positivity), norm_div, norm_sub_rev, Int.self_sub_floor, Real.norm_of_nonneg (by simp), Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (Int.fract_lt_one _).le (by positivity)

end SteinbergForms.Minors
