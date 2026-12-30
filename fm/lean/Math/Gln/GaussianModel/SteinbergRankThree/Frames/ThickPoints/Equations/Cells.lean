import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Cutoff
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Ideals

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {G : HaarGroup} {E E' Ψ : Profile G} {t δ ε : ℝ}

theorem plateau_slopes (p : 0 < t) (e : 0 < ε) (M : ℝ) : ∀ᶠ ψ : Profile G in plateau G t, ∀ E F : Profile G, E.peak ≤ M →
    (∀ u, ψ u = 0 ∨ ψ u = t → E u ≤ F u) → E.area ≤ F.area + ε * ψ.area := by
  filter_upwards [(((tendsto_share_plateau (G := G) (t := t)).const_sub 1).const_mul (M ^ 2)).eventually_lt (tendsto_area_plateau.const_mul ε)
    (by simp [e, p]), plateau_ne_zero] with ψ l z E F b h
  have r : 0 < volume.real (tsupport ψ) := pos_of_mul_pos_right ((Divisor.area_pos.2 z).trans_le ψ.area_le) (sq_nonneg _)
  have fin := ψ.hasCompactSupport.measure_ne_top (μ := volume)
  have m : MeasurableSet {u | ψ u = t} := (isClosed_eq ψ.continuous continuous_const).measurableSet
  have m' := (isClosed_tsupport ψ).measurableSet.diff m
  have i := (integrableOn_const (C := M ^ 2) (measure_ne_top_of_subset Set.sdiff_subset fin)).integrable_indicator m'
  refine (integral_mono E.integrable_sq (F.integrable_sq.add i) fun u => ?_).trans ?_
  · by_cases k : u ∈ tsupport ψ \ {u | ψ u = t}
    · rw [Pi.add_apply, Set.indicator_of_mem k]
      exact le_add_of_nonneg_of_le (sq_nonneg _) (pow_le_pow_left₀ (E.nonneg u) ((E.le_peak u).trans b) 2)
    · rw [Pi.add_apply, Set.indicator_of_notMem k, add_zero]
      exact pow_le_pow_left₀ (E.nonneg u) (h u (by by_contra! n; exact k ⟨subset_tsupport _ n.1, n.2⟩)) 2
  rw [integral_add' F.integrable_sq i, integral_indicator_const _ m', smul_eq_mul,
    measureReal_sdiff (s₁ := tsupport ψ) (s₂ := {u | ψ u = t}) (fun _ h => subset_tsupport _ (h.trans_ne p.ne')) m fin]
  rw [one_sub_div r.ne', ← mul_div_assoc, ← mul_div_assoc, div_lt_div_iff_of_pos_right r, mul_comm] at l
  exact add_le_add le_rfl l.le

theorem Equations.le_of_mem_lower {u} (m : u ∈ tsupport (E.lower δ)) (p : 0 < δ) : δ ≤ E u :=
  closure_minimal (t := {u | δ ≤ E u}) (fun u h => le_of_lt (by simpa [p.le] using h)) (isClosed_le continuous_const E.continuous) m

namespace Surface.Var
open Equations
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ]

structure Symmetries.Eqn (R : v.Symmetries Φ) where
  Y : Ω.Sub Unit
  A : Ω.Sub Unit
  left : R.field Y
  right : R.field A
  pos : 0 < exc ⊤ A

namespace Symmetries.Eqn
variable {R : v.Symmetries Φ} (q q' : R.Eqn) (φ χ : Φ)

def size (E : Profile G) : ℝ := E.area * v.acts E (R.act φ q.Y) (R.act φ q.A) / exc ⊤ q.A

theorem mem : v.field (R.act φ q.A) := R.field_le (R.act.mem φ q.right)

@[simp] theorem size_zero : q.size φ 0 = 0 := by simp [size]

theorem size_le (h : v.acts E (R.act φ q.Y) (R.act φ q.A) ≤ ε * exc ⊤ q.A) : q.size φ E ≤ ε * E.area :=
  (div_le_iff₀ q.pos).2 (by linarith [mul_le_mul_of_nonneg_left h E.area_nonneg])

theorem le_size (h : E ≠ 0 → v.leaves E q.Y q.A ≤ ε * exc ⊤ q.A) : (1 - ε) * E.area ≤ q.size 1 E := by
  obtain rfl | z := eq_or_ne E 0
  · simp
  have h := mul_le_mul_of_nonneg_left (h z) E.area_nonneg
  rw [leaves] at h
  rw [size, le_div_iff₀ q.pos, R.act.one_apply q.left, R.act.one_apply q.right]; linarith

theorem size_mono (s : tsupport E ⊆ S.nhd) (l : E' ≤ E) : q.size φ E' ≤ q.size φ E ∧ q.size φ E ≤ q.size φ E' + (E.area - E'.area) := by
  obtain rfl | z := eq_or_ne E 0
  · simp [nonpos_iff_eq_zero.1 l]
  refine ⟨div_le_div_of_nonneg_right (v.area_mul_acts_mono ⟨s, z⟩ (q.mem φ) l _) q.pos.le, ?_⟩
  rw [size, size, div_add' _ _ _ q.pos.ne', div_le_div_iff_of_pos_right q.pos, ← R.excess_top_symmetry_act q.right φ]
  exact v.area_mul_acts_le ⟨s, z⟩ (q.mem φ) l (Class.top _) le_top

theorem size_add (s : tsupport E ⊆ S.nhd) (s' : tsupport E' ⊆ S.nhd) (d : Disjoint E E') : q.size φ (E + E') = q.size φ E + q.size φ E' := by
  simp only [size, v.area_mul_acts_add s s' d (q.mem φ), add_div]

theorem exists_conj : ∃ r : R.Eqn, ∀ φ, r.size φ = q.size (χ * φ) :=
  ⟨⟨_, _, R.act.mem χ q.left, R.act.mem χ q.right, (R.excess_top_symmetry_act q.right χ).symm ▸ q.pos⟩, fun φ => funext fun E => by
    simp only [size, R.excess_top_symmetry_act q.right, R.act.mul_apply _ _ q.left, R.act.mul_apply _ _ q.right]⟩

theorem exists_add : ∃ r : R.Eqn, ∀ φ (E : Profile G), tsupport E ⊆ S.nhd →
    r.size φ E ≤ q.size φ E + q'.size φ E ∧ q.size φ E ≤ r.size φ E ∧ q'.size φ E ≤ r.size φ E := by
  obtain ⟨⟨Y, A, y, a, p⟩, Y', A', y', a', p'⟩ := q, q'
  obtain ⟨Z, z, oY, oA⟩ := Sys.exists_sites Y A
  obtain ⟨π, oY', oA'⟩ := exists_copy Y' A' z
  have x := R.field.perm_mem π y'
  have b := R.field.perm_mem π a'
  have k := excess_top_perm π A'
  have r := k ▸ excess_top_sum_eq_mul oA oA'
  refine ⟨⟨_, _, Class.sup _ y x, Class.sup _ a b, r ▸ mul_pos p p'⟩, fun φ E s => ?_⟩
  obtain rfl | z := eq_or_ne E 0
  · simp
  have f {X : Ω.Sub Unit} (x : R.field X) := R.field_le (R.act.mem φ x)
  have e : v.acts E (R.act φ (perm π Y')) (R.act φ (perm π A')) = v.acts E (R.act φ Y') (R.act φ A') := by
    rw [PartialFieldEmb.map_perm _ π y', PartialFieldEmb.map_perm _ π a', v.acts_perm ⟨s, z⟩ (f a')]
  replace oY := (R.act φ).on y oY
  replace oA := (R.act φ).on a oA
  replace oY' := (R.act φ).on x oY'
  replace oA' := (R.act φ).on b oA'
  have h₁ := v.acts_sum_le ⟨s, z⟩ (f a) (f b) oY oA oA' oY'
  have h₂ := v.leaves_sum_le ⟨s, z⟩ (f a) (f b) oY oA oA' (R.act φ (perm π Y'))
  have h₃ := v.leaves_sum_le ⟨s, z⟩ (f b) (f a) oY' oA' (by rwa [compl_compl]) (R.act φ Y)
  rw [sup_comm _ (R.act φ Y), sup_comm _ (R.act φ A)] at h₃
  simp only [leaves, excess_top_sum_eq_mul oA oA', e, R.excess_top_symmetry_act a, R.excess_top_symmetry_act b, k] at h₁ h₂ h₃
  simp only [size, r, (R.act φ).map_sup y x, (R.act φ).map_sup a b, mul_div_assoc, ← mul_add, mul_le_mul_iff_right₀ (Divisor.area_pos.2 z)]
  rw [← mul_div_mul_right _ (exc ⊤ A) p'.ne', ← mul_div_mul_left _ (exc ⊤ A') p.ne', ← add_div]
  simp only [div_le_div_iff_of_pos_right (mul_pos p p')]
  exact ⟨by linarith, by linarith, by linarith⟩

theorem exists_sum {I : Type*} (s : Finset I) (q : I → R.Eqn) : ∃ r : R.Eqn, ∀ φ (E : Profile G), tsupport E ⊆ S.nhd →
    r.size φ E ≤ ∑ i ∈ s, (q i).size φ E ∧ ∀ i ∈ s, (q i).size φ E ≤ r.size φ E := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨⟨⊥, ⊥, Class.bot _, Class.bot _, by simp⟩, fun φ E s => ?_⟩
    obtain rfl | z := eq_or_ne E 0
    · simp
    simp [size, v.acts_bot ⟨s, z⟩ (Class.bot _)]
  | cons i s _ ih =>
    obtain ⟨r, h⟩ := ih
    refine ((q i).exists_add r).imp fun r' k φ E e => ?_
    obtain ⟨⟨a, b⟩, c, d, f⟩ := And.intro (h φ E e) (k φ E e)
    rw [Finset.sum_cons, Finset.forall_mem_cons]
    exact ⟨by linarith, d, fun j m => (b j m).trans f⟩

end Symmetries.Eqn

variable (R : v.Setting Φ)

theorem Setting.eventually_cuts (h : R.HasIdeals) (s : Finset Φ) (i : tsupport Ψ ⊆ S.nhd) (p : 0 < t) (d : 0 < δ) :
    ∀ᶠ ψ in plateau G t, ∃ q : R.Eqn, (∀ φ ∈ s, q.size φ ((R.scaling φ).app ψ) ≤ δ * ((R.scaling φ).app ψ).area) ∧
      Ψ.area ≤ q.size 1 Ψ + (1 + δ) * ψ.area := by
  obtain ⟨C, c, b⟩ := ((eventually_gt_atTop (1 : ℝ)).and ((tendsto_id.atTop_mul_const (half_pos p)).eventually_ge_atTop Ψ.peak)).exists
  have c₀ := one_pos.trans c
  have d' : 0 < δ / 4 := by positivity
  obtain ⟨Y, A, a, h, k⟩ := h (s.finite_toSet.image fun φ => (R.scaling φ).scale) p (lt_mul_of_one_lt_left p c) (δ / 4 / C ^ 2) (by positivity)
  let q : R.Eqn := ⟨Y, A, h.left, h.right, a⟩
  filter_upwards [(eventually_all_finset s).2 fun φ m => (R.scaling φ).tendsto_app_plateau.eventually ((h.le φ ⟨φ, m, rfl⟩).and (plateau_support S.nhd_mem)),
    (tendsto_smul_plateau c₀).eventually (k.and (plateau_support S.nhd_mem)), plateau_slopes p d' t, plateau_slopes p d' Ψ.peak, plateau_bounds,
    plateau_support (interior_mem_nhds.2 S.nhd_mem)] with ψ holds ⟨cuts, small⟩ slope slope' ⟨z, le⟩ int
  have pos := mul_pos d' (Divisor.area_pos.2 z)
  replace b (u) : Ψ u ≤ C * (t / 2) := (Ψ.le_peak u).trans b
  obtain ⟨α, αl, αs, αt⟩ : ∃ α ≤ ψ, (∀ u ∈ tsupport α, t / 2 ≤ ψ u) ∧ ∀ u, ψ u = t → α u = t := by
    refine ⟨(2 : ℝ) • ψ.lower (t / 2), Divisor.le_def.2 fun u => ?_, fun u m => le_of_mem_lower (Divisor.tsupport_smul_subset _ _ m) (half_pos p), fun u e => ?_⟩
    · have := le u; have := ψ.nonneg u; simp; grind
    · simp [e]; grind
  obtain ⟨κ, κl, κp⟩ := ((((Ψ - C • ψ).tendsto_area_lower.eventually_const_le (sub_lt_self _ pos)).filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have far {u} (n : 0 < (Ψ - C • ψ) u) : u ∉ tsupport α ∧ u ∈ interior S.nhd := by
    replace n : C * ψ u < Ψ u := by simpa [c₀.le] using n
    exact ⟨fun m => by nlinarith [αs u m, b u],
      interior_maximal ((subset_tsupport _).trans i) Ψ.continuous.isOpen_support ((mul_nonneg c₀.le (ψ.nonneg u)).trans_lt n).ne'⟩
  have far' {u} (m : u ∈ tsupport ((Ψ - C • ψ).lower κ)) := far (lt_of_lt_of_le κp (le_of_mem_lower m κp))
  have βl := (Ψ - C • ψ).lower_le_self κ
  generalize (Ψ - C • ψ).lower κ = β at κl far' βl
  obtain ⟨ε, ⟨e₁, e₂⟩, e⟩ := ((((eventually_le_nhds d').and (((continuous_mul_const β.area).tendsto' 0 0 (zero_mul _)).eventually_le_const pos)).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨Y', A', y', a', p', holds', cuts'⟩ := R.exists_cutoff ((Divisor.tsupport_subset αl).trans int) (fun _ m => (far' m).2)
    (Set.disjoint_right.2 fun _ m => (far' m).1) e
  let q' : R.Eqn := ⟨Y', A', y', a', p'⟩
  obtain ⟨r, sum⟩ := q.exists_add q'
  refine ⟨r, fun φ m => ?_, ?_⟩
  · obtain ⟨holds, small⟩ := holds φ m
    have l := (R.scaling φ).app_le_app.2 αl
    have h₁ := q.size_le φ holds
    have h₂ : q'.size φ ((R.scaling φ).app α) ≤ ε * ((R.scaling φ).app α).area := by
      obtain z | z := eq_or_ne ((R.scaling φ).app α) 0
      · simp [z]
      exact q'.size_le φ (holds' φ ⟨(Divisor.tsupport_subset l).trans small, z⟩)
    have h₃ := (q'.size_mono φ small l).2
    have h₄ := slope ψ α (Divisor.peak_le.2 le) fun u e => e.elim (fun e => e.trans_le (α.nonneg u)) fun e => by rw [αt u e, e]
    replace h₁ := h₁.trans (mul_le_mul_of_nonneg_right (div_le_self d'.le (one_le_pow₀ c.le)) (Divisor.area_nonneg _))
    replace h₂ := h₂.trans (mul_le_mul e₁ (Divisor.area_mono l) (Divisor.area_nonneg _) d'.le)
    simp only [Scaling.area_app] at h₁ h₂ h₃ ⊢
    linarith [(sum φ _ small).1, mul_le_mul_of_nonneg_left h₄ (sq_nonneg (R.scaling φ).scale), mul_nonneg (sq_nonneg (R.scaling φ).scale) pos.le]
  have j : Disjoint (Ψ ⊓ C • α) (Ψ - C • ψ) := Divisor.disjoint_def.2 fun u => or_iff_not_imp_right.2 fun n => by
    simp [image_eq_zero_of_notMem_tsupport (far (Divisor.apply_pos.2 n)).1]
  have βΨ := βl.trans tsub_le_self
  have s₁ := (Divisor.tsupport_subset (inf_le_left (b := C • α))).trans i
  have s₂ := (Divisor.tsupport_subset βΨ).trans i
  have h₁ := slope' Ψ (Ψ ⊓ C • α + (Ψ - C • ψ)) le_rfl fun u e => by
    obtain e | e := e
    · exact le_add_of_nonneg_of_le (Divisor.nonneg ..) (by simp [e])
    · exact le_add_of_le_of_nonneg (by simp [αt u e, c₀.le]; nlinarith [b u]) (Divisor.nonneg ..)
  have h₂ := (r.size_mono 1 i ((Divisor.sup_eq_add (j.mono_right βl)).ge.trans (sup_le inf_le_left βΨ))).1
  have h₃ := (q.size_mono 1 small (E' := Ψ ⊓ C • α) (inf_le_of_right_le fun u => mul_le_mul_of_nonneg_left (αl u) (le_max_right ..))).2
  have h₄ := q.le_size fun _ => cuts
  have h₅ : ((t / (C * t)) ^ 2 + δ / 4 / C ^ 2) * (C • ψ).area = (1 + δ / 4) * ψ.area := by rw [Divisor.area_smul, max_eq_left c₀.le]; field_simp
  rw [Divisor.area_add j] at h₁
  rw [r.size_add 1 s₁ s₂ (j.mono_right βl)] at h₂
  linarith [(sum 1 _ s₁).2.1, (sum 1 _ s₂).2.2, q'.le_size cuts']

theorem Setting.hasEquations_of_ideals (h : R.HasIdeals) : R.HasEquations := fun s Ψ i t p δ d => by
  classical
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt d s.card
  filter_upwards [eventually_all.2 fun χ : s => (R.scaling χ).tendsto_app_plateau.eventually
    ((R.eventually_cuts h (s.image (χ.1⁻¹ * ·)) (i χ χ.2) (mul_pos (R.scale_pos χ) p) e).and ((plateau_support S.nhd_mem).and plateau_ne_zero))] with ψ k
  choose q holds cuts using fun χ => (k χ).1
  choose q' conj using fun χ : s => (q χ).exists_conj χ.1⁻¹
  obtain ⟨r, sum⟩ := Symmetries.Eqn.exists_sum .univ q'
  refine ⟨r.Y, r.A, r.left, r.right, fun φ m => ?_⟩
  obtain ⟨-, small, z⟩ := k ⟨φ, m⟩
  have a := Divisor.area_pos.2 z
  refine ⟨?_, ?_, ?_⟩ <;> rw [R.excess_top_symmetry_act r.right]
  · exact r.pos
  · have h := (sum φ _ small).1.trans (Finset.sum_le_card_nsmul _ _ (ε * ((R.scaling φ).app ψ).area) fun χ _ => by
      simpa only [conj, ← R.app_mul, mul_inv_cancel_left] using holds χ _ (Finset.mem_image_of_mem _ m))
    rw [Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc] at h
    exact le_of_mul_le_mul_left (by linarith [(div_le_iff₀ r.pos).1 (h.trans (mul_le_mul_of_nonneg_right l.le a.le))]) a
  · have h := (sum φ _ (i φ m)).2 ⟨φ, m⟩ (Finset.mem_univ _)
    rw [conj, inv_mul_cancel] at h
    have l : ε ≤ δ := (le_mul_of_one_le_left e.le (mod_cast Finset.card_pos.2 ⟨φ, m⟩)).trans l.le
    replace h : ((R.scaling φ).app Ψ).area - (1 + δ) * ((R.scaling φ).app ψ).area ≤ r.size φ ((R.scaling φ).app Ψ) := by
      linarith [cuts ⟨φ, m⟩, mul_le_mul_of_nonneg_right l a.le]
    linarith [(le_div_iff₀ r.pos).1 h]

end Surface.Var
end SteinbergRankThree
