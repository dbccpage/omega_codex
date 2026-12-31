import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.LinearForms
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.CompactMonodromyBumps
import Gln.GaussianModel.SteinbergForms.Local.UniformLimits

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n : ℕ} {B U V : Set (Pt n)} {N : Set (Pt n × Pt n)} {s : Stage} {f g : Pt n → Cl} {a b : ℝ≥0} {t : ℝ} {v w : Pt n → ℝ≥0}

theorem coe_power₂ (t : ℝ) : (pw t : ℝ) = ℓ ^ (-t) := by simp [pw, Real.inv_rpow, Real.rpow_neg]
@[simp] theorem log_negPower : lg (pw t) = -t := by rw [lg, coe_power₂, Real.logb_rpow ell_gt_zero ell_gt.ne']
theorem powNeg_neg_log (h : a ≠ 0) : pw (-lg a) = a := by obtain ⟨t, rfl⟩ := Curve.exists_eq_negPower (pos_iff_ne_zero.2 h); simp
theorem log_le_iff_le_powNeg (h : a ≠ 0) : lg a ≤ t ↔ a ≤ pw (-t) := by rw [← powNeg_neg_log h]; simp
theorem le_log_iff (h : a ≠ 0) : t ≤ lg a ↔ pw (-t) ≤ a := by rw [← powNeg_neg_log h]; simp
theorem log_le_log₂ (p : 0 < a) (h : a ≤ b) : lg a ≤ lg b := Real.logb_le_logb_of_le ell_gt p h
theorem neg_le_log₂ (h : pw t ≤ a) : -t ≤ lg a := by simpa using log_le_log₂ (negPower_pos t) h
@[simp] theorem log_one₂ : lg 1 = 0 := by simp [lg]
theorem log_nonpos_of_le_one (h : a ≤ 1) : lg a ≤ 0 := Real.logb_nonpos ell_gt a.2 h
theorem log_mul₂ (h : a ≠ 0) (k : b ≠ 0) : lg (a * b) = lg a + lg b := by simp [lg, Real.logb_mul, h, k]
theorem log_div₂ (h : a ≠ 0) (k : b ≠ 0) : lg (a / b) = lg a - lg b := by simp [lg, Real.logb_div, h, k]
@[simp] theorem log_inv₂ : lg a⁻¹ = -lg a := by simp [lg]
@[simp] theorem log_pow₂ (k : ℕ) : lg (a ^ k) = k * lg a := by simp [lg, Real.logb_pow]

theorem exists_btwn (h : a < b) : ∃ q : ℚ, a < pw q ∧ pw q < b := exists_negPower_between h
@[simp] theorem scalar_ne (q) : scalar q ≠ 0 := nnnorm_ne_zero_iff.1 (by simp)

theorem analytic_const (c : Cl) : Analytic V fun _ => c := (analytic V).algebraMap_mem c
theorem analytic_mul₂ (h : Analytic V f) (k : Analytic V g) : Analytic V fun z => f z * g z := (analytic V).mul_mem h k
theorem analytic_pow (h : Analytic V f) (k : ℕ) : Analytic V (f · ^ k) := (analytic V).pow_mem h k
theorem analytic_mono₂ (h : Analytic V f) (l : U ⊆ V) : Analytic U f := h.imp fun _ h => h.subset l
theorem analytic_inv₂ (h : Analytic V f) : Above V (‖f ·‖₊) → Analytic V fun z => (f z)⁻¹ | ⟨_, p, l⟩ => h.imp fun _ h => h.inv p l
theorem exists_nnnorm_le_of_analytic (h : Analytic V f) : ∃ C, ∀ z ∈ V, ‖f z‖₊ ≤ C := h.elim fun _ h => h.exists_le
theorem analytic_mvPolynomial_eval {ι : Type} {t : ι → Pt n → Cl} (h : ∀ i, Analytic V (t i)) (F : MvPolynomial ι Cl) : Analytic V fun z => F.eval (t · z) := by
  induction F using MvPolynomial.induction_on with
  | C c => simpa using analytic_const c
  | add _ _ a b => simp only [map_add]; exact (analytic V).add_mem a b
  | mul_X _ i a => simpa using analytic_mul₂ a (h i)

theorem close_mem : ∀ᶠ p in close B, p.1 ∈ B := mem_inf_of_left (mem_principal_self _)
theorem close_poly (h : g ∈ s.polys n) (l : a < b) : ∀ᶠ p in close B, Stays (‖g ·‖₊) a b p.1 p.2 := mem_inf_of_right (mem_generate_of_mem ⟨s, g, h, a, b, l, rfl⟩)

theorem le_close {l : Filter (Pt n × Pt n)} (m : ∀ᶠ p in l, p.1 ∈ B) (h : ∀ s : Stage, ∀ g ∈ s.polys n, ∀ a b, a < b → ∀ᶠ p in l, Stays (‖g ·‖₊) a b p.1 p.2) :
    l ≤ close B := le_inf (le_principal_iff.2 m) (le_generate_iff.2 fun _ ⟨s, g, k, a, b, l, e⟩ => e ▸ h s g k a b l)

theorem close_mono (l : B ⊆ U) : close B ≤ close U := le_close (close_mem.mono fun _ => @l _) fun _ _ h _ _ => close_poly h

theorem close_refl {x} (m : x ∈ B) : pure (x, x) ≤ close B := le_close m fun _ _ _ _ _ l => ⟨l.trans_le', l.trans_le'⟩
theorem subset_of_around (h : V ∈ around B) : B ⊆ V := fun _ m => close_refl m h

theorem close_induction {P : Set (Pt n × Pt n) → Prop} (h : N ∈ close B) (one : P univ) (inter : ∀ M N, P M → P N → P (M ∩ N))
    (mono : ∀ M N, P M → (∀ p ∈ M, p.1 ∈ B → p ∈ N) → P N) (basic : ∀ s : Stage, ∀ g ∈ s.polys n, ∀ a b, a < b → P {p | Stays (‖g ·‖₊) a b p.1 p.2}) : P N := by
  obtain ⟨M, m, l⟩ : ∃ M ∈ generate {N | ∃ s : Stage, ∃ g ∈ s.polys n, ∃ a b, a < b ∧ N = {p : Pt n × Pt n | Stays (‖g ·‖₊) a b p.1 p.2}}, ∀ p ∈ M, p.1 ∈ B → p ∈ N := ⟨_, mem_inf_principal.1 (by rwa [close, inf_comm] at h), fun _ => id⟩
  refine mono M N ?_ l
  clear l
  induction m with
  | basic m => obtain ⟨s, g, h, a, b, l, rfl⟩ := m; exact basic s g h a b l
  | univ => exact one
  | superset _ l h => exact mono _ _ h fun _ m _ => l m
  | inter _ _ a b => exact inter _ _ a b

theorem fine_iff {P : Set (Pt n) → Prop} : (∀ᶠ V in fine B, P V) ↔ ∃ N ∈ close B, ∀ x ∈ B, ∀ V, (∀ z ∈ V, (x, z) ∈ N) → P V := by
  refine (eventually_lift'_iff (by exact fun _ _ l _ ⟨x, m, h⟩ => ⟨x, m, fun z k => l (h z k)⟩)).trans ?_
  grind

theorem fine_of {R : Pt n × Pt n → Prop} (h : ∀ᶠ p in close B, R p) : ∀ᶠ V in fine B, ∃ x ∈ B, ∀ z ∈ V, R (x, z) := mem_lift' h
theorem fine_subset (h : U ∈ around B) : ∀ᶠ V in fine B, V ⊆ U := (fine_of h).mono fun _ ⟨_, _, h⟩ => h
theorem fine_mono (l : B ⊆ U) : fine B ≤ fine U := lift'_mono (close_mono l) fun _ _ ⟨x, m, h⟩ => ⟨x, l m, h⟩

theorem fine_forall {P : Set (Pt n) → Prop} (h : ∀ᶠ V in fine B, P V) : ∀ᶠ V in fine B, ∀ W ⊆ V, P W :=
  let ⟨_, m, h⟩ := fine_iff.1 h; (fine_of m).mono fun _ ⟨x, b, k⟩ W l => h x b W fun z m => k z (l m)

theorem exists_lim {S : Type} {𝒰 : Ultrafilter S} {f : S → ℝ≥0} (h : ∀ᶠ s in 𝒰, f s ≤ a) : ∃ b, Tendsto f 𝒰 (𝓝 b) :=
  let ⟨b, _, l⟩ := (isCompact_Icc (a := 0) (b := a)).ultrafilter_le_nhds' (𝒰.map f) (h.mono fun _ h => ⟨zero_le, h⟩); ⟨b, l⟩

namespace Slow
variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ] {ρ : Pt n → α} {τ : Pt n → β}

theorem const (c : α) : Slow B fun _ => c := fun _ _ => ⟨c, tendsto_const_nhds, tendsto_const_nhds⟩

theorem map₂ (h : Slow B ρ) (k : Slow B τ) {Φ : α × β → γ} (c : Continuous Φ) : Slow B fun z => Φ (ρ z, τ z) := fun 𝒲 l =>
  let ⟨_, a, b⟩ := h 𝒲 l; let ⟨_, d, e⟩ := k 𝒲 l; ⟨_, (c.tendsto _).comp (a.prodMk_nhds d), (c.tendsto _).comp (b.prodMk_nhds e)⟩

theorem map (h : Slow B ρ) {Φ : α → β} (c : Continuous Φ) : Slow B fun z => Φ (ρ z) := h.map₂ h (c.comp continuous_fst)

theorem div (h : Slow B v) (k : Slow B w) : Above B w → Slow B fun z => v z / w z := fun ⟨_, p, o⟩ 𝒲 l =>
  let ⟨_, a, b⟩ := h 𝒲 l; let ⟨_, d, e⟩ := k 𝒲 l
  have := (p.trans_le (ge_of_tendsto d (l (close_mem.mono fun p => o p.1)))).ne'
  ⟨_, a.div d this, b.div e this⟩

theorem congr (h : Slow B ρ) {τ} (e : ∀ᶠ z in around B, ρ z = τ z) : Slow B τ := fun 𝒲 l =>
  (h 𝒲 l).imp fun _ h => ⟨h.1.congr' (l (close_mem.mono fun _ m => subset_of_around e m)), h.2.congr' (l e)⟩

theorem stays [LinearOrder α] [OrderTopology α] (h : Slow B ρ) {a b} (l : a < b) : ∀ᶠ p in close B, Stays ρ a b p.1 p.2 :=
  mem_iff_ultrafilter.2 fun 𝒲 k => let ⟨_, u, v⟩ := h 𝒲 k
  Eventually.and (𝒲.eventually_imp.2 fun e => v.eventually_lt_const ((le_of_tendsto u e).trans_lt l))
    (𝒲.eventually_imp.2 fun e => u.eventually_lt_const ((le_of_tendsto v e).trans_lt l))

theorem lt [LinearOrder α] [OrderTopology α] (h : Slow B ρ) {a b} (k : ∀ z ∈ B, ρ z ≤ a) (l : a < b) : ∀ᶠ z in around B, ρ z < b :=
  eventually_map.2 (((h.stays l).and close_mem).mono fun _ h => h.1.1 (k _ h.2))

theorem gt [LinearOrder α] [OrderTopology α] (h : Slow B ρ) {a b} (k : ∀ z ∈ B, b ≤ ρ z) (l : a < b) : ∀ᶠ z in around B, a < ρ z := lt (α := αᵒᵈ) h k l

theorem above (h : Slow B w) : Above B w → ∀ᶠ V in fine B, Above V w
  | ⟨_, p, k⟩ => (fine_subset (h.gt k (half_lt_self p))).mono fun _ l => ⟨_, half_pos p, fun _ m => le_of_lt (l m)⟩

theorem le_or_ge (h : Slow B w) (l : a < b) : ∀ᶠ V in fine B, (∀ z ∈ V, w z < b) ∨ ∀ z ∈ V, a ≤ w z := by
  obtain ⟨c, u, v⟩ := exists_between l
  refine (fine_of ((h.stays u).and (h.stays v))).mono fun V ⟨x, _, k⟩ => (le_total (w x) c).imp (fun l z m => (k z m).2.1 l) fun l z m => ?_
  exact le_of_not_ge fun o => ((k z m).1.2 o).not_ge l

theorem of_near {α : Type*} [MetricSpace α] [CompleteSpace α] {ρ : Pt n → α} (h : ∀ ε > 0, ∃ τ, Slow B τ ∧ ∀ᶠ z in around B, dist (ρ z) (τ z) ≤ ε) : Slow B ρ := by
  intro 𝒲 l
  simp only [Tendsto, ← sup_le_iff]
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨sup_neBot.2 (.inl inferInstance), fun ε p => ?_⟩)
  have q : 0 < ε / 5 := by positivity
  obtain ⟨τ, k, e⟩ := h _ q
  obtain ⟨c, u, v⟩ := k 𝒲 l
  refine ⟨Metric.closedBall c (ε / 5 + ε / 5), mem_sup.2 ⟨mem_map.2 ?_, mem_map.2 ?_⟩, fun x a y b => ?_⟩
  · filter_upwards [l close_mem, u (Metric.closedBall_mem_nhds c q)] with p m k using (dist_triangle ..).trans (add_le_add (subset_of_around e m) k)
  · filter_upwards [l e, v (Metric.closedBall_mem_nhds c q)] with p m k using (dist_triangle ..).trans (add_le_add m k)
  · linarith [dist_triangle_right x y c, Metric.mem_closedBall.1 a, Metric.mem_closedBall.1 b]

theorem poly (h : g ∈ s.polys n) : Slow B (‖g ·‖₊) := fun 𝒲 l => by
  obtain ⟨C, k⟩ := (Stage.Analytic.of_polys (Y := univ) h).exists_le
  obtain ⟨a, u⟩ := exists_lim (𝒰 := 𝒲) (.of_forall fun p => k p.1 trivial)
  obtain ⟨b, v⟩ := exists_lim (𝒰 := 𝒲) (.of_forall fun p => k p.2 trivial)
  refine ⟨a, u, le_antisymm (a := b) (b := a) ?_ ?_ ▸ v⟩ <;> by_contra! o <;> obtain ⟨c, p, o⟩ := exists_between o <;> obtain ⟨d, o, q⟩ := exists_between o
  · obtain ⟨_, x, y, z⟩ := ((u.eventually_le_const p).and ((v.eventually_const_le q).and (l (close_poly h o)))).exists
    exact (z.1 x).not_ge y
  · obtain ⟨_, x, y, z⟩ := ((v.eventually_le_const p).and ((u.eventually_const_le q).and (l (close_poly h o)))).exists
    exact (z.2 x).not_ge y

protected theorem analytic (h : V ∈ around B) : Analytic V g → Slow B (‖g ·‖₊) := fun ⟨_, a⟩ => of_near fun ε p => by
  obtain ⟨f, u, d, v, k⟩ := a ⟨ε, p.le⟩ p
  refine ⟨_, (poly u).div (poly v) ⟨1, one_pos, fun z m => (k z (subset_of_around h m)).1⟩, mem_of_superset h fun z m => ?_⟩
  simp only [← nnnorm_div]; exact (abs_norm_sub_norm_le ..).trans (k z m).2

theorem of_abs {ρ : Pt n → ℝ} (h : V ∈ around B) (k : ∀ ε > 0, ∃ g, Analytic V g ∧ ∀ z ∈ V, |‖g z‖ - ρ z| ≤ ε) : Slow B ρ := of_near fun ε p =>
  let ⟨_, a, e⟩ := k ε p; ⟨_, (Slow.analytic h a).map NNReal.continuous_coe, mem_of_superset h fun z m => (abs_sub_comm ..).trans_le (e z m)⟩

theorem of_max (h : ∀ q : ℚ, Slow B fun z => max (pw q) (w z)) : Slow B w := of_near fun ε p => by
  obtain ⟨q, -, l : (pw q : ℝ) < ε⟩ := exists_btwn (b := ⟨ε, p.le⟩) (a := 0) p
  refine ⟨_, h q, .of_forall fun z => ?_⟩
  have := (w z).coe_nonneg
  rw [NNReal.dist_eq, NNReal.coe_max]; grind

theorem leading {f} (h : V ∈ around B) : Leading V f → Slow B (‖f ·‖₊) := fun ⟨_, l, k⟩ => of_max fun q =>
  let ⟨_, a, e⟩ := k _ (negPower_pos q)
  ((const (pw q)).map₂ (.analytic h a) continuous_max).congr (mem_of_superset h fun z m => by simpa using max_eq_of_near l (e z m))

theorem finsetSup {ι} {s : Finset ι} {w : ι → Pt n → ℝ≥0} (h : ∀ i ∈ s, Slow B (w i)) : Slow B fun z => s.sup (w · z) := fun 𝒲 l => by
  choose! a u v using fun i m => h i m 𝒲 l
  exact ⟨_, .finset_sup_nhds_apply u, .finset_sup_nhds_apply v⟩

theorem nef (h : V ∈ around B) : s.Nef V w → Slow B w
  | ⟨_, a, e⟩ => (finsetSup fun f m => .analytic h ⟨s, a f m⟩).congr (mem_of_superset h fun z m => (e z m).symm)

end Slow

def tight (n : ℕ) : Filter (Pt n × Pt n) := comap (fun p => p.1.entry - p.2.entry) (𝓝 0)

theorem tight_poly (h : g ∈ s.polys n) : Tendsto (fun p => g p.1 - g p.2) (tight n) (𝓝 0) := by
  have b {g} (h : g ∈ s.polys n) (φ : _ → Pt n) : (tight n).IsBoundedUnder (· ≤ ·) (norm ∘ fun p => g (φ p)) :=
    let ⟨C, k⟩ := (Stage.Analytic.of_polys (Y := univ) h).exists_le; isBoundedUnder_of ⟨C, fun _ => k _ trivial⟩
  induction h using Algebra.adjoin_induction with
  | mem g m =>
    obtain ⟨i, j, c, -, rfl⟩ := m
    have := (Local.tendsto_value Cl c).comp (((tendsto_comap : Tendsto _ (tight n) _).apply_nhds i).apply_nhds j)
    exact tendsto_zero_iff_norm_tendsto_zero.2 (this.congr fun _ => Roots.norm_sub_apply ..)
  | algebraMap c => exact tendsto_const_nhds.congr fun _ => (sub_self _).symm
  | add f g _ _ u v => simpa [add_sub_add_comm] using u.add v
  | mul f g x y u v =>
    convert (u.zero_mul_isBoundedUnder_le (b y Prod.fst)).add (v.zero_mul_isBoundedUnder_le (b x Prod.snd)) using 2 <;> simp; ring

theorem tight_near (h : g ∈ s.polys n) (p : 0 < a) : ∀ᶠ p in tight n, ‖g p.1 - g p.2‖₊ < a := (tight_poly h).nnnorm.eventually_lt_const (by simpa)

variable [NeZero n]

theorem tight_mem (h : Affinoid V) : ∀ᶠ p in tight n, p.1 ∈ V ↔ p.2 ∈ V := by
  obtain ⟨s, d, u, t, v, rfl⟩ := h.out
  filter_upwards [tight_near u one_pos, t.eventually_all.2 fun g m => tight_near (v g m) one_pos] with p a b
  refine (and_congr_right fun l => ?_).trans (and_congr_left' (le_iff_le_iff_lt_iff_lt.2 (Rigid.lt_iff a)))
  rw [Rigid.eq_left (a.trans_le l)]; exact forall₂_congr fun g m => nn_le_iff ((b g m).le.trans l)

theorem tight_smul (h : Bounded B) (γ : SL(n, ℚ_[ℓ])) : Tendsto (fun p : SL(n, ℚ_[ℓ]) × Pt n => (p.1 • p.2, γ • p.2)) (𝓝 γ ×ˢ 𝓟 B) (tight n) := by
  refine tendsto_comap_iff.2 (tendsto_pi_nhds.2 fun i => NormedAddGroup.tendsto_nhds_zero.2 fun ε p => eventually_prod_principal_iff.2 ?_)
  have : Tendsto (fun d : SL(n, ℚ_[ℓ]) => d i - γ i) (𝓝 γ) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 ((continuous_subtype_val.tendsto γ).apply_nhds i)
  filter_upwards [this.eventually (h.site_small (r := ⟨ε, p.le⟩) p)] with d k z m
  have := k z m
  rwa [map_sub] at this

theorem around_bounded (h : Bounded B) : ∃ V ∈ around B, Affinoid V := by
  suffices ∃ V ∈ around B, Bounded V from let ⟨_, m, b⟩ := this; let ⟨V, a, l⟩ := b.exists_affinoid; ⟨V, mem_of_superset m l, a⟩
  obtain ⟨r, l, c, p, h⟩ := h
  obtain ⟨R, u, l⟩ := exists_between (max_lt l ell_inv_lt)
  have m : {z : Pt n | ‖z.entry‖ ≤ R} ∈ around B := by
    simp only [pi_norm_le_iff_of_nonempty]
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have s := (Slow.analytic (B := B) univ_mem ((analytic _).sub_mem (analytic_entry i j 1) (one_mem _))).map (Φ := fun x => max (x : ℝ) (ℓ : ℝ)⁻¹) (by fun_prop)
    refine (s.lt (fun z m => ?_) u).mono fun z k => (le_max_left ..).trans ((Roots.max_norm _).ge.trans k.le)
    exact (Roots.max_norm _).trans_le (max_le_max_right _ ((z.norm_entry_le i j).trans (h z m).1))
  have F := Local.limits.log (Shtuka.family_base (A := analytic {z : Pt n | ‖z.entry‖ ≤ R}) (Y := {z : Pt n | ‖z.entry‖ ≤ R}) (z := id) fun i j =>
    ⟨⟨R, l, fun z m => by simpa using (z.norm_entry_le i j).trans m⟩, fun a ε p => ⟨_, analytic_entry i j a, by simp [p.le]⟩⟩)
  have s : Slow B (‖Roots.log ·.base‖) := .of_abs m fun ε p => (F.2 ε p).imp fun g k => ⟨k.1, fun z m => norm_toC (g z) ▸ (abs_norm_sub_norm_le ..).trans (k.2 z m)⟩
  exact ⟨_, inter_mem m (s.gt (fun z m => (h z m).2) (half_lt_self p)), R, l, _, half_pos p, fun z m => ⟨m.1, le_of_lt m.2⟩⟩

theorem affinoid_sep (h : Affinoid V) (a : Analytic V g) (b : Analytic V f) (q : ℝ) (l : ∀ z ∈ V, ‖g z‖₊ ≤ ‖f z‖₊ → pw q ≤ ‖f z‖₊) :
    Affinoid {z ∈ V | ‖g z‖₊ ≤ ‖f z‖₊} := by simpa using h.sep b (fun _ : Unit => a) (negPower_pos q) (by simpa)

theorem affinoid_le (h : Affinoid V) (a : Analytic V g) (q : ℚ) : Affinoid {z ∈ V | ‖g z‖₊ ≤ pw q} := by
  simpa using affinoid_sep h a (analytic_const (scalar q)) q (by simp)

theorem affinoid_ge (h : Affinoid V) (a : Analytic V g) (q : ℚ) : Affinoid {z ∈ V | pw q ≤ ‖g z‖₊} := by
  simpa using affinoid_sep h (analytic_const (scalar q)) a q (by simp)

variable (h : Bounded B)
include h

theorem fine_bounded : ∀ᶠ V in fine B, Bounded V := let ⟨_, m, a⟩ := around_bounded h; (fine_subset m).mono fun _ => a.bounded.subset

theorem slow_vertical (k : Vertical w) : Slow B w := by
  obtain ⟨V, m, a⟩ := around_bounded h
  obtain ⟨s, u, v, x, y, c, p, e⟩ := k V a
  exact ((Slow.nef m x).div (.nef m y) ⟨c, p, fun z k => (e z (subset_of_around m k)).2.1⟩).congr (mem_of_superset m fun z m => (e z m).2.2.symm)

theorem slow_form (k a) : Slow B (‖·.form k a‖₊) := .of_max fun q => slow_vertical h (vertical_form k a q)
theorem slow_wall (k l) : Slow B (·.wall k l) := .of_max fun q => slow_vertical h (vertical_wall k l q)
theorem slow_dist (y) : Slow B (‖·.base - y‖₊) := .of_max fun q => slow_vertical h (vertical_dist y q)

theorem around_base {A : Annulus} {μ ν : ℝ} (k : ∀ z ∈ B, z.base ∈ A.set μ) (l : ν < μ) : ∀ᶠ z in around B, z.base ∈ A.set ν :=
  (((slow_dist h _).lt (fun z m => (k z m).1) (by simpa)).mono fun _ => le_of_lt).and <| A.holes.eventually_all.2 fun e i =>
    ((slow_dist h _).gt (fun z m => (k z m).2 e i) (by simpa)).mono fun _ => le_of_lt

theorem fine_factor (k) : ∀ᶠ V in fine B, ∃ i, Above V (·.factor k i) := by
  obtain ⟨c, p, l⟩ := h.le_factor k
  filter_upwards [fine_of (eventually_all.2 fun i => (Slow.of_max fun q => slow_vertical h (vertical_factor k i q)).stays (half_lt_self p))] with V ⟨x, m, s⟩
  exact (l x m).imp fun i l => ⟨_, half_pos p, fun z m => le_of_not_ge fun o => ((s z m i).2 o).not_ge l⟩

theorem fine_ratio : ∀ᶠ V in fine B, ∀ k a b, Above V (‖·.form k b‖₊) → Leading V fun z => z.form k a / z.form k b := eventually_all.2 fun k => by
  filter_upwards [fine_factor h k, fine_bounded h] with V ⟨_, l⟩ h a _ using h.leading_ratio l a

theorem exists_cover {P : Set (Pt n) → Prop} (k : ∀ᶠ V in fine B, P V) :
    ∃ t : Set (Set (Pt n)), t.Finite ∧ (∀ V ∈ t, Affinoid V ∧ P V) ∧ ⋃₀ t ∈ around B ∧ ∀ᶠ W in fine B, ∃ V ∈ t, W ⊆ V := by
  obtain ⟨N, o, k⟩ := fine_iff.1 k
  obtain ⟨Y, y, a⟩ := around_bounded h
  suffices ∃ V : Pt n → Set (Pt n), (range V).Finite ∧ (∀ x ∈ B, Affinoid (V x) ∧ ∀ z ∈ V x, (x, z) ∈ N) ∧ ∀ᶠ p in close B, p.2 ∈ V p.1 by
    obtain ⟨V, f, a, e⟩ := this
    exact ⟨V '' B, f.subset (image_subset_range ..), forall_mem_image.2 fun x m => ⟨(a x m).1, k x m _ (a x m).2⟩,
      (e.and close_mem).mono fun p h => ⟨_, mem_image_of_mem V h.2, h.1⟩, (fine_of e).mono fun W ⟨x, m, l⟩ => ⟨_, mem_image_of_mem V m, l⟩⟩
  apply close_induction o
  · exact ⟨fun _ => Y, finite_range_const, by simp [a], y⟩
  · rintro M N ⟨V, f, a, e⟩ ⟨W, g, b, d⟩
    exact ⟨fun x => V x ∩ W x, (f.image2 (· ∩ ·) g).subset (range_subset_iff.2 fun x => mem_image2_of_mem ⟨x, rfl⟩ ⟨x, rfl⟩),
      fun x m => ⟨(a x m).1.inter (b x m).1, fun z => And.imp ((a x m).2 z) ((b x m).2 z)⟩, e.and d⟩
  · exact fun M N ⟨V, f, a, e⟩ l => ⟨V, f, fun x m => ⟨(a x m).1, fun z k => l _ ((a x m).2 z k) m⟩, e⟩
  intro s g m u v l
  obtain ⟨q, l, r⟩ := exists_btwn l
  obtain ⟨⟨i, l, l'⟩, j, r', r⟩ := And.intro (exists_btwn l) (exists_btwn r)
  refine ⟨fun x => if ‖g x‖₊ ≤ pw q then {z ∈ Y | ‖g z‖₊ ≤ pw j} else {z ∈ Y | pw i ≤ ‖g z‖₊}, finite_range_ite finite_range_const finite_range_const, fun x _ => ?_, ?_⟩
  · dsimp only; split
    exacts [⟨affinoid_le a ⟨s, .of_polys m⟩ j, by grind [Stays]⟩, ⟨affinoid_ge a ⟨s, .of_polys m⟩ i, by grind [Stays]⟩]
  · filter_upwards [mem_map.1 y, close_poly m l', close_poly m r']; grind [Stays]

theorem close_smul {D : Set SL(n, ℚ_[ℓ])} (c : IsCompact D) (o : N ∈ close (D • B)) : ∀ᶠ p in close B, ∀ d ∈ D, (d • p.1, d • p.2) ∈ N := by
  obtain ⟨Y, y, a⟩ := around_bounded h
  suffices Tendsto (fun p : SL(n, ℚ_[ℓ]) × Pt n × Pt n => (p.1 • p.2.1, p.1 • p.2.2)) (𝓟 D ×ˢ close B) (close (D • B)) from
    eventually_prod_principal_iff.1 (eventually_swap_iff.1 (this o))
  refine le_close ((Eventually.prod_mk (mem_principal_self D) close_mem).mono fun p m => smul_mem_smul m.1 m.2) fun s g m u v l => ?_
  refine prod_mono_left _ principal_le_nhdsSet (c.mem_nhdsSet_prod_of_forall fun γ _ => ?_)
  obtain ⟨q, p, l⟩ := exists_between l
  obtain ⟨t, k⟩ := s.exists_comp_mem γ.1 1
  obtain ⟨P, i, Q, j, e⟩ := eventually_prod_iff.1 ((tight_smul a.bounded γ).eventually (tight_near m p.pos))
  filter_upwards [i.prod_mk (close_mem.and ((close_poly (k g m) l).and y))] with ⟨d, x, z⟩ ⟨i, b, s, w⟩
  have e₁ := e i (j (subset_of_around y b))
  have e₂ := e i (j w)
  simp only [Shtuka.translate_one] at s
  exact ⟨fun o => (Rigid.lt_iff (e₂.trans l)).2 (s.1 ((nn_le_iff e₁.le).1 (o.trans p.le))), fun o => (Rigid.lt_iff (e₁.trans l)).2 (s.2 ((nn_le_iff e₂.le).1 (o.trans p.le)))⟩

end SteinbergForms.Leaf.Potential
