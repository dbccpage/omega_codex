import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Invariance.Formula
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.MidpointPairing

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Alike
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
open Marks (Term Kind Light shares)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {A : Stage D Z} {h s d e P ξ : ℝ} {z : Z}
  {ω : PrimePlace L} {I : Type*}

theorem nearly_of_remote (C : Motives.Curve D Z) {Q : Z → Prop} (c : IsClosed {z | Q z})
    (h : ∃ᶠ P in atTop, Nearly (window D 1 P) e fun ω => Q (Z.real (ξ - P) * C.frob ω)) : Nearly (onBand Z ξ) e Q := by
  have o := c.isOpen_compl.inter ((isOpen_Ioo (a := ξ) (b := ξ + 1)).preimage Z.continuous_pos)
  have p := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one o fun _ k => Ioo_subset_Icc_self k.2
  have : (onBand Z ξ).real {z | ¬Q z} = Rules.mass (constIndicatorProfile 1 ({z | Q z}ᶜ ∩ Z.pos ⁻¹' Ioo ξ (ξ + 1))) := by
    rw [measureReal_restrict_apply' (band_measurableSet Z ξ)]
    exact (measureReal_congr (ae_eq_set_inter .rfl (Z.measurePreserving_pos.quasiMeasurePreserving.preimage_ae_eq Ioo_ae_eq_Ico.symm))).trans
      (integral_indicator_one o.measurableSet).symm
  refine this.trans_le (le_of_forall_pos_le_add fun η n => ?_)
  obtain ⟨φ, w, l, -⟩ := p.exists_within n
  have zero {z} (k : ¬(¬Q z ∧ Z.pos z ∈ Ioo ξ (ξ + 1))) : φ z = 0 := ((w.le p z).trans_eq (indicator_of_notMem (a := z) k _)).antisymm (w.isOpen.nonneg z)
  have one (z) : φ z ≤ 1 := (w.le p z).trans (indicator_le_self' (by simp) z)
  suffices Rules.mass φ ≤ e by linarith
  refine le_of_tendsto_of_frequently ((C.equidistributed φ w.continuous w.isOpen.compact).comp (tendsto_atTop_add_const_right _ (-ξ) tendsto_id))
    (h.mono fun P k => ?_)
  have i : Integrable (fun ω => φ (Z.real (ξ - P) * C.frob ω)) (window D 1 P) :=
    BddReal.integrable ⟨w.continuous.measurable.comp (C.measurable_frob.const_mul _), 1, fun _ => (abs_of_nonneg (w.isOpen.nonneg _)).trans_le (one _)⟩
  have := (k.imp fun _ q => (zero (·.1 q)).le).integral_le le_rfl zero_le_one fun _ => one _
  simp only [Function.comp, id, ← sub_eq_add_neg, neg_sub]
  rw [tsum_eq_sum (s := Integers.primesIn 1 P), ← Marks.integral_window i]; linarith
  refine fun p n => mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => zero fun m => n (Integers.mem_primesIn.2 ?_)))
  simp [C.pos_frob] at m; constructor <;> linarith

theorem remote {x : Z → I → L.Sub Unit} {N : Z → L.Sub Unit} (cx : ∀ i, Continuous (x · i)) (cN : Continuous N) (l : ∀ z, ∃ H, ∀ i, Light H (N z) (x z i))
    (E : Term I) (p : 0 < d) (q : 0 < e) (r : 0 < s) (ξ η) : ∀ᶠ P in atTop, Nearly (window D 1 P) e fun ω => ∀ z ∈ unitBand Z ξ,
      letI r := redAt ω.2 (D.thick d (η - P) ω); dist (E.eval fun i => r (x z i) ⊔ r (N z)) (r (E.eval fun i => x z i ⊔ N z)) ≤ s := by
  have c (z) : Continuous fun y => E.sum fun i => dist (x y i) (x z i) + dist (N y) (N z) := by
    induction E with
    | leaf i => simp only [Term.sum]; fun_prop
    | sup s t a b | inf s t a b => exact a.add b
  obtain ⟨J, cover⟩ := (Z.isCompact_setOf_pos_mem_Icc ξ (ξ + 1)).elim_finite_subcover _ (fun z => isOpen_lt (c z) (continuous_const (y := s / 3))) fun z _ =>
    mem_iUnion.2 ⟨z, (E.sum_le (c := 0) (by simp)).trans_lt (by simpa)⟩
  choose H l using l
  filter_upwards [Marks.mean_remote (D := D) (HasTotalLengthLeCost.sum (s := J) fun z _ => (Light.tracks (l z) E).hasTotalLengthLeCost_dist_of_tracks) p η 1 (ε := s / 3 * e) (by positivity)] with P k
  refine (Nearly.of_meanLE k (fun _ => by positivity) (by positivity) le_rfl).imp fun ω k y m => ?_
  obtain ⟨z, j, near⟩ := mem_iUnion₂.1 (cover ⟨m.1, m.2.le⟩)
  replace k := (Finset.single_le_sum (fun _ _ => dist_nonneg) j).trans k
  generalize D.thick d (η - P) ω = a at *
  have le (X Y : L.Sub Unit) : dist (redAt ω.2 a X) (redAt ω.2 a Y) ≤ dist X Y := add_le_add (excess_redAt_le ..) (excess_redAt_le ..)
  refine (dist_triangle4 ..).trans ((add_le_add (add_le_add ((E.dist_le _ _).trans ((E.sum_mono fun i => ?_).trans near.le)) k)
    ((le ..).trans ((E.dist_le _ _).trans ((E.sum_mono fun i => ?_).trans near.le)))).trans (by linarith))
  · grw [dist_sup_sup, le, le]
  · grw [dist_comm, dist_sup_sup]

theorem dist_sup_red {v : L.Place} {a S} {U V : (Loc v a).Sub Unit} {X : L.Sub Unit} (u : On S U) (w : On S V) (x : On Sᶜ X) :
    dist (U ⊔ redAt v a X) (V ⊔ redAt v a X) = dist U V * (1 - rk X) := by
  have e {U : (Loc v a).Sub Unit} (o : On S U) := rk_inf_redAt o x ▸ rk_sup_add_inf U (redAt v a X)
  rw [dist_eq_rk, dist_eq_rk, ← sup_sup_distrib_right, ← inf_sup_redAt u w x]; linarith [e ((On S).sup u w), e ((On S).inf u w)]

theorem near_cell (o : A.At ω) (m : h ∈ Icc A.R⁻¹ A.R) (k : s ∈ Icc 0 h) (z) :
    dist (A.red (A.R ^ 2)⁻¹ z ω (A.K s (z * A.C.frob ω))) (A.red _ z ω (A.K s z)) ≤ 4 * A.ε * (h * A.μ) := by
  have := A.R_pos; have := A.μ'_pos; have := A.μ_pos; have := A.ε_pos; have l := k.2.trans m.2; have := k.1.trans k.2
  have p : 0 < (A.R ^ 2)⁻¹ := by positivity
  have e : (A.R ^ 2)⁻¹ ≤ A.ε * h := by grw [← m.1, ← A.inv_le]; field_simp; rfl
  obtain ⟨V, a, b, r⟩ : ∃ V, A.red (A.R ^ 2)⁻¹ z ω (A.K s (z * A.C.frob ω)) ≤ V ∧ A.red _ z ω (A.K s z) ≤ V ∧ rk V ≤ 1 - s * A.μ + 2 * (A.ε * h * A.μ) := by
    obtain c | c := le_total s (A.R ^ 2)⁻¹
    · exact ⟨⊤, le_top, le_top, by grw [c, e]; simp; linarith [show 0 ≤ A.ε * h * A.μ by positivity]⟩
    refine ⟨_, (redAt _ _).mono (A.K_le_K' (sub_nonneg.2 c) (by linarith) l _),
      by simpa only [pow_one] using (o.crosses (sub_nonneg.2 c) p (by simp) l z 1).le o.regular (Marks.thick_pos o.1 p _), ?_⟩
    rw [Spec.rk_eq, A.rk_K' (sub_nonneg.2 c) (by linarith)]
    linarith [mul_le_mul_of_nonneg_left A.μ_le k.1, show (A.R ^ 2)⁻¹ * A.μ' ≤ A.ε * h * A.μ by grw [e, A.μ'_le],
      show A.ε * s * A.μ' ≤ A.ε * h * A.μ by grw [k.2, A.μ'_le]]
  grw [dist_triangle_right _ _ V, dist_of_le a, dist_of_le b]; simp only [Spec.rk_eq, A.rk_K k.1 l]; linarith

theorem near_average {τ r X} (l : A.Level τ r X) (f : A.R ^ 7 ≤ exp ξ) :
    Nearly (onBand Z ξ) (2 * A.ε) fun z => dist (X ⊔ A.K A.R⁻¹ z) (A.Y z τ ⊔ A.K A.R⁻¹ z) ≤ 6 * A.ε * (A.R⁻¹ * A.μ) := by
  have p := inv_pos.2 A.R_pos; have := A.μ_pos; have := A.R_pos; have := A.ε_pos
  have u : A.R⁻¹ ≤ A.R := by linarith [A.inv_le, A.small, A.big]
  refine (((l.under le_rfl (by grw [← f]; field_simp; rfl) (one_le_exp_iff.1 ((one_le_pow₀ A.one_le_R).trans f))).and (l.rk_eq f)).and
    (l.le_share ξ ⟨le_rfl, u⟩)).mono_ae (by nlinarith [A.small]) (ae_restrict_of_forall_mem (band_measurableSet Z ξ) fun z m ⟨⟨a, b⟩, c⟩ => ?_)
  specialize c (A.mem_free (by grw [← m.1, ← f]; exact A.le_pow 7))
  have y := A.share_on (z := z) p u (A.on_Y z τ)
  rw [share, A.rk_K p.le u, sub_sub_cancel, exc] at c y
  rw [le_div_iff₀ (by positivity)] at c; rw [div_eq_iff (by positivity)] at y
  have t := (excess_triangle₄ ..).trans (add_le_add a (excess_sup_right_le _ (A.K A.R⁻¹ z) _))
  rw [excess_of_ge₂ (A.K_le_K' p.le le_rfl u z), A.rk_K p.le u, A.rk_K' p.le u, sup_comm] at t
  grw [dist_eq_two_mul_excess, excess_sup_le₂, excess_eq_zero₂.2 le_sup_right]
  linear_combination 2 * t + c + y + A.R⁻¹ * A.μ * le_of_abs_le b + 2 * A.R⁻¹ * A.μ_le + 4 * A.ε * A.R⁻¹ * A.μ'_le

variable (A) in
structure Square where
  h : ℝ
  thick : h ∈ Icc A.R⁻¹ A.R
  (τ r s : ℕ → ℝ)
  (X y : ℕ → L.Sub Unit)
  level (k) : A.Level (τ k) (r k) (X k)
  neutral (k) : Neutral (y k)
  lies (k) : On A.S (y k)
  mem (k) : s k ∈ Icc 0 h

namespace Square
variable (B : Square A)

theorem exists_copy (A : Stage D Z) : ∃ ϖ : Equiv.Perm Site, (∀ s ∈ A.S, ϖ s = s) ∧ Disjoint (A.C.sites ∪ A.S) (ϖ '' A.C.sites) :=
  GaussianFoundations.exists_copy A.countable A.C.countable (A.C.countable.union A.countable) A.disjoint

def second (A : Stage D Z) : Emb L L := perm (exists_copy A).choose

theorem second_eq {y : L.Sub Unit} (o : On A.S y) : second A y = y := On.fixed o (exists_copy A).choose_spec.1

theorem on_second (h z) : On (A.C.sites ∪ A.S)ᶜ (second A (A.K h z)) :=
  On.mono (On.image (A.C.on_K ..) _) (exists_copy A).choose_spec.2.subset_compl_left

theorem on_second' {X : L.Sub Unit} (o : On (A.C.sites ∪ A.S) X) : On A.C.sitesᶜ (second A X) := On.mono (On.image o _) <| by
  rintro _ ⟨s, m | m, rfl⟩ k
  · exact disjoint_left.1 (exists_copy A).choose_spec.2 (.inl k) ⟨s, m, rfl⟩
  · exact disjoint_left.1 A.disjoint m ((exists_copy A).choose_spec.1 s m ▸ k)

theorem on_K (h z) : On (A.C.sites ∪ A.S) (A.K h z) := On.mono (A.C.on_K ..) subset_union_left
theorem indep (h s z z') : Indep (A.K h z) (second A (A.K s z')) := ⟨_, on_K .., on_second ..⟩

variable (A) in
def N (h : ℝ) (z : Z) : L.Sub Unit := A.K h z ⊔ second A (A.K A.R⁻¹ z)

theorem thin : A.R⁻¹ ∈ Icc 0 A.R := ⟨(inv_pos.2 A.R_pos).le, by linarith [A.inv_le, A.small, A.big]⟩

theorem rk_N (p : 0 ≤ h) (l : h ≤ A.R) (z) : 1 - rk (N A h z) = h * A.μ * (A.R⁻¹ * A.μ) := by
  have := rk_sup_add_inf (A.K h z) (second A (A.K A.R⁻¹ z))
  rw [(indep ..).rk_inf, Emb.rk_eq, A.rk_K p l, A.rk_K thin.1 thin.2] at this; rw [N]; linarith

theorem ht_N (p : 0 ≤ h) (l : h ≤ A.R) (z) : Bdl (N A h z) ∧ ht (N A h z) ≤ 2 * A.R ^ 3 * exp (Z.pos z - A.t) * (1 - rk (N A h z)) := by
  obtain ⟨a, a'⟩ := A.ht_K p l z; obtain ⟨b, b'⟩ := A.ht_K (thin (A := A)).1 thin.2 z
  have c : Bdl (second A (A.K A.R⁻¹ z)) := by simpa [second]
  have k := (cost_lengthBound_sup a c).nonneg; have := A.μ_pos; have := A.R_pos
  rw [(indep ..).ht_inf a c, Emb.rk_eq, show ht (second A (A.K A.R⁻¹ z)) = _ from ht_perm _ b, A.rk_K p l, A.rk_K thin.1 thin.2] at k
  exact ⟨Bdl.sup a c, by rw [rk_N p l, N]; linear_combination k + A.R⁻¹ * A.μ * a' + h * A.μ * b'⟩

theorem near_N (o : A.At ω) (m : h ∈ Icc A.R⁻¹ A.R) (k : s ∈ Icc 0 h) (z) :
    dist (A.red (A.R ^ 2)⁻¹ z ω (N A s (z * A.C.frob ω))) (A.red _ z ω (N A s z)) ≤ 8 * A.ε * (h * A.μ * (A.R⁻¹ * A.μ)) := by
  have := A.μ_pos; have := A.R_pos; have := A.ε_pos
  have a := near_cell o m k z; have b := near_cell o ⟨le_rfl, thin.2⟩ ⟨thin.1, le_rfl⟩ z
  rw [← (perm (exists_copy A).choose).isometry.dist_eq, perm_redAt, perm_redAt] at b
  simp only [Stage.red, N, redAt_sup_indep (indep ..)] at a ⊢
  refine (dist_triangle _ (redAt _ _ (A.K s z) ⊔ redAt _ _ (second A (A.K A.R⁻¹ (z * A.C.frob ω)))) _).trans ?_
  rw [dist_sup_red (on_redAt (on_K ..)) (on_redAt (on_K ..)) (on_second ..), sup_comm, sup_comm (redAt _ _ (A.K s z)),
    dist_sup_red (on_redAt (on_second ..)) (on_redAt (on_second ..)) (by rw [compl_compl]; exact on_K ..), Emb.rk_eq, A.rk_K k.1 (k.2.trans m.2),
    A.rk_K thin.1 thin.2, sub_sub_cancel, sub_sub_cancel, second]
  have := k.1.trans k.2
  grw [a, k.2, b]; linarith

theorem pos : 0 < B.h := (inv_pos.2 A.R_pos).trans_le B.thick.1

def onCell (z : Z) : Kind × ℕ → L.Sub Unit := inputs (fun k => A.Y z (B.τ k)) B.X B.y fun k => A.K (B.s k) z

def leaves (z : Z) : Kind × ℕ → L.Sub Unit := inputs (fun k => second A (B.X k)) B.X B.y fun k => A.K (B.s k) z

def rank (E : Term (Kind × ℕ)) (z : Z) : ℝ := shares (N A B.h z) (B.leaves z) E

theorem remove (f : A.R ^ 7 ≤ exp ξ) (E : Term _) :
    Nearly (onBand Z ξ) (E.size * (2 * A.ε)) fun z => |B.rank E z - shares (A.K B.h z) (B.onCell z) E| ≤ E.size * (6 * A.ε) := by
  have := A.μ_pos; have := A.R_pos; have := A.ε_pos; have p := B.pos
  have lies {y : L.Sub Unit} (o : On A.S y) : On (A.C.sites ∪ A.S) y := On.mono o subset_union_right
  refine (nearly_all (Q := fun i z => dist (B.leaves z i ⊔ N A B.h z) (B.onCell z i ⊔ N A B.h z) ≤ 6 * A.ε * (A.R⁻¹ * A.μ) * (B.h * A.μ)) ?_ E).imp fun z k => ?_
  · rintro ⟨_ | _ | _ | _, k⟩
    · refine (near_average (B.level k) f).imp fun z n => ?_
      have i {X : L.Sub Unit} (o : On (A.C.sites ∪ A.S) X) : Indep (second A (X ⊔ A.K A.R⁻¹ z)) (A.K B.h z) :=
        Indep.symm ⟨_, A.C.on_K .., on_second' ((On _).sup o (on_K ..))⟩
      have e := Marks.dist_sup_indep (i (B.level k).on) (i (lies (A.on_Y z (B.τ k))))
      rw [(second A).isometry.dist_eq, A.rk_K p.le B.thick.2, sub_sub_cancel] at e
      grw [← n, ← e]; simp [leaves, onCell, N, second_eq (A.on_Y ..), sup_assoc, sup_comm (A.K B.h z)]
    all_goals exact .of_forall (fun _ => (dist_self _).trans_le (by positivity)) (by positivity)
  rw [← Marks.shares_sup (x := B.onCell z) (by rintro ⟨_ | _ | _ | _, k⟩; exacts [lies (A.on_Y ..), (B.level k).on, lies (B.lies k), on_K ..]) (on_K ..)
    (on_second A.R⁻¹ z) (by rw [Emb.rk_eq, A.rk_K thin.1 thin.2]; exact sub_lt_self _ (by positivity)), ← N, rank, shares, shares, ← sub_div,
    sub_sub_sub_cancel_right, rk_N p.le B.thick.2, abs_div, abs_of_pos (a := _ * _) (by positivity)]
  grw [abs_rk_sub_le, E.dist_le, k.sum_le]; field_simp; rfl

theorem light (z i) : Light (A.R ^ 4 * exp (-A.t) + 2 * A.R ^ 3 * exp (Z.pos z - A.t)) (N A B.h z) (B.leaves z i) := by
  have := A.R_pos; have := A.μ_pos
  obtain ⟨b, t⟩ := ht_N B.pos.le B.thick.2 z
  obtain ⟨_ | _ | _ | _, k⟩ := i
  · have x := (B.level k).trimmed
    refine .of_trimmed ⟨by simpa [leaves, second] using x.1, fun {Y} y l => ?_⟩ (by positivity) b t
    simpa [leaves, second, ht_perm _ y, ht_perm _ x.1] using x.2 (Y := perm (exists_copy A).choose⁻¹ Y) (by simpa)
      (by simpa [leaves, second] using (perm (exists_copy A).choose⁻¹).mono l)
  · exact .of_trimmed (B.level k).trimmed (by positivity) b t
  · exact .of_indep ⟨_, B.lies k, (On _).sup (A.on_K ..) (On.mono (on_second ..) (by simp))⟩ (B.neutral k).1 b ((B.neutral k).2.trans_le (by positivity)) t
  · obtain ⟨c, u⟩ := ht_N (B.mem k).1 ((B.mem k).2.trans B.thick.2) z
    have l := A.K_anti (B.mem k).1 (B.mem k).2 B.thick.2 z
    have : Light (A.R ^ 4 * exp (-A.t) + 2 * A.R ^ 3 * exp (Z.pos z - A.t)) (N A B.h z) (N A (B.s k) z) :=
      (Light.of_le (sup_le_sup_right l _) c (u.trans (by unfold N; gcongr))).mono (le_add_of_nonneg_left (by positivity))
    simpa only [Light, leaves, inputs, N, redAt_sup_indep (indep ..), sup_assoc, sup_left_comm _ (A.K B.h z), sup_left_comm _ (redAt _ _ (A.K B.h z)),
      sup_idem] using this

theorem near_leaves (o : A.At ω) (z i) : letI r := A.red (A.R ^ 2)⁻¹ z ω
    dist (r (B.leaves (z * A.C.frob ω) i) ⊔ r (N A B.h (z * A.C.frob ω))) (r (B.leaves z i) ⊔ r (N A B.h z)) ≤ 8 * A.ε * (B.h * A.μ * (A.R⁻¹ * A.μ)) := by
  obtain ⟨_ | _ | _ | _, k⟩ := i
  iterate 3 exact (dist_sup_sup ..).trans (by simpa only [leaves, inputs, dist_self, zero_add] using near_N o B.thick ⟨B.pos.le, le_rfl⟩ z)
  simpa only [Stage.red, leaves, inputs, N, redAt_sup_indep (indep ..), ← sup_assoc,
    sup_of_le_left ((redAt _ _).mono (A.K_anti (B.mem k).1 (B.mem k).2 B.thick.2 _))] using near_N o B.thick (B.mem k) z

theorem continuous_N : Continuous (N A B.h) :=
  (A.uniformContinuous_K B.pos.le B.thick.2).continuous.sup ((second A).isometry.continuous.comp (A.uniformContinuous_K thin.1 thin.2).continuous)

theorem continuous_leaves (i) : Continuous (B.leaves · i) := by
  obtain ⟨_ | _ | _ | _, k⟩ := i
  iterate 3 (simp only [leaves, inputs]; exact continuous_const)
  exact (A.uniformContinuous_K (B.mem k).1 ((B.mem k).2.trans B.thick.2)).continuous

theorem continuous_rank (E) : Continuous (B.rank E) := by
  have := B.continuous_N
  have : Continuous fun z => E.eval (B.leaves z · ⊔ N A B.h z) := by
    induction E with
    | leaf i => exact (B.continuous_leaves i).sup this
    | sup s t a b => exact a.sup b
    | inf s t a b => exact a.inf b
  unfold rank shares; simp only [rk_N B.pos.le B.thick.2]; fun_prop

theorem compare (f : A.R ^ 10 ≤ exp ξ) (E : Term _) : ∀ᶠ P in atTop, Nearly (window D 1 P) (2 * A.ε) fun ω =>
    |B.rank E (Z.real (ξ - P) * A.C.frob ω) - B.rank E (Z.real (ξ - P))| ≤ E.size * (10 * A.ε) := by
  have := A.μ_pos; have := A.R_pos; have := A.ε_pos; have p := B.pos; have := E.size_pos
  have d : 0 < (A.R ^ 2)⁻¹ := by positivity
  have q : 0 < E.size * A.ε * (B.h * A.μ * (A.R⁻¹ * A.μ)) := by positivity
  filter_upwards [remote (D := D) B.continuous_leaves B.continuous_N (fun z => ⟨_, B.light z⟩) E d A.ε_pos q ξ (ξ - A.t), eventually_ge_atTop ξ,
    tendsto_exp_atTop.eventually_ge_atTop A.R] with P high l far
  rw [show ξ - A.t - P = Z.pos (Z.real (ξ - P)) - A.t by simp [sub_right_comm]] at high
  have low := Nearly.of_meanLE (ε := A.ε) (Marks.mean_thick (D := D) (Light.tracks (B.light (Z.real (ξ - P))) E).hasTotalLengthLeCost_dist_of_tracks d (Z.pos (Z.real (ξ - P)) - A.t) 1 P)
    (fun _ => dist_nonneg) q (by
      have : exp (ξ - P - A.t) ≤ exp (-A.t) := by gcongr; linarith
      rw [rk_N p.le B.thick.2, Z.pos_real, mul_assoc _ _ (exp P), ← exp_add, show ξ - P - A.t + P = ξ + -A.t by ring, exp_add]
      grw [this, ← f]; field_simp; grw [← A.inv_le]; field_simp; linarith [A.gap 1 3, A.big])
  refine (high.and low).mono_ae (by linarith) ?_
  filter_upwards [A.ae_window far, Marks.ae_window (Q := fun ω => log ω.1 ∈ Ico P (P + 1)) fun _ m => .of_forall fun _ => m] with ω o m ⟨a, b⟩
  specialize a (Z.real (ξ - P) * A.C.frob ω) (by simp [unitBand, A.C.pos_frob]; constructor <;> linarith [m.1, m.2])
  have k := (Marks.abs_rk_sub_le_of (redAt _ _) ((E.dist_le _ _).trans (E.sum_le (B.near_leaves o (Z.real (ξ - P)))))).trans (add_le_add (add_le_add a b) le_rfl)
  have r (z) := (sub_sub_cancel 1 (rk (N A B.h z))).symm.trans (congrArg _ (rk_N p.le B.thick.2 z))
  simp only [rank, shares, r, sub_sub_cancel]
  grw [← sub_div, sub_sub_sub_cancel_right, abs_div, k, abs_of_pos (by positivity)]; field_simp; norm_num

theorem exists_share (E : Term _) : ∃ a, ∀ ξ, A.R ^ 10 ≤ exp ξ →
    Nearly (onBand Z ξ) (E.size * (4 * A.ε)) fun z => |shares (A.K B.h z) (B.onCell z) E - a| ≤ E.size * (17 * A.ε) := by
  obtain ⟨a, -, c⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_mapClusterPt (f := atBot) (u := fun t => B.rank E (Z.real t))
    (tendsto_principal.2 (.of_forall fun t => by rw [rank, shares_eq]; exact ⟨share_nonneg .., share_le_one ..⟩))
  have one := mul_le_mul_of_nonneg_right E.one_le_size A.ε_pos.le
  refine ⟨a, fun ξ f => ?_⟩
  have near : ∃ᶠ P in atTop, |B.rank E (Z.real (ξ - P)) - a| ≤ A.ε := frequently_atTop.2 fun P =>
    let ⟨t, l, k⟩ := frequently_atBot.1 (c.frequently (Metric.closedBall_mem_nhds a A.ε_pos)) (ξ - P); ⟨ξ - t, by linarith, by rw [sub_sub_cancel]; exact k⟩
  have := B.continuous_rank E
  refine ((nearly_of_remote (ξ := ξ) (Q := fun z => |B.rank E z - a| ≤ E.size * (11 * A.ε)) A.C.toCurve (isClosed_le (by fun_prop) continuous_const)
    ((near.and_eventually (B.compare f E)).mono fun P k => k.2.imp fun ω l => (abs_sub_le ..).trans ((add_le_add l k.1).trans (by linarith)))).and
    (B.remove ((A.pow_le 7 10).trans f) E)).mono (by linarith) fun z k => ?_
  rw [abs_le]; constructor <;> linarith [abs_le.1 k.1, abs_le.1 k.2]

end GaussianFoundations.SlidingFunctions.Cells.Alike.Square
