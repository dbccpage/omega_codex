import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Defs

noncomputable section
namespace Maass.Legs
open GaussianFoundations Filter Topology Finset MeasureTheory NumberField NumberField.mixedEmbedding
open GaussianFoundations.Ideles hiding Class fine box jumps
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} {s ε : ℝ}

theorem Box.value_affine (H : ExactLine 𝓜) (u : Dial L) {X X' : Marked F L} {a c : F} (p : 0 < s) (m : X a = ⊤) (n : c ≠ 0)
    (h : ∀ b, X' b = X (a + c * b)) : value 𝓜 u X' s 0 = value 𝓜 u X s a := by
  have : #X'.support = #X.support := card_equiv ((Equiv.mulLeft₀ c n).trans (.addLeft a)) fun b => by simp [h b]
  rw [value, value, this, H.step_affine p m n h]

def Box.cylinder (S : Set (mixedSpace F)) : Set (Adele F) := {z | arch z ∈ S ∧ z ∈ Ideles.integral F}

namespace Pattern
open Box
variable (P : Pattern L (mixedSpace F)) {z z' : Adele F} {w : Idele F}

theorem mark_ne_top : P.mark z ≠ ⊤ ↔ P (arch z) ≠ ⊤ ∧ z ∈ Ideles.integral F := by simp [mark, and_comm]

theorem mark_congr (a : arch z' = arch z) (i : z' ∈ Ideles.integral F ↔ z ∈ Ideles.integral F) : P.mark z' = P.mark z := by
  simp only [mark, a, i]

theorem class_mark {C : Class L} (h : ∀ y, C (P y)) (z) : C (P.mark z) := by unfold mark; split; exacts [h _, C.top]

theorem box_mk (H : ExactLine 𝓜) (u : Dial L) (m : P.mark z = ⊤) (p : 0 < s) (x : Idele F) :
    P.box 𝓜 u z x s = value 𝓜 u (P.line x z) s 0 := by
  obtain ⟨⟨_, b, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul (IdeleGroup.principalSubgroup (𝓞 F) F) x
  rw [box, e]
  exact value_affine H u p (by simpa) b.ne_zero fun a => by simp only [line_toFun, zero_add]; exact congrArg _ (site_mul_diag ..)

theorem line_unit (h : w ∈ level F 1) (i : (w.1 - 1) * z ∈ Ideles.integral F) (x) : P.line (x * w) z = P.line x z := by
  obtain ⟨a, n⟩ := mem_level.1 h
  refine Marked.ext (funext fun b => P.mark_congr (by simp [site, a]) ?_)
  rw [← add_mem_cancel_right i, show site (x * w) z b + (w.1 - 1) * z = w.1 * site x z b by simp only [site, Units.val_mul]; ring]
  simp only [mem_integral, map_mul, norm_mul, fun v => (n v).1, one_mul]

theorem box_unit (H : ExactLine 𝓜) (u : Dial L) (m : P.mark z = ⊤) (p : 0 < s) (h : w ∈ level F 1) (i : (w.1 - 1) * z ∈ Ideles.integral F)
    (c : Cl F) : P.box 𝓜 u z (c * w) s = P.box 𝓜 u z c s := by
  induction c using QuotientGroup.induction_on with | H x
  rw [← QuotientGroup.mk_mul, P.box_mk H u m p, P.box_mk H u m p, P.line_unit h i]

theorem box_unit' (H : ExactLine 𝓜) (u : Dial L) (m : P.mark z = ⊤) (p : 0 < s) (h : w ∈ level F 1) (i : ∀ v, fin v w = 1 ∨ ‖ev v z‖ ≤ 1)
    (c : Cl F) : P.box 𝓜 u z (c * w) s = P.box 𝓜 u z c s := P.box_unit H u m p h (fun v => by
  rw [map_mul, map_sub, map_one, norm_mul]
  obtain e | e := i v
  · simp [← fin_eq_ev, e]
  · exact (mul_le_of_le_one_right (norm_nonneg _) e).trans (by simpa using ((mem_level.1 h).2 v).2)) c

theorem box_unitsAt (H : ExactLine 𝓜) (u : Dial L) (m : P.mark z = ⊤) (p : 0 < s) {ℓ : ℕ} {w} (h : w ∈ unitsAt F ℓ)
    (i : ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ‖ev v z‖ ≤ 1) (c : Cl F) : P.box 𝓜 u z (c * w) s = P.box 𝓜 u z c s := by
  obtain ⟨w, ⟨h, e⟩, rfl⟩ := h
  exact P.box_unit' H u m p h (fun v => (em' _).imp (e v) (i v)) c

theorem countable_line : (Set.range fun p : Idele F × Adele F => P.line p.1 p.2).Countable := by
  have := Ideles.countable F
  refine Set.MapsTo.countable_of_injOn (f := fun X : Marked F L => (fun a => (a, X a)) '' {a | X a ≠ ⊤}) ?_ (fun X _ Y _ e => ?_)
    (Set.countable_ofPred_finite_subset (Set.countable_univ.prod P.finite.countable))
  · rintro _ ⟨p, rfl⟩
    refine ⟨(Marked.finite _).image _, Set.image_subset_iff.2 fun a h => ⟨trivial, arch (site p.1 p.2 a), ?_⟩⟩
    simp [mark, (P.mark_ne_top.1 h).2]
  · have k {X Y : Marked F L} (e : (fun a => (a, X a)) '' {a | X a ≠ ⊤} = (fun a => (a, Y a)) '' {a | Y a ≠ ⊤}) (a) (n : X a ≠ ⊤) : Y a = X a := by
      obtain ⟨b, -, h⟩ := e.subset ⟨a, n, rfl⟩
      grind
    refine Marked.ext (funext fun a => ?_)
    have := k e a; have := k e.symm a; grind

def jumps : Set (mixedSpace F) := {y | ∀ᶠ y' in 𝓝 y, P y' = P y}ᶜ

theorem null_jumps : volume P.jumps = 0 := P.steady

theorem null_frontier : volume (frontier {y | P y ≠ ⊤}) = 0 := measure_mono_null (t := P.jumps) (fun y h (n : ∀ᶠ y' in 𝓝 y, P y' = P y) => by
  rw [frontier_eq_closure_inter_closure] at h
  obtain ⟨_, a, b⟩ := ((mem_closure_iff_frequently.1 h.1).and_eventually n).exists
  obtain ⟨_, c, d⟩ := ((mem_closure_iff_frequently.1 h.2).and_eventually n).exists
  exact c ((d.trans b.symm).trans_ne a)) P.null_jumps

def mass : ℝ := volume.real {y | P y ≠ ⊤} / covol F

theorem mass_pos : 0 < P.mass :=
  div_pos (ENNReal.toReal_pos (frequently_ae_iff.1 P.pos) P.bounded.measure_lt_top.ne) (covol_pos F)

theorem card_support (x z) : #(P.line x z).support = (site x z ⁻¹' Box.cylinder {y | P y ≠ ⊤}).ncard := by
  rw [← Set.ncard_coe_finset]; congr with a
  exact Marked.mem_support.trans P.mark_ne_top

theorem card_support_near (p : 0 < ε) : ∀ᶠ x in Ideles.fine F, ∀ z, |inorm x * #(P.line x z).support - P.mass| < ε := by
  have c := isCompact_cylinder P.bounded.isCompact_closure
  have l : Box.cylinder {y | P y ≠ ⊤} ⊆ Box.cylinder (closure {y | P y ≠ ⊤}) := fun _ h => ⟨subset_closure h.1, h.2⟩
  have i : Box.cylinder (interior {y | P y ≠ ⊤}) ⊆ interior (Box.cylinder {y | P y ≠ ⊤}) :=
    interior_maximal (fun _ h => ⟨interior_subset h.1, h.2⟩) ((isOpen_interior.preimage continuous_arch).inter isOpen_integral)
  have a := sites_lt (t := P.mass + ε) c (by
    rw [volume_cylinder measurableSet_closure, Measure.real, measure_closure_of_null_frontier P.null_frontier]; exact lt_add_of_pos_right _ p)
  have b := lt_sites (t := P.mass - ε) c l (lt_of_lt_of_le (by
    rw [Box.cylinder, volume_cylinder measurableSet_interior, Measure.real, measure_interior_of_null_frontier P.null_frontier]
    exact sub_lt_self _ p) (measureReal_mono i (measure_ne_top_of_subset (interior_subset.trans l) c.measure_ne_top)))
  filter_upwards [a, b] with x a b z
  rw [card_support, abs_lt]
  have := mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Set.ncard_le_ncard (Set.preimage_mono l) (finite_sites c x z))) (inorm_pos x).le
  exact ⟨by linarith [b z], by linarith [this.trans_lt (a z)]⟩

theorem tendsto_card_support {ι : Type*} {l : Filter ι} {x : ι → Idele F} (h : Tendsto x l (Ideles.fine F)) (z : ι → Adele F) :
    Tendsto (fun i => inorm (x i) * #(P.line (x i) (z i)).support) l (𝓝 P.mass) :=
  Metric.tendsto_nhds.2 fun _ p => (h.eventually (P.card_support_near p)).mono fun _ h => h _

end Pattern

theorem Box.eventually_class {Q : Cl F → Prop} : (∀ᶠ c in fine F, Q c) ↔ ∀ᶠ x : Idele F in Ideles.fine F, Q x := by
  rw [Ideles.eventually_fine, fine, (atTop_basis.comap _).eventually_iff]
  constructor
  · rintro ⟨t, -, h⟩
    exact ⟨_, Real.exp_pos (-t), fun x l => h (by simpa [inorm_eq_exp] using l)⟩
  · rintro ⟨δ, p, h⟩
    refine ⟨-Real.log δ, trivial, fun c => QuotientGroup.induction_on c fun x l => h x ?_⟩
    rw [inorm_eq_exp, ← Real.le_log_iff_exp_le p, neg_le]; exact l

end Maass.Legs
