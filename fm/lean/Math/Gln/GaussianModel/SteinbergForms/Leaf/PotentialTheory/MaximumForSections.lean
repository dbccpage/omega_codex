import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericCorners
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Main
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Defs

noncomputable section
namespace SteinbergForms.Leaf.Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory Potential Labelled Filter Set
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G)

theorem _root_.SteinbergForms.Leaf.Affinoid.over {V : Set (Pt (m + 1))} (h : Affinoid V) (A : Annulus) : Affinoid {z ∈ V | z.base ∈ A.set 0} := by
  choose g a k using fun e : _ × ℚ => hasAnalyticLeadingTerm₂_drop (h.bounded.leading_tilt e.1) (toC (scalar e.2))
  have nn (e) (z : Pt (m + 1)) := (nn_drop _).trans (nnnorm_discCoordinate e z.base)
  unfold rim at nn
  simp only [Annulus.set, add_zero, sub_zero, mem_ofPred]
  induction A.holes using Finset.cons_induction with
  | empty =>
    convert affinoid_le h (a (A.centre, A.depth)) 0 using 1
    exact sep_ext_iff.2 fun z m => by rw [Rat.cast_zero, negPower_zero, ← (k _ z m).le_iff, nn, div_le_one (negPower_pos _)]; simp
  | cons e _ _ i =>
    convert affinoid_ge i (analytic_mono₂ (a e) (sep_subset ..)) 0 using 1
    ext z; simp only [mem_ofPred, Finset.forall_mem_cons, and_assoc]
    refine and_congr_right fun m => and_congr_right' (and_comm.trans ?_)
    rw [Rat.cast_zero, negPower_zero, ← (k _ z m).ge_iff, nn, one_le_div (negPower_pos _)]

variable {L} in
theorem Fun.IsBoundedByPow.of_cover {φ : L.Fun} {Z Ω Y u w} {r δ : ℝ≥0} {T : Set (Set (Pt (m + 1)))} (h : φ.IsBoundedByPow Z Ω u) (t : T.Finite) (a : ∀ V ∈ T, φ.Near V fun _ => r) (p : 0 < δ)
    (k : ∀ N > 0, ∀ f : Pt (m + 1) → Cl, (∀ z ∈ Ω, ‖f z‖₊ ≤ (u z + δ) ^ N) → (∀ V ∈ T, ∃ g, Analytic V g ∧ ∀ z ∈ V, ‖f z - g z‖₊ ≤ (r + δ) ^ N) → ∀ z ∈ Y, ‖f z‖₊ ≤ w z ^ N) :
    φ.IsBoundedByPow Z Y w := fun ε _ => by
  obtain ⟨s₀, X, l, x, h⟩ := h δ p
  let M (s : Stage) (V) (i : σ) := (analytic (n := m + 1) V).toSubmodule.restrictScalars s.1.int ⊔ below s.1 V fun _ => (r + δ) ^ σ.N i
  obtain ⟨s, o, H⟩ := ((eventually_ge_atTop s₀).and (t.eventually_all.2 fun V i => show ∀ᶠ s in atTop, φ ∈ L.span s (M s V ·) by
    obtain ⟨χ, ⟨s, a⟩, l⟩ := a V i
    obtain ⟨t, X, e, -, l⟩ := l δ p
    rw [univ_subset_iff.1 e, only_univ] at l
    filter_upwards [eventually_ge_atTop s, eventually_ge_atTop t] with u x y
    exact add_sub_cancel χ φ ▸ add_mem (mem_span_mono (span_analytic_le x a) (.of_forall fun _ _ h => Submodule.mem_sup_left ⟨u, h⟩))
      (mem_span_mono (under_le y l) (.of_forall fun _ _ h => Submodule.mem_sup_right h)))).exists
  have : L.only X φ ∈ L.span s fun i => (below s.1 Ω (fun z => (u z + δ) ^ σ.N i) ⊓ ⨅ V ∈ T, M s V i :) := by
    clear a k
    induction T, t using Finite.induction_on with
    | empty => simpa using! under_le o h
    | @insert V _ _ _ i =>
      exact mem_span_mono (mem_span_inf (M := M s V) (i fun V m => H V (.inr m)) (only_mem (H V (.inl rfl)) x)
        ⟨r + δ, by positivity, .of_forall fun _ _ _ h => Submodule.mem_sup_right fun z _ => h z⟩) (.of_forall fun i f h => by rw [iInf_insert]; exact ⟨h.1.1, h.2, h.1.2⟩)
  refine ⟨s, X, l, x, mem_span_mono this ((σ.tendsto_N.eventually_gt_atTop 0).mono fun i o f h z y => (k _ o f h.1 (fun V m => ?_) z y).trans (by gcongr; simp))⟩
  obtain ⟨g, a, e, b, rfl⟩ := Submodule.mem_sup.1 (biInf_le (M s · i) m h.2)
  exact ⟨g, a, by simpa using! b⟩

theorem maximum (v : Vertex m) {A : Annulus} {S W F Y c} (e : A.edges ⊆ S) (f : MvPolynomial.map (Int.castRingHom (ZMod ℓ)) F ≠ 0) (h : Bounded Y) (p : 0 < c)
    (l : Y ⊆ A.zone 0 W c) (C : ℝ≥0) {ε : ℝ} (q : 0 < ε) : ∃ Ω, Bounded Ω ∧ Y ⊆ Ω ∧ (∃ c > 0, Ω ⊆ A.zone 0 W c) ∧ ∀ w : Pt (m + 1) → ℝ≥0,
      (∃ Ψ ∈ v.toric A S W, ∀ z ∈ Ω, w z = pw (-Ψ z)) → ∀ (φ : L.Fun) Z θ, (∀ z ∈ Ω, pw θ ≤ w z) → (∀ V ⊆ Ω, Affinoid V → φ.Near V fun _ => pw θ) →
      φ.IsBoundedByPow Z Ω (C * w ·) → φ.IsBoundedByPow Z (Ω ∩ v.pieces S F) w → φ.IsBoundedByPow Z Y (pw (-ε) * w ·) := by
  classical
  obtain ⟨B, sub, b, c', o, H⟩ := v.rough_le A h W (lg (max 1 C)) p (half_pos q)
  obtain ⟨U, u, top⟩ := around_bounded b
  obtain ⟨T, fin, small, -, cover⟩ := exists_cover b ((fine_subset u).and (W.eventually_all.2 fun l _ => (slow_wall b l.1 l.2).le_or_ge (half_lt_self o.1)))
  obtain ⟨E, pos, H⟩ := H _ cover
  have inner : B ∩ A.zone 0 W c' ⊆ U ∩ A.zone 0 W (c' / 2) := fun z m => ⟨subset_of_around u m.1, m.2.1, fun l i => (half_lt_self o.1).le.trans (m.2.2 l i)⟩
  have mem : Y ⊆ U ∩ A.zone 0 W (c' / 2) := fun z m => inner ⟨sub m, (l m).1, fun t i => o.2.trans ((l m).2 t i)⟩
  refine ⟨_, top.bounded.subset inter_subset_left, mem, ⟨_, half_pos o.1, inter_subset_right⟩, fun w ⟨Ψ, toric, eq⟩ φ Z θ deep near outer piece => ?_⟩
  have one : 1 < pw (-(ε / 2)) := negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simpa)
  have room {x} (h : pw θ ≤ x) : x + (pw (-(ε / 2)) - 1) * pw θ ≤ x * pw (-(ε / 2)) := by grw [h, ← one_add_mul, add_tsub_cancel_of_le one.le, mul_comm]
  refine (outer.either piece (U := U ∩ A.zone 0 W (c' / 2)) (u := fun z => (if z ∈ v.pieces S F then 1 else max 1 C) * w z) fun z m => by
    split; exacts [.inr ⟨⟨m, ‹_›⟩, by simp⟩, .inl ⟨m, by gcongr; simp⟩]).of_cover (δ := (pw (-(ε / 2)) - 1) * pw θ)
      ((fin.image fun V => {z ∈ V | z.base ∈ A.set 0}).sep (· ⊆ U ∩ A.zone 0 W (c' / 2))) (fun _ ⟨⟨V, m, e⟩, l⟩ => near _ l (e ▸ (small V m).1.over A))
      (mul_pos (tsub_pos_of_lt one) (negPower_pos θ)) fun N N₀ g bound an z y => ?_
  replace N₀ : (0 : ℝ) < N := mod_cast N₀
  have le {z t} : lg (max ‖g z‖₊ (pw (-((ε / 2 - θ) * N)))) / N ≤ t ↔ ‖g z‖₊ ≤ pw (-t) ^ N ∧ ε / 2 - θ ≤ t := by
    rw [div_le_iff₀ N₀, log_le_iff_le_powNeg (lt_max_of_lt_right (negPower_pos _)).ne', max_le_iff, negPower_le_negPower, neg_le_neg_iff, mul_le_mul_iff_left₀ N₀, negPower_pow, neg_mul]
  refine (le.1 (H A S F (fun z => lg (max ‖g z‖₊ (pw (-((ε / 2 - θ) * N)))) / N) .rfl e f (fun z => Ψ z + ε / 2 * 1)
    (add_mem toric (Submodule.smul_mem _ (ε / 2) (Submodule.subset_span (.inl rfl)))) (fun V ⟨X, t, k⟩ _ i x hx => ?_) (fun z i => ?_) z ⟨y, l y⟩)).1.trans_eq
      (by rw [eq z (mem y), ← pw_add]; congr 2; ring)
  · obtain ⟨a, u, e⟩ := an _ ⟨⟨X, t, rfl⟩, fun z m => ⟨(small X t).2.1 m.1, m.2, fun l w => ((small X t).2.2 l w).resolve_left (fun h => (h x (k hx)).not_ge ((i hx).2.2 l w)) z m.1⟩⟩
    refine (Rough.of_analytic (analytic_mono₂ u fun z m => ⟨k m, (i m).2.1⟩) (.const (ε / 2 - θ)) N₀ pos).congr (fun z m => ?_) x hx
    refine congrArg (lg · / N) (NNReal.eq (Local.max_of_near (NNReal.coe_le_coe.2 ((e z ⟨k m, (i m).2.1⟩).trans ?_))).symm)
    grw [room le_rfl, ← pw_add, negPower_pow]; exact negPower_anti (by linarith)
  replace i := inner i
  have d := deep z i
  have k := (bound z i).trans (pow_le_pow_left' (room (le_mul_of_one_le_of_le (by split <;> simp) d)) N)
  rw [eq z i] at k d; rw [negPower_le_negPower] at d
  refine ⟨le.2 ⟨k.trans (pow_le_pow_left' ?_ N), by linarith [log_one₂ ▸ log_le_log₂ one_pos (le_max_left 1 C)]⟩, fun m => le.2 ⟨k.trans_eq ?_, by linarith⟩⟩
  · rw [mul_one, neg_add, neg_add, pw_add, pw_add, powNeg_neg_log (by simp), mul_rotate]; gcongr; split <;> simp
  · simp only [m, ite_true, one_mul, mul_one, neg_add, pw_add]

end SteinbergForms.Leaf.Setting
