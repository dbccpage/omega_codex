import Gln.GaussianModel.SteinbergForms.Leaf.Lists.Defs
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.LabelledJetsOnChart

noncomputable section

namespace SteinbergForms.Leaf.Grids

open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite Setting Filling.Cells
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop hiding power
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Local (p_pos p_rpow_pos p_rpow_le)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {Γ G ι : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K n Γ G} {k : Leaf.Stage} {P : Set (Pt n)} {Z : ι → Pt n → Cl} {u d d' : ι → ℝ}
  {Y : Set G} {S T T' : Set Site} {s t c c' : ℝ} {φ : L.Fun}

variable (P Z u d t) in
def deeper : Set (Pt n) := depths P Z fun i => u i + t / d i

theorem depths_anti {v} (l : ∀ i, u i ≤ v i) : depths P Z v ⊆ depths P Z u := fun _ h => ⟨h.1, fun i => (h.2 i).trans (by simpa using l i)⟩

variable [Fintype ι]

theorem wt_deeper (J) : wt (fun i => u i + t / d i) J - wt u J = t * ∑ i, J i / d i := by
  simp [wt, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_comm_div]

theorem grows_exponents (p : ∀ i, 0 < d i) {V w} (h : ∀ z ∈ V, ∃ t ≤ 0, w z = pw t ∧ z ∈ deeper P Z u d t) : Grows Z u (fun i : σ => exponents d (σ.N i)) V w := by
  intro i J j z m
  obtain ⟨t, l, e, k⟩ := h z m
  grw [e, ← NNReal.coe_pow, negPower_pow, ← negPower_anti (mul_le_mul_of_nonpos_left ((mem_exponents p).1 j).le l), ← wt_deeper (u := 0), power_coe]
  simp only [show wt 0 J = 0 by simp [wt], sub_zero, ← power_rpow, power]; gcongr with a
  grw [show ‖Z a z‖ ≤ _ from k.2 a, ← Real.rpow_add p_pos]; simp

variable (L k P Z u Y T) in
abbrev Round (d : ι → ℝ) (c : ℝ) := Reader L k P Z u (fun i : σ => exponents d (σ.N i)) (fun i : σ => exponents d (σ.N i)) Y Y T c c

namespace Round
variable (R : Round L k P Z u Y T d c)

theorem read_copy {g : Equiv.Perm Site} (h φ) (f : ∀ s ∈ T, g s = s) : R.read ((L.copy g h).map φ) = g • R.read φ := by
  obtain ⟨_, _, C, q, o, -, e⟩ := R.packed
  simp [e, Pack.read_apply, Setting.read_copy, Finset.smul_sum, (o _).1.fixed f]

variable (p : ∀ i, 0 < d i) (o : 0 ≤ u)
include p o

theorem cauchy (l : 0 ≤ t) (a : φ.Analytic P) (h : Low φ Y (deeper P Z u d t) s) : Deep (s - t) (R.core * R.read φ) :=
  R.deep_core (fun i => add_nonneg (o i) (div_nonneg l (p i).le)) (fun i J j => by grw [wt_deeper, (mem_exponents p).1 j]) a h

theorem rest (l : 0 ≤ t) (a : φ.Analytic P) (h : Low φ Y (depths P Z u) s) : Low (φ - op (R.read φ) • R.lift) Y (deeper P Z u d t) (s + t) :=
  R.taylor o o (fun i J j => .inl (by grw [wt_deeper, add_sub_cancel_left, not_lt.1 ((mem_exponents p).not.1 j)])) a h h

theorem through (R' : Round L k P Z u Y T d' c') (l : ∀ i, d' i ∈ Ioo 0 (d i)) (a : φ.Analytic P) :
    R'.core * R'.read R.lift * R.read φ = R'.core * R'.read φ := by
  obtain ⟨q, b, q₀, q₁⟩ := (((eventually_all.2 fun i => eventually_ge_nhds ((div_lt_one (p i)).2 (l i).2)).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsLT one_pos)).exists
  obtain ⟨C, h⟩ := φ.exists_le
  obtain ⟨s, e⟩ := Curve.exists_eq_negPower (add_pos_of_right one_pos C)
  refine (sub_eq_zero.1 (Bop.ext (SteinbergRankThree.Divisible.eq_zero fun θ => norm_le_iff.1 ?_))).symm
  obtain ⟨t, z, big⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.const_mul_atTop (sub_pos.2 q₁)).eventually_ge_atTop (θ - s))).exists
  refine ((R'.cauchy (fun i => (l i).1) o (mul_nonneg q₀.le z) (a.sub ((R.analytic P).smul _)) ((R.rest p o z a
    (h.mono (subset_univ _) (subset_univ _) fun _ _ => le_self_add.trans_eq e)).of_le .rfl (depths_anti fun i => ?_) le_rfl)).mono
    (by dsimp at big; linarith)).of_eq (by simp [mul_sub, mul_assoc])
  rw [add_le_add_iff_left, div_le_div_iff₀ (p i) (l i).1]; nlinarith [(div_le_iff₀ (p i)).1 (b i)]

end Round

theorem jet_of_rounds {ρ : ι → Pt n → ℝ≥0} {η B : ℝ} {e π : Bop K} (p : ∀ i, 0 < d i) (o : 0 ≤ u) (η₀ : 0 ≤ η)
    (key : ∀ z ∈ P, ∀ i, ∀ x ≤ |B| / d i, ρ i z ≤ pw (η / d i + x) ↔ ‖Z i z‖ ≤ (ℓ : ℝ) ^ (-(u i + x)))
    (H : ∀ d' : ι → ℝ, (∀ i, d' i ∈ Ioc 0 (d i)) → Nonempty (Round L k P Z u Y T' d' (c * ∏ i, d' i))) (sites : L.sites ⊆ T') (sub : T' ⊆ S)
    (count : S.Countable) (le : S ⊆ T) (room : (T \ S).Infinite) (he : IsProj e) (hπ : IsProj π) (oe : e.On (S \ T')) (oπ : π.On S)
    (r : π.rank = e.rank * ((L.cut k.2 Y).rank * (c * ∏ i, d i))) : Nonempty (L.Jet P ρ d η B Y T e π) := by
  obtain ⟨R⟩ := H d fun i => ⟨p i, le_rfl⟩
  have off : e.On T'ᶜ := oe.mono fun _ => And.right
  have comm {x : Bop K} (h : x.On T') := off.commute h disjoint_compl_left
  obtain ⟨v, w, ov, dv, dw, vw, wv, ve⟩ : ∃ v w : Bop K, v.On T ∧ Deep 0 v ∧ Deep 0 w ∧ v * w = π ∧ w * v = e * R.jets ∧ v * (e * R.jets) = v := by
    obtain ⟨v, w, dv, dw, a, b, c, -⟩ := hπ.exists_equiv (he.mul R.proj_jets (comm R.on_jets)) (by rw [off.rank_mul R.on_jets disjoint_compl_left, R.rank_jets, r])
    obtain ⟨g, f, h⟩ := exists_perm_on (fun _ : Unit => v) count le room
    have x := ((oe.mono sdiff_subset).mul (R.on_jets.mono sub)).fixed f
    exact ⟨g • v, g • w, h (), dv.perm g, dw.perm g, by rw [← smul_mul', a, oπ.fixed f], by rw [← smul_mul', b, x], by rw [← x, ← smul_mul', c]⟩
  have πv : π * v = v := by rw [← vw, mul_assoc, wv, ve]
  replace ve : v * e = v := by rw [← ve, (comm R.on_jets).eq, mul_assoc, mul_assoc, he.idem]
  have back (φ) : w * (v * R.read φ) = e * R.read φ := by rw [← mul_assoc, wv, mul_assoc, R.jets_read]
  have root {x : ℝ≥0} {d t : ℝ} (p : 0 < d) : x ^ d ≤ pw t ↔ x ≤ pw (t / d) := by rw [← NNReal.le_rpow_inv_iff p, negPower_rpow, div_eq_mul_inv]
  have eq {t} (l : t ≤ |B|) : core P ρ d (η + t) = deeper P Z u d t :=
    sep_ext_iff.2 fun z m => forall_congr' fun i => by rw [root (p i), add_div, key z m i _ (by have := p i; gcongr)]
  have eq₀ : core P ρ d η = depths P Z u := by simpa [deeper] using eq (abs_nonneg B)
  refine ⟨v • R.read, fun φ => by simp [← mul_assoc, πv], fun l h => (ov.mono l).mul (R.on_read (sub.trans (le.trans l)) h), fun φ h => ?_, fun h φ f => ?_,
    ⟨he, off.mono (compl_subset_compl.2 sites)⟩, fun φ => by simp [R.read_left φ off, ← mul_assoc, ve], fun {φ r} h => ?_,
    fun {φ s t} l E ⟨χ, a, (n : Low ..)⟩ h b => ?_, fun {d'} l => ?_⟩
  · simp [R.read_left φ (h.mono (compl_subset_compl.2 (sub.trans le))), (ov.commute h disjoint_compl_right).left_comm]
  · simp [R.read_copy h φ fun s m => f s (le (sub m)), ov.fixed f]
  · refine le_of_forall_gt_imp_ge_of_dense fun _ l => ?_
    obtain ⟨t, rfl⟩ := Curve.exists_eq_negPower l.pos
    exact deep_iff_power.1 (dv.mul (R.deep (h.mono inter_subset_left eq₀.ge fun _ _ => l.le)))
  · rw [eq₀] at h; rw [eq (l.2.trans (le_abs_self B))]
    replace b : Deep (s + t) (R.read χ) := (((dw.mul (θ := s + t) (deep_iff_power.2 b)).of_eq (back φ)).sub
      (R.deep (n.of_le (subset_univ _) (sep_subset ..) le_rfl))).of_eq (by simp [← R.read_left φ off, E])
    have one : Low R.lift univ (deeper P Z u d t) 0 := R.lift_le <| grows_exponents p fun z m =>
      ⟨0, le_rfl, rfl, depths_anti (fun i => by simpa using div_nonneg l.1 (p i).le) m⟩
    simpa using (n.of_le (V := deeper P Z u d t) (subset_univ _) (sep_subset ..) le_rfl).add ((R.rest (s := s) p o l.1 a
      (by simpa using h.sub (n.of_le (subset_univ _) (sep_subset ..) (by linarith [l.1])))).add ((one.mul_deep b).of_le (subset_univ _) .rfl))
  obtain ⟨R'⟩ := H d' fun i => Ioo_subset_Ioc_self (l i)
  have p' (i) := (l i).1
  have thin {χ} := R.through (φ := χ) p o R' l
  have dB : Deep 0 (R'.core * R'.read R.lift) := R'.proj_core.deep.mul (R'.deep (t := 0) ((R.lift_le <| grows_exponents (P := P) (V := depths P Z u) p fun z m =>
    ⟨0, le_rfl, rfl, by simpa [deeper]⟩).mono (subset_univ _) .rfl fun _ _ => le_rfl))
  have oB := comm (R'.on_core.mul (R'.on_read .rfl R.on_lift))
  have cB : R'.core * (R'.core * R'.read R.lift) = R'.core * R'.read R.lift := by rw [← mul_assoc, R'.proj_core.idem]
  generalize R'.core * R'.read R.lift = b at thin dB oB cB
  have dA : Deep 0 (R.read R'.lift) := R.deep ((R'.lift_le <| grows_exponents (P := P) (V := depths P Z u) p' fun z m =>
    ⟨0, le_rfl, rfl, by simpa [deeper]⟩).mono (subset_univ _) .rfl fun _ _ => le_rfl)
  replace thin {χ : L.Fun} (a : χ.Analytic P) : e * b * w * (v * R.read χ) = e * (R'.core * R'.read χ) := by
    rw [mul_assoc, back, oB.symm.mul_mul_mul_comm, he.idem, thin a]
  have yx := thin (R'.analytic P)
  rw [R'.read_lift, R'.core_jets] at yx
  have dy : Deep 0 (e * b * w * π) := ((he.deep.mul (θ := 0) dB).mul (θ := 0) dw).mul hπ.deep
  have cy : e * R'.core * (e * b * w * π) = e * b * w * π := by
    rw [← mul_assoc, ← mul_assoc, (comm R'.on_core).symm.mul_mul_mul_comm, he.idem, cB]
  have yπ : e * b * w * π * π = e * b * w * π := by rw [mul_assoc, hπ.idem]
  have this (x) : e * b * w * (v * x) = e * b * w * π * (v * x) := by rw [mul_assoc _ π, ← mul_assoc π, πv]
  simp only [this] at thin yx; clear this
  generalize e * b * w * π = y at thin yx dy cy yπ
  have dx := dv.mul (θ := 0) dA
  have πx : π * (v * R.read R'.lift) = v * R.read R'.lift := by rw [← mul_assoc, πv]
  generalize X : v * R.read R'.lift = x at yx dx πx
  have idem : x * y * (x * y) = x * y := by rw [mul_assoc, ← mul_assoc y, yx, cy]
  have rk : (x * y).rank = (e * R'.core).rank := le_antisymm (by grw [rank_mul_le_right, ← cy, rank_mul_le_left]) <| by
    rw [← yx]; nth_rw 1 [← cy, ← yx, mul_assoc y x]; grw [rank_mul_le_left, rank_mul_le_right]
  refine ⟨op y • R'.lift, x * y, ⟨dx.mul dy, idem⟩, by rw [← mul_assoc, πx], by rw [mul_assoc, yπ],
    by rw [rk, off.rank_mul R'.on_core disjoint_compl_left, R'.rank_core, r]; ring, by simpa [X], (R'.analytic P).smul _,
    ((R'.lift_le (grows_exponents (P := P) (V := P) p' fun z m => ?_)).smul y).mono (subset_univ _) .rfl fun _ _ => mul_le_of_le_one_left' (deep_zero_iff.1 dy),
    fun ψ s t z big ⟨χ, a, (n : Low ..)⟩ (h : Low ..) => deep_iff_power.1 ?_⟩
  · obtain ⟨t, E⟩ := Curve.exists_eq_negPower (lt_max_of_lt_left (c := pw (-η) * Finset.univ.sup fun i => ρ i z ^ d' i) one_pos)
    obtain ⟨a, b⟩ := max_le_iff.1 E.le
    rw [← negPower_zero, negPower_le_negPower] at a; rw [negPower_neg, inv_mul_le_iff₀ (negPower_pos _), ← pw_add, Finset.sup_le_iff] at b
    refine ⟨t, a, E, m, fun i => (key z m i _ ((div_nonpos_of_nonpos_of_nonneg a (p' i).le).trans (div_nonneg (abs_nonneg _) (p i).le))).1 ?_⟩
    grw [(root (p' i)).1 (b i (by simp)), add_div]; gcongr; exacts [p' i, (l i).2.le]
  have := R'.cauchy (s := s) p' o (η₀.trans z) a <| by
    refine sub_sub_cancel ψ χ ▸ (h.of_le .rfl (fun z m => ⟨m.1, fun i => (root (p' i)).2 ?_⟩) le_rfl).sub (n.of_le (subset_univ _) (sep_subset ..))
    exact ((key z m.1 i _ (by grw [div_le_div_iff₀ (p' i) (p i), big, ← le_abs_self]; exact (p' i).le)).2 (m.2 i)).trans (by simpa using div_nonneg η₀ (p i).le)
  refine (dx.mul ((he.deep.mul (θ := s - t) this).add (dy.mul (dv.mul (θ := s) (R.deep (n.of_le (subset_univ _) (sep_subset ..) le_rfl)))))).of_eq ?_
  simp [← thin a, mul_sub, mul_assoc]

end SteinbergForms.Leaf.Grids
