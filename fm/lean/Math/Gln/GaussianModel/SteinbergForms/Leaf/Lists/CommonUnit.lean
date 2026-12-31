import Gln.GaussianModel.SteinbergForms.Leaf.Lists.JetInjectivity
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.JetSurjectivity
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.BlockLinearAlgebra

noncomputable section

namespace SteinbergForms.Leaf.Setting

open GaussianFoundations Maass RankTwoForms Filter Topology MeasureTheory Set Grids MulOpposite
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open Filling (Divisor)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {v : Vertex m} {V : Finset Rim} {d : Side → ℝ} {κ κ' : ℝ}

omit [AdicField σ K] in
private theorem rank_orth {J : Type} [Fintype J] {π : J → Bop K} (o : Orth π) : (∑ j, π j).rank = ∑ j, (π j).rank :=
  Filling.Stage.Blocks.rank_sum (S := univ) ⟨o, fun j => (π j).exists_on.choose_spec.2.mono (subset_univ _)⟩

omit [AdicField σ K] in
private theorem exists_orth {J : Type} [Fintype J] {r : J → ℝ} (p : ∀ j, 0 ≤ r j) (l : ∑ j, r j < 1) : ∃ π : J → Bop K, Orth π ∧ ∀ j, (π j).rank = r j := by
  classical
  suffices ∀ s : Finset J, ∃ π : J → Bop K, Orth π ∧ ∀ j, (π j).rank = if j ∈ s then r j else 0 by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨0, ⟨fun _ => ⟨.zero, by simp⟩, by simp [Pairwise]⟩, by simp⟩
  | insert a s n h =>
    obtain ⟨π, o, h⟩ := h
    have q := o.proj_sum.compl
    have le : r a < (1 - ∑ j, π j).rank := by
      have := (Finset.sum_insert n).ge.trans (Finset.sum_le_univ_sum_of_nonneg p)
      simp [rank_one_sub o.proj_sum.idem, rank_orth o, h]; linarith
    have z (j) : π j * (1 - ∑ j, π j) = 0 ∧ (1 - ∑ j, π j) * π j = 0 := by
      rw [mul_one_sub, one_sub_mul, Finset.mul_sum, Finset.sum_mul, Fintype.sum_eq_single j fun _ n => o.mul n.symm, Fintype.sum_eq_single j fun _ n => o.mul n, (o.proj j).idem]; simp
    generalize 1 - ∑ j, π j = e at q le z
    obtain ⟨S, c, u⟩ := e.exists_on
    obtain ⟨f, w, k, eq⟩ := exists_proj_rank (K := K) c (div_nonneg (p a) e.rank_nonneg) (div_le_one_of_le₀ le.le e.rank_nonneg)
    have c := u.commute w disjoint_compl_right
    refine ⟨fun j => if j = a then e * f else π j, ⟨fun j => by split; exacts [q.mul k c, o.proj j], fun i j n => ?_⟩, fun j => ?_⟩ <;> dsimp only
    · split_ifs; exacts [by simp_all, by rw [c.eq, mul_assoc, (z j).2, mul_zero], by rw [← mul_assoc, (z i).1, zero_mul], o.mul n]
    · by_cases i : j = a <;> simp [i, h, u.rank_mul w disjoint_compl_right, eq, mul_div_cancel₀ _ ((p a).trans_lt le).ne']

theorem eventually_jets (p : ∀ k, 0 < d k) (κ) : ∀ᶠ X in L.long v V, X.unit = κ → ∀ e : Bop K, IsProj e → e.On L.sitesᶜ → κ * e.rank * ∑ c ∈ V, c.volume m d < 1 →
    ∃ T π, Nonempty (X.Jets d T e π) ∧ Orth π ∧ ∀ j, (π j).rank = κ * e.rank * (X.share (X.leaves j) * (X.rim j).volume m d) := by
  obtain ⟨ε, o, small⟩ := (V.eventually_all.2 fun c _ => (((tendsto_id (x := 𝓝 0)).const_mul κ).mul_const (c.volume m d)).eventually_lt_const (u := 1) (by simp)).exists_gt
  filter_upwards [eventually_share o] with X h E e he oe fit
  subst E
  have vol (c : Rim) : 0 < c.volume m d := mul_pos (pow_pos (mul_pos (p _) (p _)) _) (p _)
  obtain ⟨π, orth, r⟩ := exists_orth (K := K) (fun j => mul_nonneg (mul_nonneg (X.unit_pos j).le e.rank_nonneg) (mul_nonneg (h j).1 (vol (X.rim j)).le))
    (by rwa [← Finset.mul_sum, X.sum_share (·.volume m d)])
  choose S c u using fun a : Bop K => a.exists_on
  have count := L.countable.union ((c e).union (countable_iUnion fun j => c (π j)))
  refine ⟨univ, π, Classical.nonempty_pi.2 fun j => X.nonempty_jet p j 1 (X.measurable j) (X.leaves_subset j) count subset_union_left (subset_univ _)
    (fun f => not_countable_univ (α := Site) (by simpa only [sdiff_union_self, univ_union] using f.countable.union count)) he (orth.proj j) (((u e).inter oe).mono (by grind))
    ((u _).mono fun _ i => .inr (.inr (mem_iUnion.2 ⟨j, i⟩))) (by rw [r]; ring) ?_, orth, r⟩
  have := X.unit_pos j; have := vol (X.rim j)
  grw [(h j).2]; exact small _ (X.node j).1.2

variable (L v) in
theorem exists_unit_le_of_frequently (two : 2 ≤ m) : ∃ c, ∀ κ κ', (∃ᶠ X in L.long v {c}, X.unit = κ) → (∃ᶠ X in L.long v {c}, X.unit = κ') → κ ≤ κ' := by
  classical
  obtain ⟨y, n⟩ : ∃ y : Roots ℂ_[ℓ], y.log ≠ 0 := let ⟨_, a, h⟩ := v.exists_affinoid; h.exists.elim fun _ i => ⟨_, a.bounded.log_ne i⟩
  obtain ⟨a, p, off⟩ := NormedField.exists_nnnorm_lt ℚ_[ℓ] (div_pos (nnnorm_pos.2 n) (add_pos_of_right one_pos (gauss 1 y.fn)))
  obtain ⟨q, l⟩ := exists_nat_negPower_le (nnnorm_pos.2 (smul_ne_zero (nnnorm_pos.1 p) (Roots.ne_of_log n)))
  replace off {x} (h : ‖x - y‖₊ ≤ pw q) : ‖x.log‖₊ = ‖y.log‖₊ := nn_eq_of_lt <| by
    have := (Roots.leg_le_gauss (x - y).fn Roots.unity_ne).trans_eq (by rw [Roots.size_unity])
    grw [(Roots.gauss_fn_le_iff one_pos).2 (h.trans l), map_smul, (Curve.under one_pos).smul, NNReal.rpow_one, Roots.leg_unity_eq] at this
    rw [← nnnorm_neg, neg_sub]; exact lt_of_le_of_lt (by grw [← le_self_add]; simpa using this) ((lt_div_iff₀ (by positivity)).1 off)
  let A (i : ℕ) : Annulus := ⟨y, q + i + 1, ∅, by positivity, _, norm_pos_iff.2 n, fun x h _ => (off (h.trans (by gcongr; push_cast; linarith))).ge⟩
  let c : Rim := ⟨y, q + 4, by positivity⟩
  have holds (i) (l : i ≤ 1) : ∀ x ∈ ({c} : Finset _), (A i).Holds 1 x := by rify at l; simp [Annulus.Holds, A, c, Rim.size]; linarith
  obtain ⟨D, deg⟩ : ∃ D : Divisor (m + 1), Divisor.deg D = 1 := ⟨∑ k, .single (.coord k 0) 1, by ext k; fin_cases k <;> simp [Divisor.deg, Filling.Wall.coord]⟩
  obtain ⟨W, nz, hW⟩ : ∃ W : Finset _, (∀ l ∈ W, Prod.snd l ≠ 0) ∧ HasPoles W D := ⟨Finset.univ.image (·, 1) ∪ D.support.image fun l => (l.side, l.form),
    Finset.forall_mem_union.2 ⟨Finset.forall_mem_image.2 fun _ _ => one_ne_zero, Finset.forall_mem_image.2 fun l _ => l.ne_zero⟩,
    fun _ => ⟨1, Finset.mem_union_left _ (by simp)⟩, fun _ i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ i)⟩
  refine ⟨c, fun κ κ' f f' => ?_⟩
  suffices ∀ η ∈ Ioo (0 : ℝ) 1, κ * c.volume m (fun _ => 1 - η) ≤ κ' * c.volume m fun _ => 1 + 5 * η by
    simp only [Rim.volume] at this
    simpa using le_on_closure this (by fun_prop) (by fun_prop) (x := 0) (by simp)
  intro η ⟨o, one⟩
  have pos (_ : Side) : 0 < 1 + 5 * η := by positivity
  obtain ⟨r, r₀, zone⟩ := (margin_zone v (holds 1 le_rfl c (by simp)) one_pos nz).exists_gt
  obtain ⟨h, value⟩ := eventually_bound (L := L) (v := v) (V := {c}) D (.single c 1)
  obtain ⟨X, E, jets, onto, value, gen⟩ := (f.and_eventually <| (eventually_jets pos κ).and <|
    (eventually_onto (β := .single c 1) (d' := fun _ => 1 - η) (d := fun _ => 1 + 5 * η) two one_pos (holds 0 zero_le) hW (by grind) (by grind)
      (by rintro (k | k) <;> simp +contextual [deg, o]) o).and <| value.and <| eventually_generic (p := fun _ z => z ∈ (A 1).zone 0 W r) (by simpa using! generic_le zone)).exists
  obtain ⟨X', E', jets', into, value'⟩ := (f'.and_eventually <| (eventually_jets pos κ').and <|
    (eventually_into (β := .single c (1 + 4 * η)) two one_pos (holds 1 le_rfl) hW (by simp [deg]) (fun _ i => .inl (Finsupp.support_single_subset i)) pos
      (by rintro (k | k) <;> simp +contextual [deg, o]; norm_num) o).and (eventually_bound D (.single c (1 + 4 * η))).choose_spec).exists
  generalize Exists.choose (α := Rim → ℝ) _ = h' at value'
  have T (κ) := (((tendsto_id (x := 𝓝 0)).const_mul κ).mul_const (∑ x ∈ {c}, x.volume m fun _ => 1 + 5 * η)).eventually_lt_const (u := 1) (by simp)
  obtain ⟨_, p, u, fit, fit'⟩ := ((eventually_le_nhds one_pos).and ((T κ).and (T κ'))).exists_gt
  obtain ⟨e, oe, he, rfl⟩ := exists_proj_rank (K := K) L.countable p.le u
  obtain ⟨⟨_, π, ⟨R⟩, orth, rk⟩, _, π', ⟨R'⟩, orth', rk'⟩ := And.intro (jets E e he oe fit) (jets' E' e he oe fit')
  have rim (X : L.Listing v {c}) (j) : X.rim j = c := Finset.mem_singleton.1 (X.node j).1.2
  obtain ⟨P, hP, onto⟩ := onto R orth
  obtain ⟨Y, θ, inner, into⟩ := into _ (inner_iUnion fun j => ⟨(X.affinoid j).bounded, r, r₀, gen j⟩) (pw (-(4 * η)))
  refine le_of_mul_le_mul_left (le_of_forall_pos_le_add fun ε ε₀ => ?_) p
  obtain ⟨δ, δ₀, δ₁⟩ := exists_pos_mul_lt ε₀ (Fintype.card X.J)
  obtain ⟨S, left, sec, le, read⟩ := onto Y (by simpa [Annulus.Inner, Annulus.zone, Annulus.set, A] using inner) θ δ δ₀
  obtain ⟨x, hx, short, kill⟩ := Bop.Small.exists_right (θ := h' c) (a := ∑ j, (R' j).read S) ⟨_, by simpa using .zero, rank_sum_le .univ fun j => (R' j).read S⟩
  have dx := hx.compl.deep.mul (θ := 4 * η * (q + 3) + η) (.power (4 * η * (q + 3) + η))
  have dx₀ := dx.mono (s := 0) (by positivity)
  have B (z) : v.bound D (.single c (1 + 4 * η)) z = c.size z.base ^ (4 * η) * v.bound D (.single c 1) z := by
    simp [Vertex.bound, -Finsupp.single_add, NNReal.rpow_add (c.size_pos _).ne']; ring
  have low {U t C} (s : U ⊆ Y) (k : ∀ z ∈ U, pw (q + 3 + t) ≤ c.size z.base) (e : pw (-(4 * η * t)) = C) := (le.smul _).mono (Z' := univ) (w := (C * v.bound D (.single c (1 + 4 * η)) ·))
    (subset_univ _) s fun z i => (mul_le_mul' (Filling.Cells.deep_iff_power.1 dx) le_rfl).trans (by grw [B, ← k z i, ← e, negPower_rpow]; simp only [← mul_assoc, ← pw_add]; ring_nf; rfl)
  replace into := into R' _ (by rw [map_smul, left]) (sec.smul (Filling.Cells.deep_iff_power.1 dx₀.mono)) (low (t := 1) .rfl (fun _ _ => le_sup_of_le_right (by simp [c]; linarith)) (by simp))
    (by simpa only [one_mul] using low (U := {z ∈ Y | z.base ∉ (A 1).set 1}) (t := 0) (C := 1) (sep_subset ..)
          (fun z i => le_sup_of_le_left (le_of_not_ge fun n => i.2 ⟨n.trans (by simp [A]; linarith), by simp [A]⟩)) (by simp))
    fun j => by
      rw [value' j _ (X'.point_mem j).2, rim]
      refine Filling.Cells.deep_iff_power.1 ((((orth'.proj j).deep.mul (θ := h' c) kill).mul (.power (4 * η * (q + 3) + η)) (le_add_of_nonneg_right (by positivity))).of_eq ?_)
      rw [← mul_assoc, Finset.mul_sum, Fintype.sum_eq_single j fun k n => by rw [← (R' k).mul_read, ← mul_assoc, orth'.mul n.symm, zero_mul], (R' j).mul_read]; simp [mul_assoc]
  have O : Orth P := ⟨fun j => (hP j).1, fun i j n => by dsimp only; rw [← (hP i).2.2.1, ← (hP j).2.1, mul_assoc, ← mul_assoc (π i), orth.mul n]; simp⟩
  have : Bop.Small η (x.rank + ∑ _ : X.J, δ) (∑ j, P j) := by
    refine ⟨(∑ j, P j) * x - ∑ j, (power K (h c))⁻¹.1 * (P j * (R j).read S - (power K (h c)).1 * P j) * (1 - x), ?_,
      (rank_sub_le ..).trans (add_le_add (rank_mul_le_right ..) ((rank_sum_le ..).trans (Finset.sum_le_sum fun j _ => ?_)))⟩; swap
    · grw [rank_mul_le_left, rank_mul_le_right, read j _ (by rw [value j _ (X.point_mem j).2, rim])]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]; refine .sum fun j _ => ?_
    have := Filling.Cells.deep_iff_power.2 <| (R j).le (r := pw (h c + (q + 4) * (4 * η) - η)) <| into.mono (subset_univ _) (fun _ i => mem_iUnion.2 ⟨j, i.1⟩) fun z i => by
      rw [B, value j z i.1, rim, show c.size z.base = pw c.depth from rim X j ▸ Grid.Node.size_base_eq_powNeg_depth (X.mem_class i.1), negPower_rpow, ← pw_add, ← pw_add]; simp [c]; linarith
    refine (((Deep.power_inv (h c)).mul ((O.proj j).deep.mul this le_rfl) le_rfl).mul (.power_inv (4 * η * (q + 3) + η))).of_eq ?_
    simp only [map_smul, op_smul_eq_mul, mul_assoc, Units.mul_inv, mul_one, mul_sub (_ : (Bop K)ˣ).1, Units.inv_mul_cancel_left]; noncomm_ring
  replace := this.count_le o
  have one (X : L.Listing v {c}) : ∑ j, X.share (X.leaves j) = 1 := by simpa using X.sum_share 1
  have eq (j) : (P j).rank = X.share (X.leaves j) * (e.rank * (κ * c.volume m fun _ => 1 - η)) :=
    mul_right_cancel₀ (by unfold Rim.volume; positivity) ((hP j).2.2.2.trans (by rw [rk, rim]; ring))
  grw [O.proj_sum.count le_rfl, rank_orth O, short, Finset.sum_le_sum fun j _ => ((R' j).mul_read S ▸ rank_mul_le_left .. : ((R' j).read S).rank ≤ (π' j).rank)] at this
  simp only [eq, rk', rim, ← Finset.sum_mul, ← Finset.mul_sum, one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this; linarith

end SteinbergForms.Leaf.Setting
