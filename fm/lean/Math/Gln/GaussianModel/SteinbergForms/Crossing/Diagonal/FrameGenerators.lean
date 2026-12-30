import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.RationalFunctionAction

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Finset Filter Topology Filling ValuedField
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume hodge)
open Sections (Mapping)
open Cover.Points (toric std_toric)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {μ : Mapping G Y} {U : Set Site} {J : Type} [Fintype J]
  {D X Δ : Filling.Divisor n} {a c : Y.Pt → Bop K} {f : J → Y.Pt → Bop K} {η δ : ℝ} {l : Fin 2 → Fin n → Wall n}
set_option linter.unusedSectionVars false

abbrev power (l : Fin 2 → Fin n → Wall n) (e : Fin 2 → Fin n → ℕ) := Filling.Divisor.mono l (e · ·)

theorem power_nonneg (e) : 0 ≤ power l e := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by simp

theorem deg_power (s : ∀ k i, (l k i).side = k) (e k) : deg (power l e) k = (∑ i, e k i : ℕ) := by fin_cases k <;> simp [Divisor.mono, s]

theorem power_step (k i e) : power l (Pi.single k (Pi.single i 1) + e) = .single (l k i) 1 + power l e := by
  fin_cases k <;> simp [Divisor.mono, sum_add_distrib, Pi.single_apply, apply_ite]

theorem frame_le (h : Y.gauss.Graded l) (s : ∀ k i, (l k i).side = k) (ξ : Deg) (wide : ∀ k, ξ k + n ≤ deg D k + 1) {V}
    (le : ∀ e, (∀ k, ∑ i, e k i = ξ k) → Y.part D (power l e) ≤ V) : Y.frame D ≤ V := by
  induction ξ using WellFoundedLT.induction with | _ ξ ih
  obtain rfl | z := eq_or_ne ξ 0; · exact (Y.part_eq (by simp [Divisor.mono])).ge.trans (le 0 (by simp))
  obtain ⟨k, z⟩ := Function.ne_iff.1 z
  obtain ⟨b, rfl⟩ := le_iff_exists_add'.1 (show Pi.single k 1 ≤ ξ from fun j => by by_cases e : j = k; simpa [e, Nat.one_le_iff_ne_zero]; simp [e])
  refine ih b (by simp) (fun k => (wide k).trans' (by simp)) fun e sum => ?_
  rw [Frames.part, ← (Frames.Acts.one (sub_le_self _ (power_nonneg e))).image_frame, h.frame_eq (e := 1) (s k) (fun _ => zero_le_one)
    (by have := wide k; rw [map_sub, Pi.sub_apply, deg_power s, sum]; simp at this ⊢; linarith), Sections.image_finsetSup]
  refine Finset.sup_le fun i _ => ?_
  rw [Y.image_part (power_nonneg e) (by simp), Pi.one_apply, ← power_step]
  exact le _ fun j => by by_cases x : j = k <;> simp [sum_add_distrib, sum, x, add_comm]

structure Ready (X Δ : Filling.Divisor n) (η : ℝ) (c : Y.Pt → Bop K) (f : J → Y.Pt → Bop K) : Prop where
  den : Y.Integral Δ c ∧ 1 - η ≤ Y.gauss.length 0 1 c
  num (j : J) : Y.Integral (X + Δ) (f j) ∧ 1 - η ≤ Y.gauss.rank (f j)
  gen {D D' : Filling.Divisor n} : D' = D + (X + Δ) → (∀ k, n ≤ deg D k + 1) → out 1 (lat (Y.frame D')) (univ.sup fun j => (Y.act D D' (f j)).act (lat (Y.frame D))) ≤
    Fintype.card J * (Y.unit * (volume (D + Δ) - volume D * (1 - η) + volume D' * η))

theorem Raw.ready {e : J → _} {ξ : Deg} (r : Raw X (power l <| e ·) Δ η c f) (h : Y.gauss.Graded l) (s : ∀ k i, (l k i).side = k) (flat : ∀ e, Y.gauss.height (power l e) = 0)
    (z : Y.gauss.height X = 0) (z' : Y.gauss.height Δ = 0) (d : ∀ k, deg X k = ξ k) (all : Set.range e = {e | ∀ k, ∑ i, e k i = ξ k}) (o : ∀ j, Off Y.sites (f j)) : Ready X Δ η c f := by
  refine ⟨r.den, r.num, fun {D D'} eq wide => ?_⟩
  simp only [← Y.gauss_lattice]
  set T := (univ.sup fun j => (Y.act D D' (f j)).act (Y.gauss.lattice D)) ⊔ twist 1 (Y.gauss.lattice D')
  have w {M} (l : M ≤ Y.gauss.lattice D') : M ≲ T := ⟨1, le_sup_of_le_right (twist_le_twist le_rfl l)⟩
  have one (j) : len (Y.gauss.lattice D' ⊓ sub (Y.part D' (power l (e j)))) T ≤ Y.unit * (volume (D + Δ) - volume D * (1 - η) + volume D' * η) := by
    obtain ⟨u, i, big, tiny, off⟩ : ∃ u, Y.Integral (X - power l (e j) + Δ) u ∧ 1 - η ≤ Y.gauss.length 0 1 u ∧ Y.gauss.length 0 1 (f j - u) ≤ η ∧ Off Y.sites u := by
      obtain ⟨u, i, big, tiny⟩ := r.near j
      obtain ⟨π, fix, off⟩ := Y.exists_perm_off (α := Unit) (β := Unit) Y.countable (fun _ => ⟨_, (r.num j).1.1⟩) (fun _ => o j) fun _ => ⟨_, i.1⟩
      exact ⟨_, i.perm π, by rwa [Y.gauss.length_perm], by rwa [← fix (), ← smul_sub, Y.gauss.length_perm], off ()⟩
    replace i : Y.gauss.Integral (D' - power l (e j) - D) u := Y.integral_iff.2 (by convert i using 1; rw [eq]; abel)
    have k : Y.gauss.Integral (D' - D) (f j - u) := .sub (Y.integral_iff.2 (by simpa [eq] using (r.num j).1))
      (i.vanishes.change (Y.forms_mono (by simpa using power_nonneg _) i.1) (by simp [flat])).integral
    have x := Y.gauss.le_len_act i off 1; have y := Y.gauss.len_act_le k ((o j).sub off) 1; have size := size_eq (θ := 1) (Y.gauss.act_le_lattice i off)
    rw [Frames.List.depth, show Y.gauss.height _ = 0 by simp [eq, z, z', flat], neg_zero, sub_zero, Y.rk_frame] at x y
    conv_lhs at size => rw [size_eq_mul zero_le_one, Y.gauss_lattice, freeRk_lat, Y.rk_frame,
      Divisor.volume_congr (E := D + Δ) (funext fun k => by simp only [eq, map_add, map_sub, Pi.add_apply, Pi.sub_apply, deg_power s, all.le ⟨j, rfl⟩ k, d]; ring)]
    have one := Frames.Acts.one (Y := Y.toFrames) (sub_le_self D' (power_nonneg (l := l) (e j)))
    have part := Y.gauss.lattice_inf_part (power_nonneg (e j)) (sub_add_cancel D' (power l _))
    rw [flat, neg_zero, twist_zero] at part
    have into := part.ge.trans inf_le_left
    have v := (within_twist 1 (Y.gauss.lattice (D' - power l (e j)))).trans_le (le_sup_right (a := (Y.act D _ u).act (Y.gauss.lattice D)))
    have b : (Y.act _ D' 1).act ((Y.act D (D' - power l (e j)) u).act (Y.gauss.lattice D) ⊔ twist 1 (Y.gauss.lattice _)) ≤ (Y.act D D' (f j - u)).act (Y.gauss.lattice D) ⊔ T := by
      grw [act_sup, act_twist, into, ← act_comp, ← one.act_mul ⟨i.1, off⟩, one_mul]
      conv_lhs => rw [← sub_sub_cancel (f j) u, Frames.Acts.act_sub (.of_mem (r.num j).1.1 (o j) (by simp [eq])) ⟨k.1, (o j).sub off⟩]
      unfold T; grw [act_sub_le, ← le_sup (mem_univ j), ← sup_assoc, sup_comm ((Y.act D D' (f j)).act _)]
    have a := w (Y.gauss.act_le_lattice k ((o j).sub off))
    have t := (len_triangle _ _ T ((v.act _).trans_le b) (a.sup .rfl)).trans (add_le_add ((len_mono_right _ b (v.act _)).trans (len_act_le _ _ _ v))
      ((len_sup ..).trans_le (len_mono_right _ le_sup_right ((Y.gauss.act_le_lattice k ((o j).sub off)).trans_within (within_twist ..)))))
    rw [part]
    linarith only [t, x, y, size, mul_le_mul_of_nonneg_left big (mul_nonneg Y.unit_pos.le D.volume_nonneg), mul_le_mul_of_nonneg_left tiny (mul_nonneg Y.unit_pos.le D'.volume_nonneg)]
  classical
  have sat := h.saturated D' (univ.image fun j => (e j · ·))
  rw [sup_image, sup_image, inf_eq_left.2 ((Y.gauss.lattice_le_sub _).trans (sub_le_sub_iff_le.2 (frame_le h s ξ (fun k => by
    have := r.pos k; simp [eq, d] at this ⊢; linarith [wide k]) fun _ m => (all.ge m).elim fun j e => le_sup_of_le (mem_univ j) (e ▸ le_rfl))))] at sat
  change len _ T ≤ _
  rw [sat, ← card_univ]; clear_value T; generalize (univ : Finset J) = s
  induction s using cons_induction with
  | empty => simp
  | cons j s _ ih =>
    rw [sup_cons, card_cons, Nat.cast_succ, add_one_mul, add_comm]
    exact (len_sup_le _ _ _ (w (sup_le inf_le_left (Finset.sup_le fun _ _ => inf_le_left)))).trans (add_le_add (one j) ih)

theorem Ready.unit {X' u w} (r : Ready X Δ η c f) (i : Y.Inverse (X' - X) u w) (d : deg X = deg X') (a : Off Y.sites u) (b : Off Y.sites w) (o : ∀ j, Off Y.sites (f j)) :
    Ready X' Δ η c (u * f ·) := by
  refine ⟨r.den, fun j => ⟨i.1.mul (r.num j).1, (r.num j).2.trans (Y.gauss.mean.mono_ae ((i.symm.3.filter_mono Y.gauss.ae_le).mono fun y (e : w y * u y = 1) => ?_))⟩, fun {D D'} eq wide => ?_⟩
  · simpa [← mul_assoc, e] using Bop.rank_mul_le_right (w y) (u y * f j y)
  have e : deg (D + (X + Δ)) = deg D' := by simp [eq, d]
  replace i : Y.Inverse (D' - (D + (X + Δ))) u w := by convert i using 1; rw [eq]; abel
  have k := i.act_lattice Y.gauss e a b
  simp only [Y.gauss_lattice] at k
  refine le_trans (le_of_eq ?_) ((len_act_le (Y.act _ D' u) _ _ ((within_twist ..).trans_le le_sup_right)).trans (Divisor.volume_congr e ▸ r.gen rfl wide))
  simp only [act_sup, act_twist, k, act_finsetSup, ← act_comp, fun j => Frames.Acts.act_mul ⟨i.1.1, a⟩ (.of_mem (D := D) (r.num j).1.1 (o j))]

namespace Turns
variable {Z g u} (h : Turns μ Z g u)

abbrev div (_ : Turns μ Z g u) : Filling.Divisor n →ₗ[ℝ] Filling.Divisor n := Finsupp.lmapDomain ℝ ℝ (u.2 • ·)

theorem deg_div (D) : deg (h.div D) = deg D := by
  induction D using Finsupp.induction_linear with | add _ _ a b => rw [map_add, map_add, a, b, map_add] | _ => simp

theorem height_div (t : D ∈ toric n) : Y.gauss.height (h.div D) = 0 := by
  rw [toric, Finsupp.supported_eq_span_single] at t
  exact (Submodule.span_le (p := LinearMap.ker (Y.gauss.height ∘ₗ h.div))).2 (by rintro _ ⟨_, ⟨k, i, rfl⟩, rfl⟩; simpa using h.height k i) t

include h in
theorem length_eq (m : a ∈ Y.forms D) (s t) : Y.gauss.length s t (a ∘ μ.T.move u) = Y.gauss.length s t a := by
  have := congr($(h.length true s t m) + $(h.length false s t m))
  rw [← Weight.map_add, ← Weight.map_add] at this
  convert! this using 1 <;> refine congrArg Y.gauss.mean (funext fun y => ?_) <;> beta_reduce <;> cases Z _ <;> simp

theorem integral (t : D ∈ toric n) (i : Y.Integral D a) : Y.Integral (h.div D) (a ∘ μ.T.move u) :=
  Y.integral_iff.1 ((Y.gauss.vanishes_iff_length (D := h.div D) (μ.T.move_mem u i.1)).2 fun s => by
    rw [h.height_div t, h.length_eq i.1]; simpa [height_toric t] using (Y.gauss.vanishes_iff_length i.1).1 (Y.integral_iff.2 i).vanishes s).integral

theorem raw {m : J → _} (r : Raw X m Δ η c f) (x : X ∈ toric n) (d : Δ ∈ toric n) (t : ∀ j, m j ∈ toric n) :
    Raw (h.div X) (h.div <| m ·) (h.div Δ) η (c ∘ μ.T.move u) (f · ∘ μ.T.move u) where
  pos := h.deg_div Δ ▸ r.pos
  den := ⟨h.integral d r.den.1, h.length_eq r.den.1.1 .. ▸ r.den.2⟩
  num j := ⟨map_add h.div .. ▸ h.integral (add_mem x d) (r.num j).1, (r.num j).2.trans (μ.T.rank_move (r.num j).1.1 u).ge⟩
  near j := let ⟨z, i, a, b⟩ := r.near j; ⟨z ∘ μ.T.move u, by simpa only [map_add, map_sub] using h.integral (add_mem (sub_mem x (t j)) d) i, h.length_eq i.1 .. ▸ a,
    (h.length_eq (Y.ring.sub_mem ⟨_, (r.num j).1.1⟩ ⟨_, i.1⟩).choose_spec ..).trans_le b⟩

structure Row (h : Turns μ Z g u) (J : Type) [Fintype J] (U : Set Site) (ξ : Deg) (Δ E : Filling.Divisor n) (η ζ : ℝ) where
  o : J
  (c v : Y.Pt → Bop K)
  (f a b : J → Y.Pt → Bop K)
  right : Ready (hodge n ξ) Δ η c f
  left : Ready (hodge n ξ) (h.div Δ) η (c ∘ μ.T.move u) fun j => v * f j ∘ μ.T.move u
  ore (j : J) : a j ∈ Y.forms E ∧ b j ∈ Y.forms E ∧ f j * a j =ᶠ[Y.large] f o * b j ∧ Ratio μ η (c * a j) (c * b j) ∧ 1 - ζ < Y.gauss.rank (a j)
  mem (j : J) (i : Fin 5) : ![c, v, f j, a j, b j] i ∈ Y.ringOff U

theorem nonempty_row (pure : Pure μ) (count : U.Countable) {N : ℕ} {ξ : Deg} (le : ∀ k, ξ k ≤ N) {E ζ} (p : 0 < δ) (q : 0 < η)
    (lt : volume (hodge n ξ + δ • std n 1 + E) - volume E * (1 - η) < volume E * ζ) : Nonempty (h.Row (Fin 2 → Fin n → Fin (N + 1)) U ξ (δ • std n 1) E η ζ) := by
  obtain ⟨e, all⟩ : ∃ e : (Fin 2 → Fin n → Fin (N + 1)) → Fin 2 → Fin n → ℕ, Set.range e = {e | ∀ k, ∑ i, e k i = ξ k} :=
    ⟨fun j => if ∀ k, ∑ i, (j k i).1 = ξ k then (j · ·) else (Pi.single 0 <| ξ ·), le_antisymm (by rintro _ ⟨j, rfl⟩; beta_reduce; split; assumption; simp) fun e m =>
      ⟨fun k i => ⟨e k i, Nat.lt_succ_of_le (((single_le_sum (f := e k) (by simp) (mem_univ i)).trans_eq (m k)).trans (le k))⟩, ite_eq_left m⟩⟩
  obtain ⟨c, f, r, ore⟩ := pure.exists_rational_ratios_denominator_weight (D := hodge n ξ) (e := (e · · ·)) μ (fun _ _ _ => Nat.cast_nonneg _) (fun j k => by simp [hodge, ← all.le ⟨j, rfl⟩ k]) (std_toric _) p q E 0
  choose a ma b mb eq ratio rank using ore
  obtain ⟨π, off⟩ := Y.exists_off_family (b := fun p : _ × Fin 4 => ![c, f p.1, a p.1, b p.1] p.2) (count.union Y.countable) fun ⟨j, i⟩ => by
    fin_cases i; exacts [⟨_, r.den.1.1⟩, ⟨_, (r.num j).1.1⟩, ⟨_, ma j⟩, ⟨_, mb j⟩]
  replace r : Raw (hodge n ξ) (power .coord <| e ·) (δ • std n 1) η (π • c) (π • f ·) := ⟨r.pos, ⟨r.den.1.perm π, by simpa using r.den.2⟩, fun j => ⟨(r.num j).1.perm π, by simpa using (r.num j).2⟩,
    fun j => let ⟨z, i, k⟩ := r.near j; ⟨π • z, by simpa only [Cover.monomial_apply] using! i.perm π, by simpa only [← smul_sub, Y.gauss.length_perm]⟩⟩
  have t (e) : power .coord e ∈ toric n := sum_mem fun k _ => sum_mem fun i _ => Finsupp.single_mem_supported _ _ ⟨k, i, rfl⟩
  have narrow := (toric n).smul_mem δ (std_toric 1)
  have k (e) : h.div (power .coord e) = power (fun k i => u.2 • .coord k i) e := by simp only [Divisor.mono, map_sum]; simp
  have o (j) : Off Y.sites (π • f j) := (off (j, 1)).right
  have s := h.raw r (std_toric _) narrow fun _ => t _
  simp only [k] at s
  obtain ⟨v, w, inv, x, y⟩ := Y.exists_unit (D := hodge n ξ - h.div (hodge n ξ)) (by rw [map_sub, h.deg_div, sub_self]) (count.union Y.countable)
  refine ⟨0, π • c, v, (π • f ·), (π • a ·), (π • b ·), r.ready Y.graded (by simp) (fun _ => height_toric (t _)) (height_std _) (by simp) (by simp [hodge]) all o,
    (s.ready h.graded (by simp) (fun e => k e ▸ h.height_div (t e)) (h.height_div (std_toric _)) (h.height_div narrow) (by rw [h.deg_div]; simp [hodge]) all fun j _ => o j _).unit inv
      (h.deg_div _) x.right y.right fun j _ => o j _, fun j => ⟨Y.perm_mem π (ma j), Y.perm_mem π (mb j), (eq j).mono fun y e => by simpa using congr(π • $e), by simpa using (ratio j).perm π,
      by simpa using sub_lt_comm.1 (lt_of_mul_lt_mul_left ((rank j).trans_lt lt) E.volume_nonneg)⟩, fun j i => ?_⟩
  fin_cases i
  exacts [⟨⟨_, r.den.1.1⟩, (off (j, 0)).left⟩, ⟨⟨_, inv.1.1⟩, x.left⟩, ⟨⟨_, (r.num j).1.1⟩, (off (j, 1)).left⟩, ⟨⟨_, Y.perm_mem π (ma j)⟩, (off (j, 2)).left⟩, ⟨⟨_, Y.perm_mem π (mb j)⟩, (off (j, 3)).left⟩]

end Turns
end SteinbergForms.Crossing.Diagonal
