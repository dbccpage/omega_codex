import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.Spanning
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.FreeAction.UltrapowerShifts
import Gln.GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Fraction

noncomputable section
namespace FormsAsCovers.Summit.Transport
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Toeplitz Finset
open Summit.Model.Over hiding IsOver loss thin
open Matrix (single)
open scoped Pointwise

section
variable {K F E E' Φ : Type} [OpField K] [OpField F] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E'] [Fintype Φ] [DecidableEq Φ]

theorem exists_summand {Q R} (q : IsPolytope Q) (r : IsPolytope R) (f : E →+ E') {ψ} (h : ∀ G : Val E', G ψ ≤ Q (G.comp f) + R G) :
    ∃ φ, (∀ G : Val E, G φ ≤ Q G) ∧ ∀ G : Val E', G (ψ - f φ) ≤ R G := by
  obtain ⟨⟨s, a, b⟩, t, c, e⟩ := And.intro (isPolytope_iff.1 q) (isPolytope_iff.1 r)
  obtain ⟨w, pos, rfl, one⟩ := Toric.exists_mean (s := s ×ˢ t) (a := fun p => f p.1 + p.2) (ψ := ψ) fun G =>
    let ⟨⟨x, m, u⟩, y, n, v⟩ := And.intro (b (G.comp f)) (e G); ⟨(x, y), mk_mem_product m n, by grw [h G]; simp_all⟩
  have le {E : Type} [AddCommGroup E] [Module ℚ E] (G : Val E) {x : _ → E} {c} (l : ∀ p ∈ s ×ˢ t, G (x p) ≤ c) : G (∑ p ∈ s ×ˢ t, w p • x p) ≤ c := by
    rw [map_sum, ← one_smul ℚ c, ← one, sum_smul]
    exact sum_le_sum fun p m => (map_rat_smul ..).trans_le (smul_le_smul_of_nonneg_left (l p m) (pos p))
  refine ⟨∑ p ∈ s ×ˢ t, w p • p.1, fun G => le G fun p m => a _ (mem_product.1 m).1 G, fun G => le_of_eq_of_le ?_ (le G fun p m => c _ (mem_product.1 m).2 G)⟩
  simp [map_rat_smul, sum_add_distrib]

theorem eventually_monomials (Z : Pads K E) {D U} (u : U ∈ Z.sections D) :
    ∀ᶠ N in Z.sections 0, ∀ S : Set E, S.Finite → (∀ φ ∈ S, ∀ G : Val E, G φ ≤ D G) → Z.x '' S * N ∈ U := by
  by_contra! h
  obtain ⟨N, lim, h⟩ := exists_seq_forall_of_frequently h
  choose S f l n using h
  exact ((Powers.tendsto_monomials (lim.mono_left Nat.hyperfilter_le_atTop) f l).eventually u).exists.elim n

theorem exists_vacate : ∃ J, ∀ a b : F, move J (ev a * od b) = ev a * od (od b) := by
  refine ⟨TestsBoundedBy.halves.symm.toEmbedding.trans (.trans (.sumMap (.refl _) TestsBoundedBy.odd) TestsBoundedBy.halves.toEmbedding), fun a b => (map_mul (moveHom _) _ _).trans ?_⟩
  change move _ (move _ a) * move _ (move _ b) = move _ a * move _ (move _ b)
  simp only [move_trans]
  congr 2 <;> ext <;> simp [TestsBoundedBy.even, TestsBoundedBy.odd]

def along' (κ : Matrix Φ Φ ℚ →+* F) (u : Φ → F) : F := ∑ a, κ (single a a 1) * u a

theorem along'_mul (κ : Matrix Φ Φ ℚ →+* F) {u v : Φ → F} {f} (a : ∀ m i, Commute (κ m) (u i)) (b : ∀ m i, Commute (κ m) (v i)) (c : ∀ m, Commute (κ m) f) (m) :
    along' κ u * (f * κ m) * along' κ v = ∑ i, ∑ j, u i * f * v j * κ (single i j (m i j)) := by
  rw [along', along', sum_mul, sum_mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [(b _ j).eq]
  simp only [mul_assoc, (a _ i).left_comm, (b _ j).left_comm, (c _).left_comm, ← map_mul]
  simp [← Matrix.mul_assoc]

theorem norm_along' (κ : Matrix Φ Φ ℚ →+* F) {u : Φ → F} (a : ∀ m i, Commute (κ m) (u i)) : ∑ i, ‖u i‖ = Fintype.card Φ * ‖along' κ u‖ := by
  simpa [Mx.rk_diagonal, Matrix.diagonal_apply, along'] using rk_eq_norm κ (.diagonal u) fun m i j => by rw [Matrix.diagonal_apply]; split; exacts [a .., .zero_right _]

end

variable {P E : Type} [Divisors P] {d n₀ n : ℕ} {X : Summit.Model P d} {Y : X.Over} [AddCommGroup E] [DecidableEq E]

theorem slight_along' {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] (κ : Matrix Φ Φ ℚ →+* Y.C) {u : ℕ → Φ → Y.Fn} (c : ∀ j m i, Commute (emb Y.C Y.Fn (κ m)) (u j i))
    (h : ∀ i, Tendsto (u · i) late (slight Y)) : Tendsto (fun j => along' ((emb Y.C Y.Fn).toRingHom.comp κ) (u j)) late (slight Y) := by
  simp only [tendsto_slight] at *
  constructor
  · have zero : Tendsto (0 : ℕ → Y.Fn) late (Y.nearby 0) := by simpa using! nearby_sec (Y := Y) (l := late.1) (s := 0) (D := 0) (.of_forall fun _ => zero_mem _)
    simpa only [sum_fn] using! sum_induction (s := univ) (fun i j => emb Y.C Y.Fn (κ (single i i 1)) * u j i) (Tendsto · late (Y.nearby 0))
      (fun _ _ a b => by simpa using nearby_sub convex_zero a (nearby_sub convex_zero zero b)) zero fun i _ _ v => ((h i).1.eventually (eventually_const_mul v)).mono fun _ h => h _
  · have z : (Fintype.card Φ : ℝ) ≠ 0 := by positivity
    simpa [norm_along' ((emb Y.C Y.Fn).toRingHom.comp κ) (c _), z] using (tendsto_finsetSum univ fun i _ => (h i).2).div_const (Fintype.card Φ : ℝ)

namespace Twist
variable (T : Twist Y) (Z : Shifts Y.C E)

def HasWeight (f : X.F) (w : E) : Prop := T.ψ (T.change.hom f) = ev (Y.flat.change.hom f) * od (emb Y.flat.K Y.flat.F (Z.op w))

variable {T Z} {f g : X.F} {v w : E}

theorem HasWeight.terms (h : T.HasWeight Z f w) : T.ψ (T.change.hom f) = .mk late fun j => ev (ground Y f) * emb Y.C Y.Fn (od (Z.κ j (slide _ w))) :=
  h.trans (.trans (congrArg₂ _ (move_flat _ f) (by rw [← map_oddEmbedding, Shifts.op, oddEmbedding_mk, emb_mk])) (map_mul ..).symm)

variable [Module ℚ E] [Countable E]

theorem HasWeight.mul (h : T.HasWeight Z f v) (k : T.HasWeight Z g w) : T.HasWeight Z (f * g) (v + w) := by
  unfold HasWeight at *
  simp only [show Z.op (v + w) = Z.op v * Z.op w from Z.char.map_add_eq_mul .., map_mul, h, k]
  exact (commute_evenEmbedding_oddEmbedding ..).symm.mul_mul_mul_comm ..

theorem HasWeight.fix {φ} (h : T.HasWeight Z ((X.chart n).x φ) 0) : T.ψ (T.change.hom ((X.chart n).x φ)) = Y.flat.change.hom ((X.chart n).x φ) := by
  rw [h, show Z.op 0 = 1 from Z.char.map_zero_eq_one, map_one, map_one, mul_one]; exact (Y.flat.variety n).ev_x φ

end Twist

namespace Grading
variable (S : Grading X n₀)

instance : DecidableEq S.E := Classical.decEq _

variable (Y) in
structure Twisted extends Twist Y where
  shifts : Shifts Y.C S.E
  half (j : ℕ) (m : Matrix _ _ ℚ) : ∃ c, shifts.κ j m = ev c
  even : J = TestsBoundedBy.even
  same (c : X.k) : change.j c = Y.flat.change.j c
  scalar (n : ℕ) (ψ : X.E n) : toTwist.HasWeight shifts ((X.chart n).x ψ) (S.exp n ψ)
  bases (n : ℕ) : ∀ᶠ i in late, ∀ b ∈ (X.chart n).base i, toTwist.HasWeight shifts b (S.weight n i b)

instance : Nonempty (S.Twisted Y) := by
  obtain ⟨Z, half⟩ : ∃ Z : Shifts Y.C S.E, ∀ j m, ∃ c, Z.κ j m = ev c :=
    let Z := Classical.arbitrary (Shifts Y.C S.E); ⟨{ Z with κ j := ev.comp (Z.κ j) }, fun _ _ => ⟨_, rfl⟩⟩
  have R := Line.rational X.k X.F S.E
  have R' := Line.rational Y.flat.K Y.flat.F S.E
  obtain ⟨Δ, const, scalar, base⟩ := S.lift (emb X.F R.G) R.x R.fixed R.independent
  obtain ⟨ψ, rank, old, new⟩ := Z.exists_hom R'
  let c := (Change.same Δ fun a => (const a).trans (R.const a)).trans (R.lift R' Y.flat.change)
  have key {f w} (h : Δ f = emb X.F R.G f * R.x w) : ψ (c.hom f) = ev (Y.flat.change.hom f) * od (emb Y.flat.K Y.flat.F (Z.op w)) := by
    change ψ ((R.lift R' Y.flat.change).hom (Δ f)) = _
    rw [h, map_mul, map_mul, R.lift_hom_emb, R.lift_x, old, new]
  refine ⟨⟨R'.G, c, ψ, rank, TestsBoundedBy.even, fun a => by rw [← R'.const, old]; exact (map_ev ..).symm, fun n => (base n).mono fun i h D => ?_⟩,
    Z, half, rfl, DFunLike.congr_fun (R.lift_j R' Y.flat.change), fun n _ => key (scalar ..), fun n => (base n).mono fun _ h b m => key (h b m)⟩
  rintro _ ⟨_, ⟨φ, -, rfl⟩, b, m, rfl⟩
  refine ⟨_, (key (w := S.exp n φ + S.weight n i b) ?_).trans (congrArg _ (map_oddEmbedding ..).symm)⟩
  change Δ ((X.chart n).x φ * b) = emb X.F R.G ((X.chart n).x φ * b) * _
  rw [map_mul, map_mul, scalar, h b m, AddChar.map_add_eq_mul, (R.commute ..).mul_mul_mul_comm]

variable {S}

theorem Companion.isCompanion (C : S.Companion n) : IsCompanion X n₀ C.chart := ⟨C.x, C.vol, fun Y Q s q k => by
  obtain ⟨m, l, h⟩ := C.maps
  have f : C.chart.Maps (X.chart m) id (onward X n₀ m) := ⟨C.x ▸ (onward_spec l).1.x, by simpa using h⟩
  exact Y.sec_le (fun p => (congrArg Q ((onward_spec l).2 p)).le) (mem_of_chart (q.comp _) ((Chart.Maps.map (c := .id ..) f Y.change).mem k))⟩

theorem Companion.slight (C : S.Companion n) (J φ) : Tendsto (fun j => move J (ground Y (C.unit φ j))) late (slight Y) :=
  tendsto_slight.2 ⟨fun _ v => ((C.narrow φ).eventually (eventually_ground (Q := 0) .zero v J)).mono fun _ h => h _ (Submodule.subset_span ⟨_, rfl, rfl⟩),
    by simpa using C.rank φ⟩

end Grading

variable {Q D : Val (X.E n₀) → ℝ} {good : Set Y.Ring → Prop} {r ε : ℝ}

theorem IsCompanion.eventually_good {A} (h : IsCompanion X n₀ A) (k : OnMoves A Q D good) (z : 0 ≤ Q) (q : IsPolytope D) (pos : 0 < r) (le : Q + r • (X.chart n₀).H ≤ D)
    (p : 0 < ε) (J) : ∀ᶠ N : Set X.F in A.variety.sections Q, ∃ σ y B, IsSlight Y ε σ ∧ ‖y‖ ≤ ε ∧ (good B ∧ B ⊆ Y.all.sec (D ∘ X.val n₀)) ∧
      ∀ f ∈ N, σ * move J (ground Y f) ∈ around B y := by
  obtain ⟨δ, δ0, k⟩ := k
  obtain ⟨m, bound⟩ := (X.chart n₀).variety.exists_le A.polytope
  obtain ⟨s, s0, small⟩ := exists_pos_mul_lt pos (m : ℝ)
  obtain ⟨t, t0, lt, near⟩ := exists_margin (X.isConvex A.polytope) p s0 Y
  let V := (A.map Y.change).variety
  have sub : Q + (t : ℝ) • V.H ≤ D := le.trans' fun G => add_le_add le_rfl <| show t * A.H G ≤ r * (X.chart n₀).H G by
    have := A.variety.H_nonneg G; have := (X.chart n₀).variety.H_nonneg G
    grw [lt, show A.H G ≤ m * (X.chart n₀).H G from bound G, ← small]; linarith
  filter_upwards [(A.variety.tendsto_union.eventually (((A.change Y.change).tendsto_sections Q).eventually (k.and (V.eventually_move Q (Rat.cast_pos.2 t0) (lt_min δ0 p))))).curry.mono
    fun _ m => A.variety.one_mem_sections (A.variety.sections_mono z m), A.variety.eventually_finite Q] with N ⟨k, σ, mσ, unit, y, l, e⟩ fin
  have : ∀ f ∈ UltraPower.diag late '' (Y.change.hom '' (N ∪ 1)), ∃ b ∈ V.𝒜 D, y ∣ od σ * ev f - b :=
    Set.forall_mem_image.2 fun f m => (e f m).imp fun b h => ⟨V.𝒜_mono sub h.1, (commute_evenEmbedding_oddEmbedding _ σ).eq ▸ h.2⟩
  choose! b e using this
  obtain ⟨⟨g, a⟩, g', a'⟩ := And.intro (exists_copy J (fin.image (ground Y)).countable) (exists_copy TestsBoundedBy.even (fin.image (ground Y)).countable)
  obtain ⟨θ, swap⟩ := exists_swap (K := Y.C) (g' * g⁻¹) (fin.image (move J <| ground Y ·))
  obtain ⟨c, eq⟩ := UltraPower.mk_surjective late θ.1
  refine ⟨UltraPower.diag late (od σ) * emb Y.C Y.Fn θ, UltraPower.diag late y, _, ⟨?_, ?_⟩, by simpa using l.trans inf_le_right,
    ⟨k ⟨1, .inr rfl, map_one _⟩ b ⟨_, y, unit.map od, l.trans inf_le_left, e⟩, Set.image_subset_iff.2 (Set.image_subset_iff.2 fun f m => h.mem Y q (e f m).1)⟩, fun f m => ?_⟩
  · rw [← eq, ← fn_const]
    refine map_mul Y.fn (fun _ => od σ) _ ▸ nearby_sec (l := pure _) (s := id) ?_ near
    simpa using! Y.all.mul (h.mem Y (A.polytope.ratCast_smul t0.le) (V.axioms.move_mem TestsBoundedBy.odd mσ)) (Y.const_mem_sec c)
  · rw [isUnit_iff_rank.1 (((unit.map od).map _).mul (θ.isUnit.map _))]; linarith
  have i : UltraPower.diag late (Y.change.hom f) ∈ UltraPower.diag late '' (Y.change.hom '' (N ∪ 1)) := ⟨_, ⟨f, .inl m, rfl⟩, rfl⟩
  have : emb Y.C Y.Fn θ * move J (ground Y f) = ev (ground Y f) * emb Y.C Y.Fn θ := by
    rw [show ev (ground Y f) = (g' * g⁻¹) • move J (ground Y f) by rw [a _ ⟨f, m, rfl⟩, mul_smul, inv_smul_smul]; exact a' _ ⟨f, m, rfl⟩,
      swap _ ⟨f, m, rfl⟩, mul_assoc (_ * _), ← map_mul, θ.inv_mul, map_one, mul_one]
  rw [mul_assoc, this, ← mul_assoc]
  refine Submodule.smul_mem _ (MulOpposite.op θ.1) (Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨_, ⟨_, ⟨_, i, rfl⟩, rfl⟩, rfl⟩, _, map_dvd (UltraPower.diag late) (e _ i).2, ?_⟩)
  rw [map_sub, map_mul, map_ev]; exact add_sub_cancel ..

theorem Grading.Twisted.absorbsPads {S : Grading X n₀} (T : S.Twisted Y) (h : ∀ n ≥ n₀, ∃ C : S.Companion n, OnMoves C.chart Q D good) (poly : IsPolytope Q) (z : 0 ≤ Q)
    (q : IsPolytope D) (pos : 0 < r) (le : Q + r • (X.chart n₀).H ≤ D) : T.AbsorbsPads (fun _ _ B => good B ∧ B ⊆ Y.all.sec (D ∘ X.val n₀)) Q := fun ε p => by
  filter_upwards [eventually_le_chartIndex n₀] with n l
  obtain ⟨δ, δ0, small, mul⟩ := exists_slight_mul Y p
  obtain ⟨⟨C, k⟩, J, vacate⟩ := And.intro (h n l) (exists_vacate (F := Y.Fn))
  obtain ⟨s, s0, cancel⟩ := C.cancel _ (eventually_monomials C.chart.variety.toPads (C.isCompanion.eventually_good k z q pos le δ0 J))
  obtain ⟨t, t0, lt⟩ := exists_rat_btwn s0
  refine ⟨t, t0, (cancel.and (T.bases n)).mono fun i ⟨cancel, base⟩ => ?_⟩
  let Γ := {φ ∈ (X.chart n).grid i | ∀ G : Val _, G φ ≤ widen Q n t G}
  have : Finite Γ := (X.chart n).finite_grid i _
  choose φ inner outer using fun ψ : Γ => exists_summand poly ((X.chart n).polytope.ratCast_smul (Rat.cast_pos.1 t0).le) (onward X n₀ n) ψ.2.2
  let ψ (a : Γ) := a.1 - onward X n₀ n (φ a)
  let f (k : Γ × (X.chart n).base i) := (X.chart n₀).x (φ k.1) * ((X.chart n).x (ψ k.1) * k.2)
  let w (k : Γ × (X.chart n).base i) := S.exp n (ψ k.1) + S.weight n i k.2
  refine ⟨_, fun k j => ev (ground Y (f k)) * emb Y.C Y.Fn (od (T.shifts.κ j (slide _ (w k)))), ?_, .of_forall fun j => ?_⟩
  · rintro _ ⟨_, ⟨a, m, rfl⟩, b, k, rfl⟩
    have := (T.scalar n₀ (φ ⟨a, m⟩)).mul ((T.scalar n (ψ ⟨a, m⟩)).mul (base b k))
    rw [S.exp_eq, AddMonoidHom.zero_apply, zero_add] at this
    refine ⟨(⟨a, m⟩, ⟨b, k⟩), .trans (congrArg _ (congrArg _ ?_)) this.terms⟩
    rw [← mul_assoc, show (X.chart n₀).x _ = _ from (onward_spec l).1.x _, ← AddChar.map_add_eq_mul, add_sub_cancel]
  let κ := (emb Y.C Y.Fn).toRingHom.comp (od.comp (T.shifts.κ j))
  let u (J) (m : ℕ) (a : S.E) := od (od (move J (ground Y (C.unit a m))))
  have comm m a : Commute (κ m) (od (od a)) := by
    obtain ⟨c, e⟩ := T.half j m
    change Commute (emb Y.C Y.Fn (od (T.shifts.κ j m))) _
    rw [e, map_oddEmbedding, map_ev]; exact (commute_evenEmbedding_oddEmbedding ..).map od
  have comm' m a : Commute (κ m) (ev a) := (map_oddEmbedding (emb Y.C Y.Fn) _ ▸ (commute_evenEmbedding_oddEmbedding ..).symm :)
  have := (T.shifts.nonempty j).to_subtype
  have lim J (e : T.shifts.Φ j → S.E) : ∀ᶠ m in late, IsSlight Y δ (along' κ (u J m <| e ·)) := (slight_along' _ (fun _ _ _ => comm ..) fun a =>
    (C.slight (J.trans (TestsBoundedBy.odd.trans TestsBoundedBy.odd)) (e a)).congr fun _ => by simp only [← move_trans]; rfl).eventually (hasBasis_slight.mem_of_mem δ0)
  obtain ⟨m, moved, left, right⟩ := ((cancel (Set.finite_range ψ).toFinset (T.shifts.Φ j) (by
    simp only [Set.Finite.mem_toFinset]; exact Set.forall_mem_range.2 fun a G => (outer a G).trans (mul_le_mul_of_nonneg_right lt.le ((X.chart n).variety.H_nonneg G)))).and
      ((lim TestsBoundedBy.even (↑)).and (lim TestsBoundedBy.odd (-·.1)))).exists
  obtain ⟨σ, y, B, slight, few, ok, mem⟩ := moved _ (Set.finite_range φ) (Set.forall_mem_range.2 inner)
  refine ⟨_, _, y, B, mul slight left, right.mono (by linarith), by linarith, ⟨ok, fun c => ?_⟩, fun k => ?_⟩
  · rw [T.even, hom_move]; exact .sum_right _ _ _ fun _ _ => (comm' ..).symm.mul_right (commute_evenEmbedding_oddEmbedding ..)
  beta_reduce
  rw [mul_assoc σ, mul_assoc σ, show emb Y.C Y.Fn (od (T.shifts.κ j (slide _ (w k)))) = κ (slide _ (w k)) from rfl,
    along'_mul κ (fun _ _ => comm ..) (fun _ _ => comm ..) (comm' · _)]
  simp only [mul_sum]
  refine sum_mem fun a _ => sum_mem fun b _ => ?_
  by_cases e : w k + b = a
  swap
  · simp [slide, e]
  rw [← mul_assoc]
  refine Submodule.smul_mem _ (MulOpposite.op (od (T.shifts.κ j _))) (Set.mem_of_eq_of_mem (congrArg _ ?_)
    (mem _ (Set.mul_mem_mul (Set.mem_image_of_mem _ (Set.mem_range_self k.1)) ⟨ψ k.1, by simp, k.2, k.2.2, b, b.2, rfl⟩)))
  rw [← C.chart.variety.ev_x, ← mul_assoc (ev _), ← map_mul ev, map_mul (ground Y) (ev _), map_ev, map_oddEmbedding, vacate, ← (commute_evenEmbedding_oddEmbedding ..).eq, mul_assoc, ← e]
  simp only [map_mul (ground Y) (ev _), map_ev, map_oddEmbedding, map_mul od, f, ← C.x]; rfl

end FormsAsCovers.Summit.Transport
