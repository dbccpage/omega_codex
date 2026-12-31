import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Frames
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Different.ApproximateIsomorphism
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Tower

namespace FormsAsCovers.Blur.ModuleRanks.Models
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span span_le)
variable {K F ι : Type} [OpField K] [OpField F] [Consts K F] {δ δ' r r' ε ν : ℝ} {A B C : ι → Set F} {d : ℕ}

variable (K) in
def Like (δ r : ℝ) (A B : ι → Set F) : Prop := ∃ θ : Fˣ, ∀ t, Close K δ r ((θ.1 * ·) '' A t) (B t) ∧ Close K δ r (B t) ((θ.1 * ·) '' A t)

namespace Like

theorem of_close (h : ∀ t, Close K δ r (A t) (B t) ∧ Close K δ r (B t) (A t)) : Like K δ r A B := ⟨1, by simpa⟩

theorem weaken (h : Like K δ r A B) (a : δ ≤ δ') (b : r ≤ r') : Like K δ' r' A B := h.imp fun _ h t => ⟨(h t).1.weaken a b, (h t).2.weaken a b⟩

theorem symm : Like K δ r A B → Like K δ r B A
  | ⟨θ, h⟩ => ⟨θ⁻¹, fun t => by simpa only [image_image, Units.inv_mul_cancel_left, image_id'] using And.intro ((h t).2.lmul θ⁻¹.1) ((h t).1.lmul θ⁻¹.1)⟩

theorem trans : Like K δ r A B → Like K δ' r' B C → Like K (δ + δ') (r + r') A C
  | ⟨θ, h⟩, ⟨θ', k⟩ => ⟨θ' * θ, fun t => by
    simpa only [image_image, Units.val_mul, mul_assoc, add_comm δ', add_comm r'] using And.intro (((h t).1.lmul θ').trans (k t).1) ((k t).2.trans ((h t).2.lmul θ'))⟩

theorem const (q : K) : Like K δ r A B → Like K (‖q‖ * δ) (‖q‖ * r) (fun t => tens (A t) {emb K F q}) fun t => tens (B t) {emb K F q}
  | ⟨θ, h⟩ => ⟨θ.map ev.toMonoidHom, fun t => by
    convert And.intro ((h t).1.const q) ((h t).2.const q) using 2 <;> simp only [tens_eq, image_image2, image2_image_left, map_mul, mul_assoc] <;> rfl⟩

theorem copy [Serves K F] [Countable ι] (fin : ∀ t, (A t).Finite) (g : 𝔖) (e : ∀ t, (g • ·) '' A t = B t) : Like K 0 0 A B := by
  obtain ⟨x, sub⟩ := countable_iff_exists_subset_range.1 (countable_iUnion fun t => (fin t).countable)
  obtain ⟨_, ⟨θ, rfl⟩, -, k⟩ := Serves.out (K := K) g ∅ x countable_empty (by simp)
  replace k {t s} (m : s ∈ A t) : emb K F θ * s = g • s * emb K F θ := by obtain ⟨n, rfl⟩ := sub (mem_iUnion_of_mem t m); exact k n
  refine ⟨θ.map (emb K F).toRingHom.toMonoidHom, fun t => e t ▸ ⟨(Close.refl _).mono ?_ subset_span, (Close.refl _).mono ?_ subset_span⟩⟩ <;> rintro _ ⟨s, m, rfl⟩
  · exact mem_of_eq_of_mem (k m) (Submodule.smul_mem _ (MulOpposite.op θ.1) (subset_span ⟨s, m, rfl⟩))
  · refine mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (MulOpposite.op θ⁻¹.1) (subset_span ⟨s, m, rfl⟩))
    change g • s = emb K F θ * s * emb K F θ⁻¹.1; rw [k m, mul_assoc, ← map_mul]; simp

theorem od [Serves K F] [Countable ι] (fin : ∀ t, (A t).Finite) : Like K 0 0 A (od '' A ·) :=
  let ⟨g, e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (countable_iUnion fun t => (fin t).countable)
  copy fin g fun t => image_congr fun s m => (e s (mem_iUnion_of_mem t m)).symm

theorem of_rank {q q' : K} (h : ‖q‖ = ‖q'‖) (A : ι → Set F) : Like K 0 0 (fun t => tens (A t) {emb K F q}) fun t => tens (A t) {emb K F q'} := by
  obtain ⟨a, reg⟩ := OpField.regular q
  obtain ⟨a', reg'⟩ := OpField.regular q'
  obtain ⟨_, ⟨u, rfl⟩, e⟩ := exists_conjugate (e := q' * a') (f := q * a) (by rw [← mul_assoc, reg']) (by rw [← mul_assoc, reg]) (by rw [rank_mul_quasi reg, rank_mul_quasi reg', h])
  have key {p p' : K} (t) : p' ∣ p → Close K 0 0 (tens (A t) {emb K F p}) (tens (A t) {emb K F p'}) := fun ⟨c, e⟩ =>
    (Close.refl _).mono (tens_subset_span subset_span (singleton_subset_iff.2 (Submodule.mem_span_singleton.2 ⟨.op c, by simp [e]⟩))) subset_span
  refine ⟨u.map (Variety.od.comp (emb K F).toRingHom).toMonoidHom, fun t => ?_⟩
  convert And.intro (key (p := u * q) (p' := q') t ⟨a' * u * q, by rw [← mul_assoc, ← mul_assoc, e, mul_assoc, reg]⟩)
    (key (p := q') (p' := u * q) t ⟨a * u⁻¹ * q', by rw [← mul_assoc, ← mul_assoc, mul_assoc u.1, ← e]; simp [reg']⟩) using 2 <;>
    simp only [tens_eq, image2_singleton_right, image_image, map_mul, (commute_evenEmbedding_oddEmbedding _ (emb K F u)).left_comm] <;> rfl

end Like

theorem exists_middle : ∃ g : 𝔖, ∀ A B C D : Set F, (g • ·) '' tens (tens A B) (tens C D) = tens (tens A C) (tens B D) := by
  obtain ⟨g, g₁, g₂, g₃⟩ := True.exists_swap (odd.trans even) (even.trans odd) fun _ _ => even_ne_odd _ _
  refine ⟨g, fun A B C D => ?_⟩
  simp only [tens_eq, image_image2]
  refine image2_image2_image2_comm fun a b c e => ?_
  rw [map_mul, map_mul, map_mul, map_mul, (commute_evenEmbedding_oddEmbedding (od c) (ev b)).mul_mul_mul_comm]
  simp only [smul_mul', ev, od, moveHom_apply, move_move']
  rw [smul_move g₁, smul_move g₂]; congr 2
  · exact smul_move (fun s => g₃ (even (even s)) (fun _ => GaussianFoundations.TestsBoundedBy.even.injective.ne (even_ne_odd _ _).symm) fun _ => (even_ne_odd _ _).symm) _
  · exact smul_move (fun s => g₃ (odd (odd s)) (fun _ => even_ne_odd _ _) fun _ => GaussianFoundations.TestsBoundedBy.odd.injective.ne (even_ne_odd _ _)) _

theorem like_middle [Serves K F] [Countable ι] {p q q' : K} (a : ∀ t, (A t).Finite) (b : ∀ t, (B t).Finite) (h : ‖p‖ * ‖q‖ = ‖q'‖) :
    Like K 0 0 (fun t => tens (tens (A t) {emb K F p}) (tens (B t) {emb K F q})) fun t => tens (tens (A t) (B t)) {emb K F q'} := by
  obtain ⟨g, e⟩ := exists_middle (F := F)
  simpa using (Like.copy (K := K) (fun t => finite_tens (finite_tens (a t) (finite_singleton (emb K F p))) (finite_tens (b t) (finite_singleton (emb K F q)))) g
    fun t => by rw [e, tens_pair, map_mul, map_ev, map_oddEmbedding]).trans (.of_rank ((norm_even_mul_odd p q).trans h) fun t => tens (A t) (B t))

theorem Like.pack [Serves K F] [Countable ι] {U : Set F} {q q' : K} {ρ : ℝ} (h : Like K δ r (fun t => tens (A t) U) C) (a : ∀ t, (A t).Finite) (fin : U.Finite)
    (dim : Close K 0 ρ U ∅) (one : 1 ≤ ρ) (rank : ‖q‖ * ρ⁻¹ = ‖q'‖) :
    ∃ u : F, ‖u‖ ≤ ρ⁻¹ ∧ Like K (‖q'‖ * δ) (‖q'‖ * r) (fun t => tens (tens (A t) {emb K F q}) {u}) fun t => tens (C t) {emb K F q'} := by
  obtain ⟨p, -, n⟩ := exists_idempotent K (r := ρ⁻¹) (by positivity) (inv_le_one_of_one_le₀ one)
  obtain ⟨u, mem, gen⟩ := exists_generator (empty_tens (F := F) ▸ dim.const p) (finite_tens fin (finite_singleton _)) (n ▸ inv_mul_le_one)
  refine ⟨u, (rank_of_span (mem rfl)).trans (by simp [n]), ((Like.of_close (δ := 0) (r := 0) fun t => ?_).trans
    ((like_middle a (fun _ => fin) (n ▸ rank)).trans (h.const q'))).weaken (by simp) (by simp)⟩
  exact ⟨(Close.refl _).mono (tens_subset_span subset_span mem) subset_span, by simpa using (gen.tens_right (finite_tens (a t) (finite_singleton (emb K F q)))).comm⟩

theorem close_split {A B : Set F} (h : Close K δ r (B ∪ A) ∅) : ∃ s, Close K δ s A ∅ ∧ Close K δ (r - s) B A := by
  obtain ⟨p, y, n, l⟩ := h
  rw [union_comm, Submodule.span_union, Rk.sup_left, ← sup_assoc, ← Submodule.span_union, union_empty] at l
  obtain ⟨f, f'⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top l)
  replace l := ENNReal.toReal_le_of_le_ofReal p l
  rw [ENNReal.toReal_add f f', ← le_sub_iff_add_le'] at l
  exact ⟨_, ⟨ENNReal.toReal_nonneg, y, n, (ENNReal.ofReal_toReal f).ge⟩, ENNReal.toReal_nonneg.trans l, y, n, (ENNReal.ofReal_toReal f').ge.trans (ENNReal.ofReal_le_ofReal l)⟩

theorem stable_long {κ : ℕ → ℕ} {S : ℕ → Set F} {v : ℝ} (h : IsStable K late κ S v) (pos : ∀ i, 0 < κ i) (z : 0 < v) (p : 0 < ε) :
    ∀ᶠ i in late, ∀ {δ s}, Close K δ s (S i) ∅ → κ i * v * (1 - ε - δ) ≤ s := (stable_lower h z le_rfl (sub_lt_self 1 p)).mono fun i l δ s k => by
  have : 0 < κ i * v := mul_pos (Nat.cast_pos.2 (pos i)) z
  rw [← le_div_iff₀' this]; linarith [(k.weaken le_rfl (mul_div_cancel₀ s this.ne').ge).excess (div_nonneg k.1 this.le)]

variable [Serves K F] [NeZero d] {X X' : Tower K F late Unit d}

set_option maxHeartbeats 800000 in
theorem exists_system (h : X.Above X') (T : Finset ℚ) (p : 0 < ε) : ∀ᶠ n in late, ∀ᶠ i in late, ∃ U : Set F, U.Finite ∧ Close K 0 (X.κ i * (X.v / X'.v) / X'.κ n) U ∅ ∧
    ∀ t ∈ T, Close K ε (X.κ i * ε) (tens (od '' X'.pad (fun _ => t) n) U) (od '' X.pad (fun _ => t) i) ∧
      Close K ε (X.κ i * ε) (od '' X.pad (fun _ => t) i) (tens (od '' X'.pad (fun _ => t) n) U) := by
  have v := X.v_pos; have v' := X'.v_pos
  obtain ⟨B, meter⟩ := h.exists_meter
  obtain ⟨τ, pτ, top⟩ := ((eventually_gt_atTop (0 : ℚ)).and (T.eventually_all.2 fun t _ => eventually_gt_atTop t)).exists
  have pos {t : ℚ} (z : 0 < t) : Pos fun _ : Unit => t := fun _ => z
  let a (t : ℚ) := monomial d fun _ : Unit => t
  obtain ⟨η, z, two, small⟩ : ∃ η > 0, 2 * η < ε ∧ ∀ t ∈ T, η * (4 + X.v / X'.v + 2 * X.v * a t + 6 * X.v * a τ) < ε :=
    (((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)).and
      (T.eventually_all.2 fun t _ => (Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa))).exists_gt
  have facts (X : Tower K F late Unit d) {t} (q : 0 < t) :=
    have s := isStable_odd_image (X.stable (pos q)) (X.finite _); have v := mul_pos X.v_pos ((pos q).monomial d); (stable_close s v.le z).and (stable_long s X.κ_pos v z)
  obtain ⟨e, iso, le⟩ := ((h.exists_iso meter (pos pτ) z).and (T.eventually_all.2 fun t _ => meter.le (fun _ => t) z)).exists
  choose c mem using fun t m => X'.nonempty (pos (sub_pos.2 (top t m)))
  filter_upwards [iso, T.eventually_all.2 le, facts X' pτ, eventually_all.2 fun t : T => eventually_imp_distrib_left.2 fun q : 0 < t.1 => (facts X' q).and (X'.smul (pos q) (mem t t.2))]
    with n iso le ⟨dim', _⟩ early
  filter_upwards [iso, T.eventually_all.2 le, facts X pτ, T.eventually_all.2 fun t _ => eventually_imp_distrib_left.2 (facts X (t := t)),
    ((Dense.tendsto_unit X).atTop_mul_const z).eventually_ge_atTop (X'.κ n * (X'.v * a τ + η))] with i ⟨u, sub, iso⟩ le ⟨_, long⟩ dim big
  have κ0 : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)
  have κ1 : (0 : ℝ) < X'.κ n := Nat.cast_pos.2 (X'.κ_pos n)
  have card : Close K 0 (X.κ i * (X.v / X'.v) / X'.κ n) (range (Fin.tail u)) ∅ := by
    rw [← iUnion_singleton_eq_range]; exact (Close.iUnion fun _ => close_single _).weaken (by simp) (by simpa using Nat.floor_le (by positivity))
  refine ⟨_, finite_range _, card, fun t m => ?_⟩
  replace le : Close K η (X.κ i * η) (tens (od '' X'.pad (fun _ => t) n) (range (Fin.tail u))) _ :=
    (Close.of_excess κ0.le (le t m)).mono (tens_subset_span subset_span (range_subset_iff.2 fun _ => sub _)) subset_span
  refine ⟨le.weaken (by linarith) (by gcongr; linarith), ?_⟩
  by_cases q : 0 < t; swap
  · exact ((Close.refl _).subset (by simp [X.empty (t := fun _ => t) fun h => q (h ())]) le_rfl).weaken p.le (by positivity)
  obtain ⟨⟨-, long'⟩, inc⟩ := early ⟨t, m⟩ q
  have scalar := X'.scalar (mem t m)
  replace inc : (c t m * ·) '' (od '' X'.pad (fun _ => t) n) ⊆ od '' X'.pad (fun _ => τ) n := by
    simpa only [image_image, map_mul, scalar.odd_eq_self, Pi.add_def, sub_add_cancel] using image_mono (f := od) inc
  obtain ⟨s, s₁, s₂⟩ := close_split (dim'.subset (union_subset le_rfl inc) le_rfl)
  obtain ⟨c', inv⟩ := scalar.1.exists_left_inv
  replace s₁ := long' (δ := η) (s := s) (by simpa only [image_image, ← mul_assoc, inv, one_mul, image_empty] using s₁.lmul c')
  obtain ⟨s', s₃, s₄⟩ := close_split (le.union.trans (dim t m q).1)
  have drop := (((close_single (K := K) (u 0)).subset le_rfl (empty_subset (range (Fin.tail u)))).union.tens dim').comm
  rw [union_singleton, ← Fin.range_fin_succ] at drop
  have := long (((iso.trans drop).trans (s₂.tens card)).trans (δ' := η + η) (r' := s') (by
    simpa only [tens_eq, image_image2, image2_image_left, map_mul, scalar.ev_eq, mul_assoc, image_empty] using s₃.lmul (c t m)))
  refine s₄.weaken (by linarith) ?_
  replace s₁ : X.κ i * (X.v / X'.v) / X'.κ n * (X'.κ n * (X'.v * a τ + η) - s) ≤ X.κ i * (X.v * a τ + X.v / X'.v * η - X.v * a t * (1 - η - η)) := by
    grw [← s₁]; exact le_of_eq (by simp only [a]; field_simp)
  linear_combination this + s₁ + big + mul_le_mul_of_nonneg_left (small t m).le κ0.le

variable (X) in
def Extends (ν ε : ℝ) (T : Finset ℚ) (ω : ℝ) (B : ℚ → Set F) : Prop := ∀ᶠ i in late, ∃ u : F, ‖u‖ * ω ≤ ν / X.v / X.κ i ∧
  Like K (ε * (ν / X.v / X.κ i)) ε (fun t : T => tens (B t) {u}) fun t => cut K (ν / X.v / X.κ i) (X.pad (fun _ => t) i)

theorem eventually_extends (h : X.Above X') (pν : 0 < ν) (T : Finset ℚ) (p : 0 < ε) :
    ∀ᶠ n in late, ∀ q : K, ‖q‖ = ν / X'.v / X'.κ n → Extends X ν ε T ‖q‖ fun t => tens (X'.pad (fun _ => t) n) {emb K F q} := by
  have v := X.v_pos; have v' := X'.v_pos
  refine (exists_system h T (ε := min ε (ε / (ν / X.v))) (by positivity)).mono fun n k q rank => ?_
  have κ1 : (0 : ℝ) < X'.κ n := Nat.cast_pos.2 (X'.κ_pos n)
  filter_upwards [k, (Dense.tendsto_unit X).eventually_ge_atTop (ν / X.v),
    (((Dense.tendsto_unit X).atTop_mul_const (div_pos v v')).atTop_div_const κ1).eventually_ge_atTop 1] with i ⟨U, fin, dim, k⟩ big one
  have κ0 : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)
  have cut := rank_constantOfNorm (K := K) (by positivity) ((div_le_one κ0).2 big)
  obtain ⟨g, e⟩ := exists_move_on GaussianFoundations.TestsBoundedBy.odd (countable_iUnion fun t : T => (X'.finite (fun _ => t) n).countable)
  have a (s : F) : GaussianFoundations.TestsBoundedBy.spare g • ev s = ev (g • s) := (move_smul _ (by simp) s).symm
  have b (s : F) : GaussianFoundations.TestsBoundedBy.spare g • od s = od s := smul_move (by simp) s
  have := ((Like.copy (K := K) (fun t : T => finite_tens (X'.finite (fun _ => t) n) fin) (GaussianFoundations.TestsBoundedBy.spare g) fun t => by
    simp only [tens_eq, image_image2, image2_image_left, smul_mul', a, b]
    exact image2_congr fun s m _ _ => by rw [← e s (mem_iUnion_of_mem t m)]; rfl).trans (.of_close fun t : T => k t t.2)).trans (Like.od fun _ => X.finite ..).symm
  obtain ⟨u, l, like⟩ := this.pack (q := q) (q' := constantOfNorm K (ν / X.v / X.κ i)) (fun _ => X'.finite ..) fin dim one (by rw [rank, cut]; field_simp)
  refine ⟨u, by grw [l, rank]; exact le_of_eq (by field_simp), like.weaken ?_ ?_⟩ <;> rw [cut]
  · grw [min_le_left]; linarith
  · grw [min_le_right]; exact le_of_eq (by field_simp; ring)

end FormsAsCovers.Blur.ModuleRanks.Models
