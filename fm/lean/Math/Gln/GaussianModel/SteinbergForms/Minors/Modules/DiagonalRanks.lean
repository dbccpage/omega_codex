import Gln.GaussianModel.SteinbergForms.Minors.Modules.HilbertPolynomial
import Gln.GaussianModel.SteinbergForms.Minors.Modules.TaylorAlternatingExponentials

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology Finset IsNilpotent
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Picard (Line)
open Cell (simplex)

section
variable {J A : Type} [CommRing A] [Algebra ℝ A] [Algebra ℚ A] {E : J → A} (nil : ∀ j, IsNilpotent (E j))
include nil

theorem continuous_exp (φ : A →ₗ[ℝ] ℝ) (s : Finset J) (y) : Continuous fun t : J → ℝ => φ (y * ∏ j ∈ s, exp (-t j • E j)) := by
  induction s using cons_induction generalizing y with
  | empty => exact continuous_const (y := φ (y * 1))
  | cons j s _ h =>
    simp only [prod_cons, ← mul_assoc, exp_smul_eq (nil j).choose_spec, mul_sum, sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul]
    exact continuous_finsetSum _ fun k _ => Continuous.mul (f := fun t : J → ℝ => (-t j) ^ k / k.factorial) (by fun_prop) (h _)

omit [Algebra ℝ A] in
theorem exp_add_sum (s : Finset J) {y} (n : IsNilpotent y) : exp (y + ∑ j ∈ s, E j) = exp y * ∏ j ∈ s, exp (E j) := by
  induction s using cons_induction generalizing y with
  | empty => simp
  | cons j s _ h => rw [sum_cons, ← add_assoc, h ((Commute.all ..).isNilpotent_add n (nil j)), exp_add_of_commute (.all ..) n (nil j), prod_cons, mul_assoc]

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι J : Type} [MulAction G P] [Fintype ι] [DecidableEq ι] [Fintype J] {S : Variety Ω G P}

set_option linter.unusedSectionVars false

theorem inf_pairs_le [DecidableEq J] {n} (B : StarFamily ι (Fin n) S) {T : Tuple Ω G P ι} (off : ∀ j, Disjoint T.sites (B.T j).sites) {a b : J → ι}
    (inj : (Sum.elim a b).Injective) {X : J → Ω.Sub Unit} (o : ∀ j, On ((T.frame (a j)).sites ∪ (T.frame (b j)).sites) (X j)) {j}
    (le : X j ≤ (T.frame (a j)).space ⊓ (T.frame (b j)).space) {s s' : Finset J} (p : j ∉ s) (q : j ∉ s') (α β) :
    T.space ⊓ s.inf X ⊓ ((insert j s').sup X ⊔ hang (B.T none) T β ⊔ B.starDiagonals univ α) ≤
      T.space ⊓ (insert j s).inf X ⊔ (s'.sup X ⊔ hang (B.T none) T β ⊔ B.starDiagonals univ α) := by
  obtain ⟨H, d, room⟩ := B.exists_rooms T.countable off
  let F (i) := (T.frame i).sites ∪ H i
  replace d : Pairwise fun i j => Disjoint (F i) (F j) := fun i j n =>
    .union_left ((T.disjoint n).union_right ((room j).off.mono_left (T.subset_sites i))) (((room i).off.symm.mono_right (T.subset_sites j)).union_right (d n))
  let Q := F (a j) ∪ F (b j)
  have far {i} (p : i ≠ a j) (q : i ≠ b j) : F i ⊆ Qᶜ := ((d p).union_right (d q)).subset_compl_right
  have other {k} (n : k ≠ j) : On Qᶜ (X k) := On.mono (o k) <| Set.union_subset
    (Set.subset_union_left.trans (far (inj.ne (Sum.inl_injective.ne n)) (inj.ne (Sum.inl_ne_inr (a := k) (b := j)))))
    (Set.subset_union_left.trans (far (inj.ne (Sum.inr_ne_inl (a := j) (b := k))) (inj.ne (Sum.inr_injective.ne n))))
  let Split (W : Ω.Sub Unit) := ∃ x y, On Q x ∧ On Qᶜ y ∧ x ⊔ y = W
  have sup {V W} : Split V → Split W → Split (V ⊔ W) := by
    rintro ⟨_, _, a, b, rfl⟩ ⟨_, _, c, d, rfl⟩; exact ⟨_, _, Class.sup _ a c, Class.sup _ b d, sup_sup_sup_comm ..⟩
  have out {W} (o : On Qᶜ W) : Split W := ⟨⊥, W, Class.bot _, o, by simp⟩
  have all {W : ι → _} (o : ∀ i, On (F i) (W i)) : Split (univ.sup W) := sup_induction (out (Class.bot _)) (fun _ h _ => sup h) fun i _ => by
    by_cases! h : i = a j ∨ i = b j
    exacts [⟨W i, ⊥, by obtain rfl | rfl := h; exacts [On.inl (o _), On.inr (o _)], Class.bot _, by simp⟩, out (On.mono (o i) (far h.1 h.2))]
  obtain ⟨x, y, ox, oy, e⟩ : Split (s'.sup X ⊔ hang (B.T none) T β ⊔ B.starDiagonals univ α) :=
    sup (sup (sup_induction (out (Class.bot _)) (fun _ h _ => sup h) fun _ m => out (other (ne_of_mem_of_not_mem m q)))
      (all fun i => on_D (((B.subset_sitesAt ..).trans (room i).subset).trans Set.subset_union_right) Set.subset_union_left))
      (B.ties_eq_sup_starRelationsAt .. ▸ all fun i => On.inr (B.on_at _ α i (room i).subset).2)
  let N := Finset.inf {a j, b j}ᶜ (T.frame · |>.space) ⊓ s.inf X
  have on : On Qᶜ N := Class.inf _ (Class.finsetInf _ fun i m => On.mono (Frame.on_space _) (Set.subset_union_left.trans
    (far (by rintro rfl; simp at m) (by rintro rfl; simp at m)))) (Class.finsetInf _ fun _ m => other (ne_of_mem_of_not_mem m p))
  have oj : On Q (X j) := On.mono (o j) (Set.union_subset_union Set.subset_union_left Set.subset_union_left)
  have k := le_inf inf_le_left (inf_sup_le_of_indep (On.indep_compl (Class.sup _ oj ox) on).symm (On.indep_compl (Class.sup _ oj ox) oy).symm)
  rw [sup_comm (N ⊓ y), ← inf_sup_assoc_of_le _ (inf_le_left (a := N) (b := y)), (On.indep_compl oj on).symm.inf_sup (On.indep_compl ox on).symm] at k
  have top : T.space = (T.frame (a j)).space ⊓ (T.frame (b j)).space ⊓ Finset.inf {a j, b j}ᶜ (T.frame · |>.space) := by
    rw [Tuple.space, ← union_compl {a j, b j}, inf_union]; simp
  rw [sup_insert, inf_insert]; unfold N at k; order only [k, e, top, le]

theorem emb_inf {K : Lin} [Tensor K] [Complete K] (f : SitedFieldEmbedding K Ω) (N : K.Sub Unit) (X : J → K.Sub Unit) (s : Finset J) :
    f (N ⊓ ⨅ j : s, X j) = f N ⊓ s.inf (f <| X ·) := by rw [iInf_subtype, ← Finset.inf_eq_iInf]; simp

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {O : Over K S} {R R' : Roots K ι} {A : R.At} {e : J → Edge ι} {t : J → ℝ}
  {k : ι → Fin 2 → ℕ} {μ : Lines ι}

abbrev graph (e : Edge ι) : Lines ι := ⟨_, graph_mem e⟩
abbrev twist (e : Edge ι) : Lines ι := ⟨_, twist_mem e⟩

theorem canons_graph (e : Edge ι) : canonicalPowerProduct₂ ι (degree (graph e)) = twist e := Subtype.ext (by rw [degree_graph, ← e.twist_eq])

theorem Vanishes.smul {n} (h : Vanishes μ e n) (k) (q : ℕ) : Vanishes (canonicalPowerProduct₂ ι k + q • μ) e (n · * q) := fun g z => by
  simp only [map_add, map_nsmul]; simp [h g z, mul_pow, pow_mul, prod_pow, mul_assoc]

variable (e t) in
def ThicknessBoundedByTwist : Prop := ∀ i a, ∑ j, t j * degree (graph (e j)) i a < 1

theorem isOpen_thicknessBoundedByTwist (e : J → Edge ι) : IsOpen {t | ThicknessBoundedByTwist e t} := by
  simp only [ThicknessBoundedByTwist, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt (by fun_prop) continuous_const

theorem ThicknessBoundedByTwist.eventually (p : ThicknessBoundedByTwist e t) (big : 1 ≤ k) {n : ℕ → J → ℕ} (lim : Tendsto (fun u j => (n u j / u : ℝ)) atTop (𝓝 t)) : ∀ᶠ u in atTop,
    ∃ μ ∈ (cox σ ι).cone, degree μ = u • k ∧ Vanishes μ e (n u) ∧ μ + ∑ j, n u j • twist (e j) = u • canonicalPowerProduct₂ ι k + ∑ j, n u j • graph (e j) := by
  filter_upwards [lim ((isOpen_thicknessBoundedByTwist e).mem_nhds p), eventually_gt_atTop 0] with u p pos
  have l (i a) : degree (∑ j, n u j • graph (e j)) i a < u * k i a := lt_of_lt_of_le (by
    have := p i a
    simp only [div_mul_eq_mul_div, ← sum_div, div_lt_one (Nat.cast_pos.2 pos : (0 : ℝ) < u)] at this
    simp only [map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact_mod_cast this) (Nat.le_mul_of_pos_right _ (big i a))
  have eq : u • k - _ + _ = u • k := tsub_add_cancel_of_le (a := degree (∑ j, n u j • graph (e j))) fun i a => (l i a).le
  have c : canonicalPowerProduct₂ ι (degree (∑ j, n u j • graph (e j))) = ∑ j, n u j • twist (e j) := by simp only [map_sum, map_nsmul, canons_graph]
  refine ⟨canonicalPowerProduct₂ ι (u • k - degree (∑ j, n u j • graph (e j))) + ∑ j, n u j • graph (e j),
    AddSubmonoid.subset_closure (exists_isNet σ ((wide_canons fun i a => Nat.sub_pos_of_lt (l i a)).add_right _)), by rw [map_add, degree_canons, eq],
    fun g z => ?_, by rw [add_right_comm, ← c, ← map_add, eq, map_nsmul]⟩
  rw [map_add, map_add, degree_canons, c]; simp [mul_pow, prod_mul_distrib, mul_assoc]

theorem exists_below (p : ∀ j, 0 < t j) : ∃ n : ℕ → J → ℕ, (∀ u j, n u j / u < t j) ∧ Tendsto (fun u j => (n u j / u : ℝ)) atTop (𝓝 t) := by
  have e {u : ℕ} (q : 0 < u) (j) : ((⌈t j * u⌉₊ - 1 : ℕ) : ℝ) = ⌈t j * u⌉₊ - 1 := Nat.cast_pred (by have := p j; positivity)
  refine ⟨fun u j => ⌈t j * u⌉₊ - 1, fun u j => u.eq_zero_or_pos.elim (by simp [·, p]) fun q => ?_, tendsto_pi_nhds.2 fun j => ?_⟩
  · rw [e q, div_lt_iff₀ (by positivity), sub_lt_iff_lt_add]; exact Nat.ceil_lt_add_one (mul_nonneg (p j).le u.cast_nonneg)
  simpa using (((tendsto_nat_ceil_mul_div_atTop (p j).le).comp tendsto_natCast_atTop_atTop).sub tendsto_one_div_atTop_nhds_zero_nat).congr'
    (f₂ := fun u : ℕ => ((⌈t j * u⌉₊ - 1 : ℕ) / u : ℝ)) ((eventually_gt_atTop 0).mono fun u q => by simp [e q, sub_div])

variable (A e t) in
abbrev ideals : K.Sub Unit := A.source.space ⊓ ⨅ j, ideal A (e j) (t j)

theorem Over.excess_ideals_le (O : Over K S) (h : Matching e O.X) (thin : Thin t O.X) {n : J → ℕ} {u : ℕ} (l : ∀ j, n j / u < t j) (ξ) {η : ℝ} (p : 0 < η) :
    ∀ᶠ v : ℕ in atTop, u ∣ v → ∀ {R : Roots K ι} {A : R.At} {μ}, Vanishes μ e (n · * (v / u)) → Has A room (v : ℝ)⁻¹ (ξ + μ) →
      exc (ideals A e t) (A.line room (v : ℝ)⁻¹ (ξ + μ).1) ≤ η * rk A.source.space := by
  obtain ⟨J', _, e', C, small, le⟩ := exists_edges O.X.nhd_mem ξ
  filter_upwards [tendsto_inv_atTop_nhds_zero_nat.eventually (h.eventually_excess_le_mul_rank O.X O.frames_eq O.sparse thin (fun j => ⟨by positivity, l j⟩) small p),
    eventually_ne_atTop 0] with v near z dvd R A μ eq has
  refine (excess_mono₃ le_rfl (sub_le_sub (w := (v : ℝ)⁻¹) C ?_)).trans (near (by positivity) A has.holds.le)
  filter_upwards [has.metric, weight_eq (σ := σ) e (n · * (v / u)) (v : ℝ)⁻¹, weight_eq (σ := σ) e' (fun _ => 1) (v : ℝ)⁻¹] with i a b c g x
  have k (j : J) : (n j * (v / u) : ℕ) * (v : ℝ)⁻¹ = n j / u := by rw [Nat.cast_mul, Nat.cast_div_charZero dvd]; field_simp
  simp only [k, Nat.cast_one, one_mul, pow_one] at b c
  simp only [a, b, c, Pi.mul_apply, Line.weight, map_add, AddSubmonoid.coe_add, Line.add_ω, eq g x]
  rw [mul_left_comm (C ^ _), ← mul_pow C, ← mul_assoc C]
  grw [← le]; exact le_of_eq (by ring)

theorem stable_ideals (h : Matching e O.X) (thin : Thin t O.X) (paid : ThicknessBoundedByTwist e t) (pos : ∀ j, 0 < t j) (big : 1 ≤ k) (eq : ∀ i j, A.w i j = rate⁻¹ + k i j) (b) :
    Stable (O.emb (ideals A e t)) ⊥ O A b := by
  obtain ⟨n, l, lim⟩ := exists_below pos
  obtain ⟨μ, line⟩ := (paid.eventually (σ := σ) big lim).choice
  replace line : ∀ᶠ u in atTop, Vanishes (μ u) e (n u) ∧ Has A room (u : ℝ)⁻¹ (μ u) := (line.and (eventually_ne_atTop 0)).mono fun u ⟨⟨_, d, v, _⟩, z⟩ =>
    ⟨v, fun _ _ => inv_nonneg.2 rate_pos.le, by positivity, fun i j => by simp [eq, d]; field_simp⟩
  refine .of_tendsto (line.mono fun _ h => stable_line h.2.holds) ((O.emb.continuous.tendsto _).comp (tendsto_iff_dist_tendsto_zero.2 ?_))
    (O.emb.on (Class.inf _ (tuple_space A ▸ On.mono (Tuple.on_space _) (Set.iUnion_mono A.subset)) (on_iInf fun _ => On.mono on_thick
      (Set.union_subset ((A.subset _).trans (Set.subset_iUnion ..)) ((A.subset _).trans (Set.subset_iUnion ..))))))
  have near : Tendsto (fun u : ℕ => ideals A e (n u · / u)) atTop (𝓝 (ideals A e t)) := by
    simp only [ideals, ← inf_univ_eq_iInf]
    exact tendsto_const_nhds.inf_nhds (.finset_inf_nhds_apply fun j _ => tendsto_thick.comp
      (tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.1 lim j, .of_forall (l · j |>.le)⟩))
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (line.mono fun u ⟨v, has⟩ => add_le_add (excess_mono₃ (le_inf (A.source.sub_le _)
    (le_iInf fun j => by simpa using! v.line_le (ξ := 0) (by simpa using has) j)) le_rfl) (le_trans ?_ (exc_nonneg ..))) (tendsto_iff_dist_tendsto_zero.1 near)
  refine le_of_forall_pos_le_add fun η p => (excess_mono₃ le_rfl (sub_le_sub (w := 0) 1 ?_)).trans <|
    ((h.eventually_excess_le_mul_rank O.X O.frames_eq O.sparse thin (fun j => ⟨by positivity, l u j⟩) (e' := Empty.elim) nofun p).self_of_nhds le_rfl A has.holds.le).trans
      (by simpa using mul_le_of_le_one_right p.le (rk_le_one _))
  filter_upwards [has.metric, weight_eq (σ := σ) e (n u) (u : ℝ)⁻¹] with i a b g z
  simp only [div_eq_mul_inv, Pi.mul_apply, a, b]; simp [Edge.weight, Line.weight, v g z, mul_pow, mul_assoc]

theorem Over.emb_D (O : Over K S) (onto : ∀ u, LeafGroup.toTranslationGroup u ∈ O.f.range) (A : R.At) (e : Edge ι) (s : ℝ) (f : Bump (G := 𝔾) (LeafGroup.toTranslationGroup '' e.U)) :
    O.emb ((A.frame e.a).D (A.frame e.b) (simplex (s • f.1))) = ((O.tuple A).frame e.a).D ((O.tuple A).frame e.b) (O.f.pull (simplex (s • f.1))) := by
  rw [O.D_eq A A (R.disjoint e.ne), O.f.push_pull]
  intro u a m
  obtain ⟨u, -, rfl⟩ := f.support_smul s ((sum_nonneg fun i _ => (Cell.pos m i).le).trans_lt (mem_simplex'.1 m).2).ne'
  exact onto u

def Chow.E {like} (C : Chow (cox σ ι) like) (e : Edge ι) : C.A := C.D (twist e) - C.D (graph e)

theorem Chow.nil_E {like} (C : Chow (cox σ ι) like) (e) : IsNilpotent (C.E e) := (Commute.all ..).isNilpotent_sub (C.nil _) (C.nil _)

theorem BundleWithWideSections.rank_copies [S.Smooth] (H : BundleWithWideSections ι O) {T T' : Tuple Ω G P ι} (c : Frame.AreCopies T.frame T'.frame H.sites) {N N'}
    (s : Frame.Same T.frame T'.frame H.sites N N') : H.rank T' (T'.space ⊓ N') ⊥ = H.rank T (T.space ⊓ N) ⊥ := by
  simpa only [rank, Lin.Sub.pow_unit, inf_assoc (Tuple.space _), inf_comm (Tuple.space _) (_ ⊓ _)] using
    excess_pow_div_unit_eq (N := H.tupleDiagonals T ⊥) (N' := H.tupleDiagonals T' ⊥) c (s.inf (.const H.on_source)) (.sup (.const H.on_rels) (.sup (.const (Class.bot _)) (.finsetSup fun i _ => by
      simpa only [Frame.D_star] using same_D ((Tuple.subset_sites _ i).trans H.subset) i (O.cell H.b i).star)))

namespace BundleWithWideSections
variable [S.Smooth] [Tight S] (H : BundleWithWideSections ι O) (onto : ∀ u, LeafGroup.toTranslationGroup u ∈ O.f.range) (off : Disjoint H.sites (⋃ i, R.sites i))
include onto off

theorem rank_congr {B : R'.At} (far : Disjoint H.sites (⋃ i, R'.sites i)) (w : B.w = A.w) :
    H.rank (O.tuple B) (O.emb (ideals B e t)) ⊥ = H.rank (O.tuple A) (O.emb (ideals A e t)) ⊥ := by
  have k {R : Roots K ι} (A : R.At) : O.emb (ideals A e t) = (O.tuple A).space ⊓ ⨅ (j) (p : Set.Iio (t j) × Bump (G := 𝔾) (LeafGroup.toTranslationGroup '' (e j).U)),
      ((O.tuple A).frame (e j).a).D ((O.tuple A).frame (e j).b) (O.f.pull (simplex (p.1.1 • p.2.1))) := by
    simp only [← O.emb_D onto, O.space_eq, ← O.emb.map_iInf, ← O.emb.map_inf, ideals, ideal, thick]
  rw [k, k]
  exact H.rank_copies (areCopies (S := S) H.countable_sites (off.mono_right (O.sites_subset A)) (far.mono_right (O.sites_subset B)) fun i =>
    ⟨O.tuple_mem A i, ⟨_, O.tuple_mem B i, .refl _⟩, by rw [O.width_eq, O.width_eq, w]⟩) (.iInf fun j => .iInf fun _ => by
      generalize O.tuple A = T; generalize O.tuple B = T'; same_expr)

variable {C} (counts : H.Counts C) (big : 1 ≤ k) (eq : ∀ i j, A.w i j = rate⁻¹ + (1 + k i j)) (h : Matching e O.X)
include counts big eq h

theorem mem_of_lines (paid : ThicknessBoundedByTwist e t) {n : ℕ → J → ℕ} (lim : Tendsto (fun u j => (n u j / u : ℝ)) atTop (𝓝 t)) {I : Set ℝ} (c : IsClosed I)
      (h : ∀ u ξ, ∀ᶠ v : ℕ in atTop, u ∣ v → ∀ {R : Roots K ι} (B : R.At) {μ}, Disjoint H.sites (⋃ i, R.sites i) → B.w = A.w → Vanishes μ e (n u · * (v / u)) →
        Has B room (v : ℝ)⁻¹ (ξ + μ) → H.rank (O.tuple B) (O.emb (B.line room (v : ℝ)⁻¹ (ξ + μ).1)) ⊥ ∈ I) :
      C.φ (exp (C.D (canonicalPowerProduct₂ ι k)) * ∏ j, exp (-t j • C.E (e j))) ∈ I := by
    refine c.mem_of_tendsto (((continuous_exp (C.nil_E <| e ·) C.φ univ _).tendsto t).comp lim) ?_
    filter_upwards [paid.eventually (σ := σ) big lim, eventually_gt_atTop 0] with u ⟨μ, cone, deg, v, sum⟩ p
    have : (u : ℝ)⁻¹ • C.D μ = C.D (canonicalPowerProduct₂ ι k) + ∑ j, -(n u j / u : ℝ) • C.E (e j) := by
      rw [eq_sub_of_add_eq ((map_add C.D ..).symm.trans (congrArg C.D sum)), inv_smul_eq_iff₀ (by positivity)]
      simp only [map_add, map_sum, map_nsmul, smul_add, smul_sum, smul_smul, mul_neg, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 p.ne' : (u : ℝ) ≠ 0), Chow.E, smul_sub,
        neg_smul, smul_neg, Nat.cast_smul_eq_nsmul, sum_sub_distrib, sum_neg_distrib]; abel
    rw [Function.comp_apply, ← exp_add_sum (fun _ => (C.nil_E _).smul _) _ (C.nil _), ← this]
    exact counts u p μ cone I c fun ξ => (h u ξ).mono fun _ h dvd _ _ B far w => h dvd B far (by ext; simp [w, eq, deg, p.ne']) (v.smul _ _)

theorem rank_ideals (thin : Thin t O.X) (paid : ThicknessBoundedByTwist e t) (pos : ∀ j, 0 < t j) :
    H.rank (O.tuple A) (O.emb (ideals A e t)) ⊥ = C.φ (exp (C.D (canonicalPowerProduct₂ ι k)) * ∏ j, exp (-t j • C.E (e j))) := by
  have key {n} (lim I) := H.mem_of_lines (n := n) (I := I) onto off counts big eq h paid lim
  refine le_antisymm (le_of_forall_pos_le_add fun η p => sub_le_iff_le_add.1 ?_) <| Set.mem_Iic.1 <| key (n := fun u j => ⌈t j * u⌉₊)
    (tendsto_pi_nhds.2 fun j => (tendsto_nat_ceil_mul_div_atTop (pos j).le).comp tendsto_natCast_atTop_atTop) _ isClosed_Iic fun u ξ =>
      (eventually_ne_atTop 0).mono fun v z dvd _ B μ far w van has => ?_
  · obtain ⟨n, l, lim⟩ := exists_below pos
    obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (∏ i, G.vol (rate • A.w i))
    refine Set.mem_Ici.1 <| key lim _ isClosed_Ici fun u ξ => (O.excess_ideals_le h thin (l u) ξ q).mono fun v near dvd _ B μ far w van has => ?_
    rw [Set.mem_Ici, ← H.rank_congr onto off far w, sub_le_comm, rank, rank, ← sub_div, div_le_iff₀ (Tuple.unit_pos _), sub_le_iff_le_add]
    refine (excess_triangle₄ ..).trans (add_le_add ((excess_inf_right_le ..).trans ((O.emb.excess_hom_eq ..).trans_le ((near dvd van has).trans ?_))) le_rfl)
    simp only [← O.emb.rk_eq B.source.space, ← O.space_eq, Tuple.rk_space, O.width_eq, w]
    linarith [mul_lt_mul_of_pos_right small (O.tuple B).unit_pos]
  rw [Set.mem_Iic, ← H.rank_congr onto off far w]
  refine div_le_div_of_nonneg_right (excess_mono₃ (inf_le_inf_right _ (O.emb.mono (le_inf (B.source.sub_le _)
    (le_iInf fun j => (van.line_le has j).trans (thick_anti ?_))))) le_rfl) (Tuple.unit_pos _).le
  have := ne_zero_of_dvd_ne_zero z dvd
  grw [Nat.cast_mul, Nat.cast_div_charZero dvd, ← Nat.le_ceil]; field_simp; rfl

theorem rank_inf (s : Finset J) (thin : Thin (fun j : s => t j) O.X) (paid : ThicknessBoundedByTwist (fun j : s => e j) (t ·)) (pos : ∀ j, 0 < t j) {X : J → Ω.Sub Unit}
    (x : ∀ j, O.emb (ideal A (e j) (t j)) = X j) : letI N := (O.tuple A).space ⊓ s.inf X
    Stable N ⊥ O A H.b ∧ H.rank (O.tuple A) N ⊥ = C.φ (exp (C.D (canonicalPowerProduct₂ ι k)) * ∏ j ∈ s, exp (-t j • C.E (e j))) := by
  have m := h.comp (Subtype.val_injective (p := (· ∈ s)))
  simpa only [ideals, emb_inf O.emb _ (fun j => ideal A (e j) (t j)), ← O.space_eq, x, ← prod_coe_sort s] using And.intro
    (stable_ideals (k := 1 + k) m thin paid (fun j => pos j) le_self_add (A := A) (by simpa using eq) H.b)
    (H.rank_ideals onto off counts big eq m thin paid fun j => pos j)

theorem rank_graphs : ∀ᶠ t : J → ℝ in 𝓝 0, (∀ j, 0 < t j) → H.rank (O.tuple A) (O.tuple A).space (univ.sup fun j => O.emb (ideal A (e j) (t j))) =
    C.φ (exp (C.D (canonicalPowerProduct₂ ι k)) * graphs (C.E <| e ·) t) := by
  classical
  filter_upwards [eventually_all.2 fun s : Finset J => (Continuous.tendsto' (f := fun (t : J → ℝ) (j : s) => t j) (by fun_prop) 0 0 rfl).eventually
    ((eventually_thin O.X).and ((isOpen_thicknessBoundedByTwist fun j : s => e j).mem_nhds (by simp [ThicknessBoundedByTwist])))] with t thin pos
  obtain ⟨X, q⟩ : ∃ X : J → Ω.Sub Unit, ∀ j, O.emb (ideal A (e j) (t j)) = X j := ⟨_, fun _ => rfl⟩
  simp only [q]
  have wide : room ≤ A.w := fun i j => (le_add_of_nonneg_right (by positivity)).trans (eq i j).ge
  have on (j) : On (((O.tuple A).frame (e j).a).sites ∪ ((O.tuple A).frame (e j).b).sites) (X j) := by rw [← q, O.sites_eq, O.sites_eq]; exact O.emb.on on_thick
  suffices ∀ s' s : Finset J, Disjoint s s' → letI N := (O.tuple A).space ⊓ s.inf X; Stable N (s'.sup X) O A H.b ∧ H.rank (O.tuple A) N (s'.sup X) =
      C.φ (exp (C.D (canonicalPowerProduct₂ ι k)) * (∏ j ∈ s, exp (-t j • C.E (e j))) * ∏ j ∈ s', (1 - exp (-t j • C.E (e j)))) by
    simpa [graphs] using (this univ ∅ (by simp)).2
  intro s'
  induction s' using Finset.induction with
  | empty => exact fun s _ => by simpa only [prod_empty, mul_one, sup_empty] using H.rank_inf onto off counts big eq h s (thin s).1 (thin s).2 pos q
  | insert j s' n ih =>
    intro s d
    rw [disjoint_insert_right] at d
    have x := ih s d.2; have y := ih (insert j s) (disjoint_insert_left.2 ⟨n, d.2⟩)
    have sub (i) := ((O.tuple A).subset_sites i).trans (O.sites_subset A)
    refine (H.rank_sub off wide x.1 y.1 (Class.finsetSup _ fun j _ => On.mono (on j) (by simp [sub]))
      (inf_le_inf_left _ (inf_mono (subset_insert ..))) (by rw [inf_insert, sup_insert]; order only []) fun B α far =>
        inf_pairs_le B (far · |>.mono_left (O.sites_subset A)) h.injective on ?_ d.1 n α _).imp_right (·.trans ?_)
    · rw [← q, O.frame_space, O.frame_space, ← Hom.map_inf]; exact O.emb.mono ((thick_le (pos j) (Classical.arbitrary _)).trans (Frame.D_le ..))
    refine (congrArg₂ (· - ·) x.2 y.2).trans ((C.φ.map_sub ..).symm.trans (congrArg C.φ ?_))
    simp only [prod_insert n, prod_insert d.1]
    exact (by intros; ring : ∀ a b c d : C.A, a * b * c - a * (d * b) * c = a * b * ((1 - d) * c)) _ _ _ _

end BundleWithWideSections
end SteinbergForms.Minors.Modules
