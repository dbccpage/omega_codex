import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.MaximumAttained
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Dimension
import Gln.GaussianModel.SteinbergForms.Local.Residue.NewtonInterpolation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set MeasureTheory
open MvPolynomial (aeval eval)
open scoped NNReal MatrixGroups Topology Pointwise
variable [SteinbergRankThree.Datum] {n M N : ℕ} {ι : Type} [Fintype ι] {F H G : MvPolynomial ι Cl} {B S V Y : Set (Pt n)} {𝒯 : Set (Pt n → Cl)} {g : Pt n → Cl}

abbrev IntegralSubring₂ : Subring Cl := (NormedField.valuation (K := Cl)).integer

theorem residue_ne {a : IntegralSubring₂} : IsLocalRing.residue _ a ≠ 0 ↔ ‖a.1‖₊ = 1 :=
  (IsLocalRing.residue_ne_zero_iff_isUnit a).trans (Valuation.integer.integers _).isUnit_iff_valuation_eq_one

variable (n N H) in
structure Good : Prop where
  int : H ∈ Local.intPolys ι
  big {l : Filter (Pt n)} {t : ι → Pt n → Cl} {c : ι → Cl} {κ : ℝ≥0} : Free l t → κ ≤ 1 → (∀ j, κ ≤ ‖c j‖₊) → ∀ᶠ z in l, κ ^ N ≤ ‖eval (fun j => c j * t j z) H‖₊
  degree : H.totalDegree ≤ N
  prim : ∃ G : MvPolynomial ι IntegralSubring₂, G.map IntegralSubring₂.subtype = H ∧ G.map (IsLocalRing.residue _) ≠ 0

namespace Good
omit [Fintype ι]

theorem one : Good n N (1 : MvPolynomial ι Cl) := ⟨one_mem _, fun _ l _ => by simp [pow_le_one' l], by simp, 1, by simp⟩

theorem mono (h : Good n M H) (l : M ≤ N) : Good n N H :=
  ⟨h.int, fun a b c => (h.big a b c).mono fun _ => (pow_le_pow_right_of_le_one' b l).trans, h.degree.trans l, h.prim⟩

theorem mul (h : Good n M H) (k : Good n N G) : Good n (M + N) (H * G) :=
  ⟨mul_mem h.int k.int, fun a b c => ((h.big a b c).and (k.big a b c)).mono fun _ h => by simpa [pow_add] using mul_le_mul' h.1 h.2,
    by grw [MvPolynomial.totalDegree_mul, h.degree, k.degree], let ⟨A, a⟩ := h.prim; let ⟨B, b⟩ := k.prim; ⟨A * B, by simp [a, b]⟩⟩

theorem prod {H : ℕ → MvPolynomial ι Cl} (h : ∀ i, Good n N (H i)) : ∀ k, Good n (N * k) (∏ i ∈ .range k, H i)
  | 0 => one
  | k + 1 => Finset.prod_range_succ H k ▸ (prod h k).mul (h k)

theorem unit (h : Good n N H) : ∃ d, ‖H.coeff d‖₊ = 1 := by
  obtain ⟨G, rfl, k⟩ := h.prim
  exact (MvPolynomial.ne_zero_iff.1 k).imp fun d => by simp only [MvPolynomial.coeff_map]; exact residue_ne.1

theorem le (h : Good n N H) {t : ι → Cl} (l : ∀ j, ‖t j‖₊ ≤ 1) : ‖eval t H‖₊ ≤ 1 := Local.norm_eval_le h.int l

theorem near (h : Good n N H) {s t : ι → Cl} {q} (l : ∀ j, ‖s j‖₊ ≤ 1) (o : q ≤ 1) (k : ∀ j, ‖s j - t j‖₊ ≤ q) : ‖eval s H - eval t H‖₊ ≤ q :=
  (eval_le (ψ := .id _) (C := 1) h.int l (fun j => (nn_le_iff ((k j).trans o)).1 (l j)) k).2.trans_eq (one_mul q)

end Good

theorem Good.of_unit (h : H ∈ Local.intPolys ι) (l : H.totalDegree ≤ N) {d} (z : ‖H.coeff d‖₊ = 1) : Good n N H := by
  have m : d ∈ H.support := MvPolynomial.mem_support_iff.2 (Rigid.ne_of_le one_pos z.ge)
  refine ⟨h, fun {_ t c κ} f a b => ?_, l, ?_⟩; swap
  · obtain ⟨G, rfl⟩ : H ∈ range (MvPolynomial.map IntegralSubring₂.subtype) := MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun c m =>
      let ⟨d, _, e⟩ := MvPolynomial.mem_coeffs_iff.1 m; ⟨⟨_, h d⟩, e.symm⟩
    exact ⟨G, rfl, MvPolynomial.ne_zero_iff.2 ⟨d, by rw [MvPolynomial.coeff_map] at *; exact residue_ne.2 z⟩⟩
  filter_upwards [f.nnnorm_eval (aeval (fun j => .C (c j) * .X j) H)] with x e
  simp only [Local.Residue.eval_aeval, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at e
  have s (G : MvPolynomial ι Cl) : ‖G.coeff d‖₊ ≤ G.support.sup (‖G.coeff ·‖₊) := by
    by_cases u : G.coeff d = 0; exacts [by simp [u], Finset.le_sup (f := (‖G.coeff ·‖₊)) (by simpa)]
  grw [e, ← s, Local.Residue.coeff_rescale, pow_le_pow_right_of_le_one' a ((MvPolynomial.le_totalDegree m).trans l)]
  simpa [z, Finsupp.sum_fintype, ← Finset.prod_pow_eq_pow_sum] using Finset.prod_le_prod (s := .univ) fun j _ => pow_le_pow_left' (b j) (d j)

variable (n) in
theorem exists_good (l : F.totalDegree ≤ N) : ∃ (a : Cl) (H : _), Good n N H ∧ F = a • H := by
  obtain rfl | o := eq_or_ne F 0; · exact ⟨0, 1, .one, by simp⟩
  obtain ⟨d, m, k⟩ := F.support.exists_max_image (‖F.coeff ·‖) (by simpa)
  have z := MvPolynomial.mem_support_iff.1 m
  refine ⟨_, _, .of_unit (d := d) (fun e => ?_) ((MvPolynomial.totalDegree_smul_le ..).trans l) (by simp [z]), (smul_inv_smul₀ z F).symm⟩
  by_cases u : F.coeff e = 0; · simp [u]
  simpa using inv_mul_le_one_of_le₀ (k e (by simpa)) (norm_nonneg _)

variable (n) in
theorem newton {F : MvPolynomial (Option ι) Cl} (o : F ≠ 0) (l : F.totalDegree ≤ N) : ∃ H, ∃ s : Finset ℝ, Good n ((N + 1) * (N + 1)) H ∧ s.card ≤ (N + 1) * (N + 1) ∧
    ∀ (t : ι → Cl) g, (∀ j, ‖t j‖₊ ≤ 1) → g ≠ 0 → eval t H ≠ 0 → eval (·.elim g t) F = 0 → ∃ v ∈ s, |lg ‖g‖₊ - v| ≤ -lg ‖eval t H‖₊ := by
  classical
  set P := MvPolynomial.optionEquivLeft Cl ι F with hP
  choose a H good e using fun j => exists_good n ((MvPolynomial.totalDegree_coeff_optionEquivLeft_le Cl ι F j).trans l)
  have d : P.natDegree < N + 1 := Nat.lt_succ_of_le (by grw [hP, MvPolynomial.natDegree_optionEquivLeft, MvPolynomial.degreeOf_le_totalDegree, l])
  refine ⟨_, .image₂ (fun i j : ℕ => (lg ‖a j‖₊ - lg ‖a i‖₊) / (i - j)) (.range (N + 1)) (.range (N + 1)), (Good.prod good (N + 1)).mono (by simp),
    (Finset.card_image₂_le ..).trans (by simp), fun t g b z u v => ?_⟩
  rw [MvPolynomial.optionEquivLeft_elim_eval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ d] at v
  simp only [hP, e, MvPolynomial.smul_eval] at v
  have le (i) (m : i ∈ Finset.range (N + 1)) : ‖eval t (∏ i ∈ .range (N + 1), H i)‖₊ ≤ ‖eval t (H i)‖₊ := by
    rw [map_prod, nnnorm_prod, ← Finset.mul_prod_erase _ _ m]; exact mul_le_of_le_one_right' (Finset.prod_le_one fun i _ => (good i).le b)
  have ne (i m) := Rigid.ne_of_le (nnnorm_pos.2 u) (le i m)
  obtain ⟨i, m, j, k, c, w⟩ : ∃ i ∈ {i ∈ Finset.range (N + 1) | a i ≠ 0}, ∃ j ∈ {i ∈ Finset.range (N + 1) | a i ≠ 0}, i ≠ j ∧
      ‖a i * eval t (H i) * g ^ i‖₊ = ‖a j * eval t (H j) * g ^ j‖₊ := by
    by_contra! h
    have := (IsUltrametricDist.nnnorm_sum_eq_sup_of_pairwise_ne (f := fun i => a i * eval t (H i) * g ^ i) fun i m j k => h i m j k).ge
    rw [Finset.sum_filter_of_ne fun _ _ h => left_ne_zero_of_mul (left_ne_zero_of_mul h), v, Finset.sup_le_iff] at this
    have y : a P.natDegree ≠ 0 := left_ne_zero_of_smul ((e _).symm.trans_ne (Polynomial.leadingCoeff_ne_zero.2 (by simpa)))
    simpa [y, z, ne _ (Finset.mem_range.2 d)] using this _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 d, y⟩)
  rw [Finset.mem_filter] at m k
  replace w := congr(lg $w)
  simp [log_mul₂, m.2, k.2, z, ne i m.1, ne j k.1] at w
  have one : 1 ≤ |(i : ℝ) - j| := by simpa using (Int.cast_le (R := ℝ)).2 (Int.one_le_abs (z := i - j) (by omega))
  refine ⟨_, Finset.mem_image₂_of_mem m.1 k.1, ?_⟩
  grw [sub_div' (abs_pos.1 (one_pos.trans_le one)), abs_div, div_le_self (abs_nonneg _) one, abs_le]
  constructor <;> linarith [log_nonpos_of_le_one ((good i).le b), log_nonpos_of_le_one ((good j).le b), log_le_log₂ (nnnorm_pos.2 u) (le i m.1), log_le_log₂ (nnnorm_pos.2 u) (le j k.1)]

variable (Y 𝒯) in
def Spanned (q : ℝ≥0) : Prop := ∃ s : Finset (Pt n → Cl), (∀ b ∈ s, Analytic Y b) ∧
  ∀ t ∈ 𝒯, ∃ g ∈ Submodule.span IntegralSubring₂ (s : Set (Pt n → Cl)), ∀ z ∈ Y, ‖t z - g z‖₊ ≤ q * max 1 ‖t z‖₊

variable {q : ℝ≥0}

theorem Spanned.exists_analytic {t} : Spanned Y 𝒯 q → t ∈ 𝒯 → ∃ g, Analytic Y g ∧ ∀ z ∈ Y, ‖t z - g z‖₊ ≤ q * max 1 ‖t z‖₊ :=
  fun ⟨_, a, h⟩ m => (h t m).imp fun _ => .imp_left fun m => (Submodule.span_le (p := (analytic Y).toSubmodule.restrictScalars IntegralSubring₂)).2 a m

theorem Spanned.subset (h : Spanned Y 𝒯 q) (l : V ⊆ Y) {r} (o : q ≤ r) : Spanned V 𝒯 r :=
  h.imp fun _ h => ⟨fun b m => analytic_mono₂ (h.1 b m) l, fun t m => (h.2 t m).imp fun _ => .imp_right fun h z m => by grw [h z (l m), o]⟩

def multiples (𝒯 : Set (Pt n → Cl)) : Set (Pt n → Cl) := {f | ∃ c : Cl, ‖c‖₊ ≤ 1 ∧ ∃ t ∈ 𝒯, f = (c * t ·)}

theorem Spanned.multiples (h : Spanned Y 𝒯 q) : Spanned Y (multiples 𝒯) q := h.imp fun _ => .imp_right <| by
  rintro h _ ⟨c, l, t, m, rfl⟩
  obtain ⟨g, m, h⟩ := h t m
  refine ⟨(c * g ·), Submodule.smul_mem _ (⟨c, l⟩ : IntegralSubring₂) m, fun z m => ?_⟩
  grw [← mul_sub, nnnorm_mul, h z m, mul_left_comm, mul_max, mul_one, nnnorm_mul]; gcongr

def genericPieceFilter {α : Type} (e : α → ι) (𝒮 : Set (ι → Pt n → Cl)) : Filter (Set (Pt n)) where
  sets := {𝒜 | ∃ N, ∃ κ < 1, ∀ t ∈ 𝒮, ∃ H, Good n N H ∧ ∀ S : Set _, (∀ z ∈ S, (∀ j, ‖t j z‖₊ ≤ 1) ∧ κ < ‖eval (fun j => t (e j) z) H‖₊) → S ∈ 𝒜}
  univ_sets := ⟨0, 0, one_pos, fun _ _ => ⟨1, .one, by simp⟩⟩
  sets_of_superset := fun ⟨N, κ, p, h⟩ l => ⟨N, κ, p, fun t m => (h t m).imp fun _ => .imp_right fun h S k => l (h S k)⟩
  inter_sets := fun ⟨M, _, p, h⟩ ⟨N, _, q, k⟩ => ⟨M + N, _, max_lt p q, fun t m => by
    obtain ⟨⟨H, a, h⟩, G, b, k⟩ := And.intro (h t m) (k t m)
    refine ⟨_, a.mul b, fun S l => ?_⟩
    simp only [max_lt_iff, map_mul, nnnorm_mul] at l
    exact ⟨h S fun z m => ⟨(l z m).1, (l z m).2.1.trans_le (mul_le_of_le_one_right' (b.le fun _ => (l z m).1 _))⟩,
      k S fun z m => ⟨(l z m).1, (l z m).2.2.trans_le (mul_le_of_le_one_left' (a.le fun _ => (l z m).1 _))⟩⟩⟩

variable (ι 𝒯) in
def pieces : Filter (Set (Pt n)) := genericPieceFilter (fun j : ι => j) {t | ∀ j, t j ∈ 𝒯}

def Sparse (𝓕 : Filter (Set (Pt n))) (Y : Set (Pt n)) (g : Pt n → Cl) (a : ℝ≥0) : Prop :=
  ∀ η > 0, ∀ᶠ S in 𝓕, ∃ C : Set ℝ, IsClosed C ∧ volume C ≤ .ofReal η ∧ ∀ z ∈ S, z ∈ Y → a < ‖g z‖₊ → lg ‖g z‖₊ ∈ C

theorem Sparse.sUnion {𝓕 a} {t : Set (Set (Pt n))} (f : t.Finite) (h : ∀ V ∈ t, Sparse 𝓕 V g a) : Sparse 𝓕 (⋃₀ t) g a := by
  induction t, f using Finite.induction_on with intro η q
  | empty => exact .of_forall fun _ => ⟨∅, by simp⟩
  | insert _ _ i =>
    filter_upwards [h _ (.inl rfl) _ (half_pos q), i (fun V m => h V (.inr m)) _ (half_pos q)] with S ⟨C, c, u, x⟩ ⟨D, d, v, y⟩
    exact ⟨_, c.union d, by grw [measure_union_le, u, v, ← ENNReal.ofReal_add (half_pos q).le (half_pos q).le, add_halves], by grind⟩

variable [NeZero n]

theorem Spanned.exists_finset_approx_log_norm (h : Spanned Y 𝒯 q) (o : q < 1) (b : Bounded Y) (c : Fintype.card ι = 2 * n - 1) (k : Analytic Y g) {a} (p : 0 < a) :
    ∃ N, ∃ κ < 1, ∀ t : ι → Pt n → Cl, (∀ j, t j ∈ 𝒯) → ∃ H, ∃ s : Finset ℝ, Good n N H ∧ s.card ≤ N ∧
      ∀ z ∈ Y, (∀ j, ‖t j z‖₊ ≤ 1) → κ < ‖eval (t · z) H‖₊ → a < ‖g z‖₊ → ∃ v ∈ s, |lg ‖g z‖₊ - v| ≤ -lg ‖eval (t · z) H‖₊ := by
  classical
  obtain ⟨s, an, h⟩ := h
  obtain ⟨ε, e, l⟩ := exists_between (lt_min p one_pos)
  rw [lt_min_iff] at l
  obtain ⟨f, N, near, rel⟩ := b.exists_relations (ι := Option ι) (κ := (insert g s : Finset _)) (b := Subtype.val) (by simp [c]; omega)
    (fun b => Finset.forall_mem_insert .. |>.2 ⟨k, an⟩ _ b.2) e
  have lin {u} (m : u ∈ Submodule.span IntegralSubring₂ ((insert g s : Finset _) : Set (Pt n → Cl))) : ∃ c : _ → Cl, ∀ z ∈ Y, ‖u z - ∑ k, c k * f k z‖₊ ≤ ε := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_finset'.1 m
    refine ⟨(c ·), fun z m => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul, ← Finset.sum_sub_distrib, ← mul_sub]
    exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k _ => (nnnorm_mul_le_of_le (c k).2 ((near k).2 z m)).trans_eq (one_mul ε)
  refine ⟨(N + 1) * (N + 1), _, max_lt o l.2, fun t m => ?_⟩
  choose u m h using fun j => h _ (m j)
  choose d v using fun j => lin (Submodule.span_mono (by simp) (m j))
  obtain ⟨d₀, w⟩ := lin (u := g) (Submodule.subset_span (by simp))
  obtain ⟨F, z, deg, rel⟩ := rel (·.elim d₀ d)
  obtain ⟨H, s, good, card, k⟩ := newton n z deg
  refine ⟨H, s, good, card, fun z m b x y => ?_⟩
  have j (j) : ‖t j z - ∑ k, d j k * f k z‖₊ ≤ max q ε := Rigid.tri (le_max_of_le_left (by simpa [b j] using h j z m)) (le_max_of_le_right (v j z m))
  have e₁ := Rigid.eq_left ((w z m).trans_lt (l.1.trans y))
  have e₂ := Rigid.eq_left ((good.near b (max_lt o l.2).le j).trans_lt x)
  rw [← e₁, ← e₂]
  exact k _ _ (fun i => (nn_le_iff ((j i).trans (max_lt o l.2).le)).1 (b i)) (nnnorm_pos.1 (e₁ ▸ y.pos)) (nnnorm_pos.1 (e₂ ▸ x.pos))
    (by convert rel z m using 3; ext (_ | _) <;> rfl)

def Splits (B : Set (Pt n)) (P : Set (Pt n) → Prop) (S : Set (Pt n)) : Prop := ∃ t : Set (Set (Pt n)), t.Finite ∧ B ⊆ ⋃₀ t ∧ ∀ V ∈ t, P V ∧ Edge S V ∅

theorem Splits.subset {P} (h : Splits B P S) (l : V ⊆ S) : Splits B P V :=
  h.imp fun _ h => ⟨h.1, h.2.1, fun V m => (h.2.2 V m).imp_right (·.subset fun _ m => l m.2)⟩

theorem splits {α : Type} {L : Filter α} {𝓕 : α → _} {P} (h : ∀ s : Stage, ∀ g ∈ s.polys n, ∀ a > 0, ∀ᶠ i in L, Sparse (𝓕 i) Y g a) (b : Bounded B) (y : Y ∈ around B)
    (k : ∀ᶠ V in fine B, P V) : ∀ᶠ S in L.bind 𝓕, Splits B P S := by
  obtain ⟨Z, z, a⟩ := around_bounded b
  obtain ⟨N, o, k⟩ := fine_iff.1 (k.and (fine_subset (inter_mem y z)))
  obtain ⟨W, l, e⟩ := Edge.exists_of_bounded a.bounded
  suffices ∀ᶠ S in L.bind 𝓕, ∃ V : Pt n → Set (Pt n), (range V).Finite ∧ ∀ x ∈ B, x ∈ V x ∧ (∀ z ∈ V x, (x, z) ∈ N) ∧
      ∀ T ⊆ S ∩ Y, ∀ W, Edge T W ∅ → Edge T (W ∩ V x) ∅ from this.mono fun S ⟨V, f, h⟩ =>
    ⟨(W ∩ ·) '' (V '' B), (f.subset (image_subset_range ..)).image _, fun x m => ⟨_, mem_image_of_mem _ (mem_image_of_mem V m), l (subset_of_around z m), (h x m).1⟩,
      forall_mem_image.2 <| forall_mem_image.2 fun x m => (k x m (W ∩ V x) fun z v => (h x m).2.1 z v.2).imp_right fun u =>
        ((h x m).2.2 (S ∩ Y ∩ Z) inter_subset_left W (e.subset fun _ m => m.2.2)).subset fun _ m => ⟨⟨m.2, (u m.1).1⟩, (u m.1).2⟩⟩
  apply close_induction o
  · exact .of_forall fun S => ⟨fun _ => univ, finite_range_const, by simp⟩
  · intro M N a b
    filter_upwards [a, b] with S ⟨V, f, a⟩ ⟨W, g, b⟩
    exact ⟨fun x => V x ∩ W x, (f.image2 (· ∩ ·) g).subset (range_subset_iff.2 fun x => mem_image2_of_mem ⟨x, rfl⟩ ⟨x, rfl⟩), fun x m => ⟨⟨(a x m).1, (b x m).1⟩,
      fun z => And.imp ((a x m).2.1 z) ((b x m).2.1 z), fun T l U e => inter_assoc U _ _ ▸ (b x m).2.2 T l _ ((a x m).2.2 T l U e)⟩⟩
  · exact fun M N h l => h.mono fun S ⟨V, f, a⟩ => ⟨V, f, fun x m => ⟨(a x m).1, fun z k => l _ ((a x m).2.1 z k) m, (a x m).2.2⟩⟩
  intro s g m u v l
  obtain ⟨i, l, r⟩ := exists_btwn l
  obtain ⟨j, c, r⟩ := exists_btwn r
  rw [powNeg_lt_powNeg_iff] at c
  filter_upwards [eventually_bind.2 ((h s g m _ (negPower_pos i)).mono fun _ h => h ((i - j) / 2) (by linarith))] with S ⟨C, closed, vol, h⟩
  obtain ⟨q, ⟨x, y⟩, no⟩ := Rat.denseRange_cast.exists_mem_open ((isOpen_Ioo (a := (-i : ℝ)) (b := -j)).sdiff closed) <| sdiff_nonempty.2 fun l => by
    have := (measure_mono l).trans vol
    rw [Real.volume_Ioo, ENNReal.ofReal_le_ofReal_iff] at this <;> linarith
  replace x : pw i < pw (-q) := by simpa [neg_lt] using x
  replace y : pw (-q) < pw j := by simpa [lt_neg] using y
  have ne (z) (m : z ∈ S ∩ Y) : ‖g z‖₊ ≠ pw (-q) := fun e => no (by simpa [e] using h z m.1 m.2 (e ▸ x))
  have an (W) : HasAnalyticLeadingTerm W (g · / scalar (-q)) := .of_analytic (analytic_mul₂ ⟨s, .of_polys m⟩ (analytic_const _))
  refine ⟨fun x => if ‖g x‖₊ ≤ pw (-q) then {z | ‖g z‖₊ ≤ pw (-q)} else {z | pw (-q) ≤ ‖g z‖₊}, finite_range_ite finite_range_const finite_range_const, fun w _ => ?_⟩
  have l := l.trans x
  have r := y.trans r
  dsimp only; split
  · refine ⟨‹_›, fun z k => ⟨fun _ => r.trans_le' k, fun _ => r.trans_le' ‹_›⟩, fun T t W e => ?_⟩
    simpa [div_le_one] using! (e.le (an W)).drop fun z m k => m.2.lt_of_ne (by simpa [div_eq_one_iff_eq] using ne z (t k))
  · refine ⟨le_of_not_ge ‹¬‖g w‖₊ ≤ _›, fun z k => ⟨fun o => absurd (o.trans l.le) ‹_›, fun o => absurd (le_trans k o) l.not_ge⟩, fun T t W e => ?_⟩
    simpa [one_le_div] using! (e.ge (an W)).drop fun z m k => (nnnorm_inv _).trans_lt (inv_lt_one_of_one_lt₀ (m.2.lt_of_ne' (by simpa [div_eq_one_iff_eq] using ne z (t k))))

theorem Spanned.sparse (h : Spanned Y 𝒯 q) (o : q < 1) (b : Bounded Y) (c : Fintype.card ι = 2 * n - 1) (k : Analytic Y g) {a} (p : 0 < a) :
    Sparse (pieces ι 𝒯) Y g a := fun η e => by
  obtain ⟨N, κ, l, h⟩ := h.exists_finset_approx_log_norm o b c k p
  have δ : 0 < η / (2 * (N + 1)) := by positivity
  refine ⟨N, _, max_lt l (powNeg_lt_one_iff.2 δ), fun t m => ?_⟩
  obtain ⟨H, s, good, card, h⟩ := h t m
  refine ⟨H, good, fun S k => ⟨⋃ v ∈ s, Metric.closedBall v (η / (2 * (N + 1))), isClosed_biUnion_finset fun _ _ => Metric.isClosed_closedBall, ?_, fun z m y l => ?_⟩⟩
  · grw [measure_biUnion_finset_le]
    simp only [Real.volume_closedBall, Finset.sum_const, ← ENNReal.ofReal_nsmul]
    gcongr; grw [nsmul_eq_mul, card]; field_simp; simp
  obtain ⟨x, w⟩ := max_lt_iff.1 (k z m).2
  obtain ⟨v, m, l⟩ := h z y (k z m).1 x l
  exact mem_iUnion₂.2 ⟨v, m, l.trans (neg_le.1 (neg_le_log₂ w.le))⟩

theorem pieces_splits {P} (b : Bounded B) (c : Fintype.card ι = 2 * n - 1) (h : ∀ᶠ V in fine B, ∃ q < 1, Spanned V 𝒯 q) (k : ∀ᶠ V in fine B, P V) :
    ∀ᶠ S in pieces ι 𝒯, Splits B P S := by
  obtain ⟨t, f, a, m, -⟩ := exists_cover b h
  exact splits (L := pure (pieces ι 𝒯)) (𝓕 := id) (fun s g u r p => Sparse.sUnion f fun V m =>
    let ⟨a, _, o, h⟩ := a V m; h.sparse o a.bounded c ⟨s, .of_polys u⟩ p) b m k

end SteinbergForms.Leaf.Potential
