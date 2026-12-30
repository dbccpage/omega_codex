import Gln.GaussianModel.SteinbergForms.Descent.Words.UniformFlatLimits
import Gln.GaussianModel.SteinbergForms.Descent.Words.LangtonForBundles
import Gln.GaussianModel.SteinbergForms.Descent.Words.TameVarieties
import Gln.GaussianModel.SteinbergForms.Descent.Classes.GramMatrices
import Gln.GaussianModel.SteinbergForms.Cycles.NearlyFlatTerms.DiagonalApproximation

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Finset Filter _root_.SteinbergForms.Cycle Cyc Nullstellensatz
variable {Ω Ω' K K' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] [Tensor K] [Complete K] [IsRich K] [Tensor K'] [Complete K'] [IsRich K']
  {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P'] {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {e : G → ℝ} {r : ℕ} {u : ℝ}
set_option linter.unusedSectionVars false

theorem rank_le_of_minors {A B : Type} [Fintype A] [Fintype B] {M : Matrix A B ℝ} (h : ∀ (f : Fin (r + 1) → A) g, (M.submatrix f g).det = 0) : M.rank ≤ r := by
  have key {A B : Type} [Fintype A] [Fintype B] (M : Matrix A B ℝ) (l : r < M.rank) : ∃ f : Fin (r + 1) → A, LinearIndependent ℝ (M.submatrix f id).row := by
    obtain ⟨f, m, -, i⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.row); choose g e using m
    rw [Matrix.rank_eq_finrank_span_row] at l; obtain rfl := funext e; exact ⟨g ∘ Fin.castLE l, i.comp _ (Fin.castLE_injective l)⟩
  by_contra! l
  obtain ⟨f, i⟩ := key M l; obtain ⟨g, i⟩ := key (M.submatrix f id).transpose (by rw [Matrix.rank_transpose, i.rank_matrix]; simp)
  exact ((Matrix.isUnit_iff_isUnit_det (M.submatrix f g)).1 (Matrix.linearIndependent_cols_iff_isUnit.1 i)).ne_zero (h f g)

theorem interpolate {q : MvPolynomial (Unit × Fin 2) ℝ} {m} (d : ∀ k, q.degreeOf k ≤ m) {W : Finset ℝ} (c : 2 * m < #W) (t y : ℝ) :
    ∑ x : W, (Lagrange.basis W id x).eval y * q.eval (fun _ => t + x) = q.eval fun _ => t + y := by
  have l := q.aeval_natDegree_le (m := 2 * m) (n := 1) (Finset.sup_le fun s h => (Finsupp.sum_fintype _ _ fun _ => rfl).trans_le
    ((sum_le_card_nsmul _ _ m fun k _ => (q.monomial_le_degreeOf k h).trans (d k)).trans (by simp))) (fun _ => .C t + .X) (by simp)
  have e (y) : (q.aeval fun _ => Polynomial.C t + .X).eval y = q.eval fun _ => t + y := by clear * -; induction q using MvPolynomial.induction_on <;> simp [*]
  have := congr($(Lagrange.eq_interpolate (s := W) (Set.injOn_id _) (Polynomial.degree_le_natDegree.trans_lt (mod_cast l.trans_lt (by omega)))).eval y)
  rw [e] at this; rw [this, Lagrange.interpolate_apply, Polynomial.eval_finsetSum, ← sum_coe_sort W]; simp [e, mul_comm]

variable (S) in
abbrev polyOf (Y Z : Sheaf Ω G P Unit) (g : G) : MvPolynomial (Unit × Fin 2) ℝ := (Y.box Z).poly S (Sum.elim id id) (Sum.elim 1 fun _ => g)

theorem polyOf_spec [S.Smooth] {Y Z : Sheaf Ω G P Unit} (y : Y.IsBundle F u) (z : Z.IsBundle F u) (n : Integrable e) :
    (∀ g k, (polyOf S Y Z g).degreeOf k ≤ G.m) ∧ ∀ x, Integrable fun g => e g * (polyOf S Y Z g).eval x := by
  have b := (y.mono ⟨le_rfl, .rfl⟩ (le_max_right 1 u)).box (z.mono ⟨le_rfl, .rfl⟩ (le_max_right 1 u)) le_sup_left le_sup_left
  refine ⟨fun _ => b.degreeOf_le _ _, fun x => ?_⟩
  obtain ⟨C, h⟩ := b.isNice x
  exact n.mul_bdd ((h.continuous _).comp (continuous_pi (Sum.rec (fun _ => continuous_const) fun _ => continuous_id))).aestronglyMeasurable (.of_forall fun _ => h.le _ _)

variable (F e r) in
def IsLow : Prop := ∀ 𝒰 (X : F.Power 𝒰) {A : Type} [Fintype A] {B : A → Sheaf _ G _ Unit} {u}, (∀ a, (B a).IsBundle X.ground u) →
  Low e r fun a b g => (polyOf X.variety (B a) (B b) g).eval 0

variable (G) in
theorem exists_rounds (β : ℝ) (n : Integrable e) : ∃ (l : List ℝ) (w : ℝ), l ≠ [] ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ w) ∧ ∀ v ≥ w, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω]
    {P : Type} [MulAction G P] (S : Variety Ω G P) [S.Smooth], S.bound = β → ∃ C, ∀ {F : S.Ground} {p} {W : Finset ℝ} {N : W → Tuple Ω G P Unit}, IsLow F e r → 2 * G.m < #W →
      (∀ b, HasShape (p b) l ∧ Turns S (p b)) → (∀ x, x.1 ∈ Set.Icc w v ∧ ∀ i, (N x).frame i ∈ F.frames ∧ ∀ a, ((N x).frame i).width a = x) →
        Rounds F v e r (l.length + 1) p N (fun x => (Lagrange.basis W id x).eval 0) ((∑ x : W, |(Lagrange.basis W id x).eval 0|) * C) := by
  obtain ⟨l, w, a, b, h⟩ := exists_rounding' G β
  refine ⟨l, w, a, b, fun v le Ω _ _ _ P _ S _ eq => (h v le S eq).imp fun C h
    F p W N low card shape f A _ Y U s η η0 η1 spec apart far => ?_⟩
  obtain ⟨𝒰, X, u, m, c, B, b, near⟩ := h (Y := fun a : Σ b, A b => Y a.1 a.2) (p := (p ·.1)) (U := (U ·.1)) (s := fun a => s a.1 a.2)
    (Set.countable_iUnion (N · |>.countable)) η0 (by
      have := (interpolate (q := 1) (by simp) card 0 0).ge.trans (sum_le_sum fun _ _ => le_abs_self _)
      simp only [map_one, mul_one] at this; nlinarith) fun ⟨b, a⟩ => have ⟨x, y, z⟩ := spec b; ⟨(z a).1, (z a).2.1, x, (z a).2.2, y, shape b⟩
  refine ⟨_, (low 𝒰 X fun a : _ × _ => b a.1 a.2).comb (c ⟨false, ·⟩) (c ⟨true, ·⟩) (fun a i => (⟨false, a⟩, i)) fun a i => (⟨true, a⟩, i), fun i j g mod => ?_⟩
  have key (x) := near ⟨false, i⟩ ⟨true, j⟩ (N x) g (Set.subset_iUnion (N · |>.sites) x) apart ((far _ x).union_left (far _ x))
    (fun i => ⟨((f x).2 i).1, fun a => ((f x).2 i).2 a ▸ (f x).1⟩) (mod x)
  simp only [((f _).2 _).2] at key
  have zero (a a' i j) := interpolate ((polyOf_spec (b a i) (b a' j) n).1 g) card 0 0; simp only [zero_add] at zero
  rw [mul_assoc, sum_mul]; refine le_trans ?_ (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x) (abs_nonneg _))
  simp only [← abs_mul]; refine le_of_eq_of_le (congrArg _ ?_) (abs_sum_le_sum_abs ..)
  simp only [mul_sub, sum_sub_distrib, Pi.zero_def, ← zero, mul_sum]; congr 1
  rw [sum_comm (s := (univ : Finset W))]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]; simp only [mul_left_comm]

variable {j : PartialFieldEmb F.const K}

def into {F' F'' : S'.Ground} (f : F.Hom F') (c : ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, F.const X → F''.const (f.emb X)) (m : f.frame '' F.frames ⊆ F''.frames) : F.Hom F'' :=
  { f with const := c, mem h := m ⟨_, h, rfl⟩ }

theorem isLow [S.Smooth] (h : FlatRankLe j e r) (n : Integrable e) (R : F.Over j) (m : R.ground.frames ⊆ R.hom.frame '' F.frames) : IsLow R.ground e r := by
  intro 𝒰 X A _ B u b
  have := R.like.smooth
  have eq : X.ground.const = (R.emb.upow 𝒰).range := (congrArg (SubField.upow · 𝒰) R.const_eq).trans (SitedFieldEmbedding.range_uprod ..).symm
  let T : F.Over ((udiag 𝒰 K).compPartialFieldEmb j) := ⟨_, _, X.variety, X.ground, R.emb.upow 𝒰, X.hom.comp R.hom R.like.bound_eq.le (mul_one _).symm, X.like.trans R.like, eq,
    fun c => by simp [Variety.Ground.Power.hom, X.emb_eq, R.comm c]⟩
  have k (a) : ∃ y, T.sheaf y = B a := by
    obtain ⟨_, y, e⟩ := (b a).within.mem (); obtain ⟨M, x, rfl⟩ := m y; obtain ⟨Z, z⟩ := range_iff.1 (eq ▸ (b a).const)
    exact ⟨⟨M, (B a).cell (), Z, x⟩, Sheaf.ext (funext fun _ => e) rfl z⟩
  choose y k using k; obtain rfl := funext k
  refine ⟨fun _ _ => (polyOf_spec (b _) (b _) n).2 _, rank_le_of_minors fun f g => .trans (congrArg _ (Matrix.ext fun _ _ => ?_))
    (h (SteinbergRankThree.Descent.flatExt_udiag K 𝒰) (y ∘ f) (y ∘ g) u (fun _ => ⟨T, b _⟩) fun _ => ⟨T, b _⟩)⟩
  exact (IsBundle.pair_eq_integral ⟨T, b _⟩ ⟨T, b _⟩ T).symm

theorem det_eq_zero {f : Fin (r + 1) → Fin (r + 1) → G → ℝ} (i : ∀ a b, Integrable fun g => e g * f a b g) (C : ℝ)
    (h : ∀ ε > 0, ∃ χ b, Low e r χ ∧ Integrable b ∧ ∫ g, b g ≤ C * ε ∧ ∀ x y g, |e g| * |χ x y g - f x y g| ≤ b g) : (Matrix.of fun a b => ∫ g, e g * f a b g).det = 0 := by
  refine (show IsClosed {M : Fin (r + 1) → Fin (r + 1) → ℝ | Matrix.det M = 0} from isClosed_eq continuous_id.matrix_det continuous_const).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨δ, δ0, l⟩ := exists_pos_mul_lt p C; obtain ⟨χ, b, low, j, small, near⟩ := h δ δ0
  refine ⟨fun a b => ∫ g, e g * χ a b g, by_contra fun n => ?_, (dist_pi_lt_iff p).2 fun x => (dist_pi_lt_iff p).2 fun y => ?_⟩
  · simpa using (Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit n))).ge.trans low.2
  rw [dist_eq_norm', Matrix.of_apply, ← integral_sub (low.1 x y) (i x y)]
  exact (norm_integral_le_of_norm_le j (.of_forall (by simpa [← mul_sub] using near x y))).trans_lt (small.trans_lt l)

theorem average {A B C : Type} [Fintype A] [Fintype B] [Fintype C] {c χ : A → B → ℝ} {f : A → B → C → ℝ} {m p : C → ℝ} {e b δ : ℝ}
    (one : ∀ x y, |χ x y - ∑ z, m z * f x y z| ≤ δ) (two : ∀ z, |e| * |∑ x, ∑ y, c x y * f x y z - u * p z| ≤ b) :
    |e| * |∑ x, ∑ y, c x y * χ x y - u * ∑ z, m z * p z| ≤ |e| * ((∑ x, ∑ y, |c x y|) * δ) + (∑ z, |m z|) * b := by
  grw [abs_sub_le _ (∑ x, ∑ y, c x y * ∑ z, m z * f x y z), mul_add]; refine add_le_add (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) ?_
  · simp only [← sum_sub_distrib, ← mul_sub, sum_mul]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => by grw [abs_mul, one]))
  simp only [mul_sum, sum_comm (t := (univ : Finset C)), mul_left_comm _ (m _)]; grw [← sum_sub_distrib, abs_sum_le_sum_abs, mul_sum, sum_mul]
  exact sum_le_sum fun z _ => by simp only [← mul_sum]; grw [← mul_sub, abs_mul, mul_left_comm, two]

set_option maxHeartbeats 1600000 in
theorem eventually_det [S.Smooth] (flat : FlatRankLe j e r) (tame : F.Tame) (n : Integrable e) {i : SitedFieldEmbedding K K'} (lang : Descent.Langton i) (R : F.Over (i.compPartialFieldEmb j))
    {y : Bool → Fin (r + 1) → Cyc K' F} (b : ∀ b a, (y b a).IsBundle (i.compPartialFieldEmb j) u) :
    ∃ t, ∀ᶠ w in atTop, (Matrix.of fun a b => ∫ g, e g * (poly R (y false a) (y true b) g).eval fun _ => t + 4 * w).det = 0 := by
  classical
  have := R.like.smooth
  obtain ⟨l, w₁, ne, hl, rounds⟩ := exists_rounds G (r := r) S.bound n
  obtain ⟨v, bridges⟩ := exists_bridges' G S.bound; obtain ⟨τ, w₀, bridges⟩ := bridges (Cyc.size G Unit u) l (hl · · |>.1)
  obtain ⟨t, t0, s₁, s₂⟩ := ((eventually_gt_atTop 0).and ((exists_splitsAt G Unit (Cyc.size G Unit u)).and (exists_splitsAt G Bool v))).exists
  obtain ⟨h, h0, lang⟩ := lang (2 * G.m) (2 * (2 * G.m + 1) ^ 2 + 1); obtain ⟨s, π, std, dim⟩ := exists_standard_plan h0 (2 * G.m); rw [← dim] at lang
  obtain ⟨W, sub, card⟩ := (Set.Ici_infinite (1 ⊔ w₀ ⊔ w₁)).exists_subset_card_eq (2 * G.m + 1)
  simp only [Set.subset_def, mem_coe, Set.mem_Ici, _root_.sup_le_iff] at sub
  refine ⟨τ, ?_⟩
  filter_upwards [eventually_ge_atTop w₀, eventually_ge_atTop w₁, W.eventually_all.2 fun x _ => eventually_ge_atTop x,
    eventually_ge_atTop (2 ⊔ t + (h * s + π.d) * (2 * t))] with w l₀ l₁ l₂ l₃
  have ⟨p₁, p₂, p₃⟩ : 0 ≤ h * s * (2 * t) ∧ 0 ≤ π.d * (2 * t) ∧ 0 < 2 ⊔ t := by and_intros <;> positivity
  have w0 : 0 < w := by linarith
  let k := (R.hom.image R.like.bound_eq.ge).enlarge (R.emb.comp i).range (by rintro _ _ _ ⟨X, c, rfl⟩; exact ⟨_, trivial, (R.comm c).symm⟩) (SitedFieldEmbedding.rich_range _)
  have le : k.GroundFieldLe R.ground := ⟨by rw [R.const_eq]; rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, trivial, rfl⟩, Set.image_subset_iff.2 fun _ => R.hom.mem⟩
  choose V cV lies using fun a : Bool × Fin (r + 1) => (R.sheaf (y a.1 a.2)).exists_liesOn
  replace lies (b a) := (lies (b, a)).mono (Set.subset_iUnion V _)
  let q (a : Fin (π.d + 1)) : Finset (Fin (2 * π.d + 2)) := Iio ⟨π.d + 1 + a, by omega⟩
  have cq (a) : #(q a) = π.d + 1 + a := Fin.card_Iio _
  obtain ⟨Ω', _, _, _, S', x, g, O, g1, like, cO, sO, apart, supply⟩ := exists_twoStarSamples (k := k) (π := π) dim rfl R.const_eq le
    (tame.image (into R.hom (F'' := k) (fun c => ⟨_, trivial, (R.comm c).symm⟩) .rfl) R.like.bound_eq R.like.nhd_eq .rfl) (Y := (R.sheaf <| y · ·))
    (fun _ _ _ => ⟨_, Cyc.mem _, rfl⟩) (fun p a => ⟨s₁ ((b p a).sheaf R), lies p a, ((b p a).sheaf R).const⟩) (Set.countable_iUnion cV) t0 (le_sub_iff_add_le.2 l₃)
    (q := q) (j := .last _) (fun a => ⟨by rw [cq]; omega, by simp [q, Fin.le_last]⟩) (c := 2 * (w + (π.d + 1) * (2 * t)) ^ (2 * G.m)) (fun a n => by
      rw [vol_const, mul_left_comm _ 2 (_ ^ _), ← mul_pow, cq]; gcongr 2; · exact add_nonneg (by linarith) (by positivity)
      grw [a.is_le]; push_cast; linarith [mul_nonneg n.cast_nonneg p₂, mul_nonneg n.cast_nonneg w0.le]) (by positivity) (2 * (w + 2 * t) ^ (2 * G.m))
    (((eventually_gt_atTop 0).mono fun (n : ℕ) _ => show (0 : ℝ) < 1 / n ^ (2 * (π.d + 1) ^ 2 + 1) by positivity).and (lang s _))
  have := like.smooth; replace like := like.trans R.like
  let T : F.Over (i.compPartialFieldEmb j) := ⟨Ω', _, S', x.ground R.ground, x.emb.comp R.emb, (x.toHom _).comp R.hom R.like.bound_eq.le (mul_one _).symm, like,
    (congrArg (SubField.image x.emb) R.const_eq).trans (image_range ..), fun c => congrArg (x.emb ·) (R.comm c)⟩
  let Y (p a) := carry x (g p) (R.sheaf (y p a)) ((b p a).sheaf R).within.mem
  have bY (p a) : (Y p a).IsBundle (x.ground R.ground) (Cyc.size G Unit u) ∧ (Y p a).LiesOn (g p '' ⋃ a, V a) :=
    ⟨(Joint.isBundle_map _ x.bound_eq x.nhd_eq ((b p a).sheaf R)).move _,
      .move ⟨fun z => (x.sites_eq (R.ground.subset (R.hom.mem (Cyc.mem _)))).trans_le ((lies p a).frame z), x.emb.on (lies p a).rel⟩ _⟩
  have eY (a c z) : polyOf S' (Y false a) (Y true c) z = poly R (y false a) (y true c) z := by
    rw [← IsBundle.poly_map (σ := .id K') (b ..) (b ..) (fun _ _ _ _ => rfl) R T]
    have one (Z : Sheaf Ω' G R.Q Unit) : Z.move 1 = Z := Z.exists_liesOn.choose_spec.2.move_eq fun _ _ => rfl
    simp only [polyOf, Y, carry, Sheaf.poly_box_move, g1, one, Sheaf.map, Scaling.one_app]; rfl
  have le' : (x.ground k).GroundFieldLe (x.ground R.ground) := ⟨fun _ _ _ => .imp fun _ => .imp_left (le.const ·), Set.image_mono le.frames⟩
  obtain ⟨C, rounds⟩ := rounds w l₁ S' like.bound_eq
  let m (z : W) := (Lagrange.basis W id z).eval 0
  have spec (a c) := polyOf_spec (bY false a).1 (bY true c).1 n
  suffices (Matrix.of fun a c => ∫ g, e g * ((Y false a).unit * (Y true c).unit * (polyOf S' (Y false a) (Y true c) g).eval fun _ => τ + 4 * w)).det = 0 by
    simp only [mul_left_comm (e _), mul_assoc, integral_const_mul, eY] at this
    have p (b) : ∏ a, (Y b a).unit ≠ 0 := (prod_pos fun _ _ => Tuple.unit_pos _).ne'
    exact eq_zero_of_ne_zero_of_mul_left_eq_zero (p _) ((Matrix.det_mul_row ..).symm.trans
      (eq_zero_of_ne_zero_of_mul_left_eq_zero (p _) ((Matrix.det_mul_column ..).symm.trans this)))
  refine det_eq_zero (fun a c => by simpa only [mul_left_comm (e _)] using ((spec a c).2 _).const_mul _) ((∫ g, |e g|) + ∑ z, |m z|) fun ε e0 => ?_
  obtain ⟨B, B', f, vB, vB', turn, d₁, d₂, int, small, H⟩ := bridges w l₀ W (sub · · |>.1.2) like.bound_eq le' (cO.image _) (cO.image _) apart
    (fun a => (bY false a).imp_right (·.mono (Set.image_mono sO))) (fun a => (bY true a).imp_right (·.mono (Set.image_mono sO))) n ε e0
  choose N far fN near using fun z : W => H z z.2
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt e0 (∑ c, ∑ c', |B.coeff c * B'.coeff c'|)
  have valid (b) : (cond b B' B).Valid (x.ground k) v w l ∧ Turns S' (cond b B' B).path := by cases b; exacts [⟨vB, turn.1⟩, ⟨vB', turn.2⟩]
  have : Nonempty W := (card_pos.1 (by omega)).to_subtype
  obtain ⟨χ, low, close⟩ := exists_cross (e := e) (r := r) (m := m) std dim le' (Y := Y) (fun p a => ⟨⟨(bY p a).1.isOver, s₁ (bY p a).1⟩, (bY p a).2⟩)
    valid s₂ ne (List.forall_mem_cons.2 ⟨le_rfl, fun x m => (hl x m).2.trans l₁⟩) t0 (by linarith) (N := N)
    (fun z i => ⟨(fN z i).1, fun a => (fN z i).2 a ▸ ⟨(sub z z.2).1.1, l₂ z z.2⟩⟩) (O := (g · '' O))
    (fun b => ⟨cO.image _, Set.image_mono sO, by cases b <;> simp only [cond] <;> exact ⟨by sites, fun z => by sites [far z]⟩⟩) (by simp only [cond]; sites)
    (Flat := IsFlat (x.emb.comp (R.emb.comp i)) (x.ground k)) (fun F' ⟨fr, L, _, _, _, a, ν, f, c, comm⟩ _ => rounds (isLow (flat.flat f) n
      ⟨Ω', _, S', F', ν, into T.hom (fun z => c ▸ ⟨_, trivial, congr($comm _).trans (T.comm z).symm⟩) (fr.trans (Set.image_image x.frame R.hom.frame _)).ge, like, c,
        fun z => (T.comm z).trans congr($comm _).symm⟩ (fr.trans (Set.image_image x.frame R.hom.frame _)).le) (by omega) (fun b => by
          obtain ⟨_, _, -, s, e⟩ := List.forall₂_cons_right_iff.1 (valid b).1.widths
          exact ⟨e ▸ s, fun _ m => (valid b).2 _ (List.mem_of_mem_tail m)⟩) fun z => ⟨⟨(sub z z.2).2, l₂ z z.2⟩, fun i => ⟨fr.ge (fN z i).1, (fN z i).2⟩⟩)
    (le_sup_right.trans (le_sub_iff_add_le.2 l₃)) (q := q) (fun a => by rw [cq]; push_cast; ring)
    ((pow_le_pow_left₀ w0.le (le_add_of_nonneg_right (by positivity)) _).trans (le_mul_of_one_le_left (by positivity) one_le_two)) supply δ0
  refine ⟨_, fun g => |e g| * ε + (∑ z, |m z|) * f g, low.comb (fun _ => B.coeff) (fun _ => B'.coeff) Prod.mk Prod.mk, (n.abs.mul_const _).add (int.const_mul _), ?_,
    fun a c z => ?_⟩
  · grw [integral_add (n.abs.mul_const _) (int.const_mul _), integral_mul_const, integral_const_mul, small, add_mul]
  rw [← add_zero (τ + _), ← interpolate ((spec a c).1 z) (W := W) (by omega)]
  exact (average (fun p q => close (a, p) (c, q) z) (near · a c z)).trans (add_le_add (mul_le_mul_of_nonneg_left tiny.le (abs_nonneg _)) le_rfl)

theorem _root_.SteinbergForms.Cyc.FlatRankLe.wild [S.Smooth] (h : FlatRankLe j e r) (t : F.Tame) (n : Integrable e) {i : SitedFieldEmbedding K K'} (l : Descent.Langton i) :
    RankLe (i.compPartialFieldEmb j) e r := fun y z u a b => by
  have R := Classical.arbitrary (F.Over (i.compPartialFieldEmb j)); have := R.like.smooth
  obtain ⟨t, h⟩ := eventually_det h t n l R (y := (cond · z y)) (Bool.rec a b)
  obtain ⟨W, card⟩ := Infinite.exists_subset_card_eq ℝ (2 * G.m + 1)
  let M (x : ℝ) := Matrix.of fun a b => ∫ g, e g * (poly R (y a) (z b) g).eval fun _ => x
  let p := (Matrix.of fun a b => ∑ x : W, Lagrange.basis W id x * .C (M x a b)).det
  have key (x) : p.eval x = (M x).det := (RingHom.map_det (Polynomial.evalRingHom x) _).trans <| congrArg _ <| Matrix.ext fun c d => by
    have ⟨d, i⟩ := polyOf_spec ((a c).sheaf R) ((b d).sheaf R) n; have k (g) := interpolate (d g) (W := W) (by omega) 0 x
    simp only [zero_add] at k
    simp only [M, poly, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, ← k, mul_sum, mul_left_comm (e _)]
    rw [integral_finsetSum _ fun _ _ => (i _).const_mul _]; simp [integral_const_mul]
  obtain ⟨w, h⟩ := eventually_atTop.1 h
  have : p = 0 := p.eq_zero_of_infinite_isRoot (Set.infinite_of_injOn_mapsTo (f := (t + 4 * ·)) (fun _ _ _ _ => by simp) (fun x l => (key _).trans (h x l)) (Set.Ici_infinite w))
  exact .trans (congrArg _ (Matrix.ext fun c d => (a c).pair_eq_integral (b d) R)) ((key 0).symm.trans (by simp [this]))

end SteinbergForms.ModuleWords
