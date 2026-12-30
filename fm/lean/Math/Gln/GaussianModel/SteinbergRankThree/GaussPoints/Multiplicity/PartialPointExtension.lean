import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.LetterColength
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Cells.NearlyConstant
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Values.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Ideals.SurfaceMultiplicities

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge Fibre Cell

variable {F : Lin} [Tensor F] {Q : Type} {R : Q → Set Site} {T : Set Site} {C : Q → F.Sub Unit}

section
variable {k : SubField F} {B : Fibre k} {y : Q → B.κ.Sub Unit}

theorem Fibre.Pt.type_product (z : B.Pt) {A A' Y Y'} (a : On T A) (y : On T Y) (a' : On Tᶜ A') (y' : On Tᶜ Y') :
    z.type (A ⊔ A', Y ⊓ Y') = z.type (A, Y) * z.type (A', Y') := by
  simp only [Pt.type, z.j.map_inf, z.x.map_sup_of_indep (show Indep A A' by sites)]
  exact Letter.excess_product₃ (z.j.on y) (z.x.on a) (z.j.on y') (z.x.on a')

theorem Fibre.Pt.type_source (z : B.Pt) {N A : F.Sub Unit} (n : k N) (l : A ≤ N) : z.type (A, B.c N) = exc N A := by
  simp only [Pt.type, ← z.const n, excess_of_ge₂ l, excess_of_ge₂ (z.x.mono l), z.x.rk_eq]

theorem exists_product_type_mul_le [Complete F] [IsRich F] [HasGeneric k] (c : ∀ p, (R p).Countable) (oC : ∀ p, On (R p) (C p)) (oy : ∀ p, On (R p) (y p)) (s : Finset Q) :
    ∃ (T : _) (I : FibrewiseSubspaceMap k Q), T.Countable ∧ Poly R T I ∧ 0 < exc ⊤ (I (.generic k) C) ∧
      ∀ z : B.Pt, ∀ p ∈ s, exc ⊤ (I (.generic k) C) * z.type (C p, y p) ≤ z.type (I (.generic k) C, I B y) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨∅, _, by simp, .const k.bot (Class.bot _), show 0 < exc (⊤ : F.Sub Unit) ⊥ by simp, by simp⟩
  | cons p s _ ih =>
    obtain ⟨T, I, t, poly, pos, h⟩ := ih
    obtain e | q := (exc_nonneg ⊤ (C p)).eq_or_lt
    · refine ⟨T, I, t, poly, pos, fun z => (Finset.forall_mem_cons ..).2 ⟨?_, h z⟩⟩
      rw [top_unique (excess_eq_zero₂.1 e.symm), show z.type (⊤, y p) = 0 by simp [Pt.type], mul_zero]; exact (z.type_mem _).1
    obtain ⟨g, d⟩ := Site.exists_disjoint (c p) t
    have a : On T (I (.generic k) C) := poly.on oC
    have b := poly.on oy
    have a' := On.mono (On.image (oC p) g) d.subset_compl_left
    have b' := On.mono (On.image (oy p) g) d.subset_compl_left
    have top (X : F.Sub Unit) : exc ⊤ (perm g X) = exc ⊤ X := by simp [excess_of_ge₂]
    have rank : exc ⊤ (I (.generic k) C ⊔ perm g (C p)) = exc ⊤ (I (.generic k) C) * exc ⊤ (C p) := by
      simpa [top] using Letter.excess_product₃ (Class.top _) a (Class.top _) a'
    refine ⟨T ∪ g '' R p, _, t.union ((c p).image _), (poly.mono Set.subset_union_left).sup (.var g p Set.subset_union_right),
      (mul_pos pos q).trans_eq rank.symm, fun z => ?_⟩
    have full (A) : z.type (A, ⊤) = exc ⊤ A := by simpa using z.type_source k.top (le_top (a := A))
    have mono {A Y Y'} (l : Y ≤ Y') : z.type (A, Y) ≤ z.type (A, Y') := excess_mono₃ (z.j.mono l) le_rfl
    change ∀ q ∈ _, exc ⊤ (I (.generic k) C ⊔ perm g (C p)) * z.type (C q, y q) ≤ z.type (I (.generic k) C ⊔ perm g (C p), I B y ⊔ perm g (y p))
    rw [rank, Finset.forall_mem_cons]
    refine ⟨le_trans ?_ (mono (Y := ⊤ ⊓ perm g (y p)) (by simp)), fun q m => le_trans ?_ (mono (Y := I B y ⊓ ⊤) (by simp))⟩
    · rw [z.type_product a (Class.top _) a' b', full, show z.type (perm g (C p), perm g (y p)) = z.type (C p, y p) by simp [Pt.type]]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right pos.le (by simpa using excess_le_rk₂ (⊤ : F.Sub Unit) (C p))) (z.type_mem _).1
    · rw [z.type_product a b a' (Class.top _), full, top (C p), mul_right_comm]; exact mul_le_mul_of_nonneg_right (h z q m) (exc_nonneg ⊤ (C p))

theorem le_type_words_few_letters {X : Sys F} (l : Layout X T) {I : FibrewiseSubspaceMap k Q} {A : F.Sub Unit} {σ : ℝ} (poly : Poly R T I) (oy : ∀ p, On (R p) (y p)) (c : k l.N) (oA : On T A)
    (z : B.Pt) (s : σ ≤ 1) (h : 2 * σ * exc ⊤ A ≤ z.type (A, I B y)) (m j : ℕ) :
    X.rank * exc ⊤ A ^ m * (1 - 2 ^ j * (1 - σ) ^ m) ≤ z.type (l.source m ⊤ ⊓ l.kernel m A, l.parametrisedWords ⊤ I m j B y) := by
  have source (m) : l.source m ⊤ = l.N := by simp [Layout.source]
  have := X.rank_nonneg; have := exc_nonneg ⊤ A; have := sub_nonneg.2 s
  have zero (m) : X.rank * exc ⊤ A ^ m * (1 - 2 ^ 0 * (1 - σ) ^ m) ≤ z.type (l.source m ⊤ ⊓ l.kernel m A, l.parametrisedWords ⊤ I m 0 B y) := by
    have e := congrArg Sys.rank (Letter.sys_layout l m (Class.top _) oA)
    simp only [Sys.rank_sys, Sys.rank_mul, Sys.rank_pow] at e
    rw [Layout.parametrisedWords, z.type_source (source m ▸ c) inf_le_left, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ _ (_ ⊓ _), inf_left_idem, ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, e]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  induction m generalizing j with
  | zero => match j with
    | 0 => exact zero _
    | j + 1 => exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa using one_le_pow₀ one_le_two)).trans (z.type_mem _).1
  | succ m ih => match j with
    | 0 => exact zero _
    | j + 1 =>
      have n := Letter.on_source l m (N := ⊤) (Class.top _)
      have a := Letter.on_kernel l m oA
      have a' := Letter.on_new l m oA
      have i : On (Letter.used l m)ᶜ (perm (l.g m) (I B y)) := Letter.on_new l m (poly.on oy)
      have r (j) := z.j.on ((poly.poly_parametrisedWords l c k.top (Class.top _) m j).on oy)
      have box := (Letter.excess_product_inside n a (Class.top _) a').trans (Letter.excess_product₃ n a (Class.top _) a').symm
      rw [excess_of_ge₂ (by order), GaussianFoundations.excess_eq_rank_sub_rank_inf₂, sub_right_inj] at box
      have le : l.source (m + 1) ⊤ ⊓ l.kernel (m + 1) A ≤ l.source m ⊤ ⊓ l.kernel m A ⊔ perm (l.g m) A := by
        rw [Letter.source_succ, Letter.kernel_succ, (perm (l.g m)).map_top, ← eq_of_le_of_rk_le (by order) box.ge]; order
      replace a := Class.inf _ n a
      have h₁ := ih j
      have h₂ := ih (j + 1)
      generalize l.source m ⊤ ⊓ l.kernel m A = K at a le h₁ h₂
      replace le := (z.x.mono le).trans (z.x.map_sup_of_indep (by sites)).le
      have e₁ := Letter.excess_product₃ (r j) (z.x.on a) (z.j.on i) (z.x.on a')
      have e₂ := Letter.excess_product₃ (r (j + 1)) (z.x.on a) (Class.top _) (Class.sup _ (z.j.on i) (z.x.on a'))
      have rest : exc ⊤ (z.j (perm (l.g m) (I B y)) ⊔ z.x (perm (l.g m) A)) = exc ⊤ A - z.type (A, I B y) := by
        rw [show z.type (A, I B y) = z.type (perm (l.g m) A, perm (l.g m) (I B y)) by simp [Pt.type]]; simp [Pt.type, exc]
      have key (U V J K A : z.κ.Sub Unit) : exc (V ⊓ J) (K ⊔ A) + exc (U ⊓ ⊤) (K ⊔ (J ⊔ A)) ≤ exc (U ⊔ V ⊓ J) (K ⊔ A) := by
        grw [excess_mono₃ (show U ⊓ ⊤ ≤ U by simp) (show V ⊓ J ⊔ (K ⊔ A) ≤ K ⊔ (J ⊔ A) by order)]; simp [exc, sup_assoc]
      refine le_trans ?_ ((key (z.j (l.parametrisedWords ⊤ I m (j + 1) B y)) (z.j (l.parametrisedWords ⊤ I m j B y)) (z.j (perm (l.g m) (I B y))) _ _).trans
        (excess_mono₃ (by simp [Layout.parametrisedWords]) le))
      rw [e₁, e₂]
      refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right h₁ (exc_nonneg ..)) (mul_le_mul_of_nonneg_right h₂ (exc_nonneg ..)))
      rw [rest, show exc (z.j (perm (l.g m) (I B y))) (z.x (perm (l.g m) A)) = z.type (A, I B y) by simp [Pt.type]]
      linear_combination mul_le_mul_of_nonneg_left h (show 0 ≤ X.rank * exc ⊤ A ^ m * (2 ^ j * (1 - σ) ^ m) by positivity)

end

variable [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var) [v.Pointed]

theorem exists_type_lt_of_excess_pos (top : v.field = ⊤) {B : Fibre v.variety.const} {y : Q → B.κ.Sub Unit} {I : FibrewiseSubspaceMap v.variety.const Q} (poly : Poly R T I) (c : T.Countable)
    (part : B.IsPartial C y) (oC : ∀ p, On (R p) (C p)) (oy : ∀ p, On (R p) (y p)) (pos : 0 < exc ⊤ (I (.generic _) C)) {δ : ℝ} (p : 0 < δ) (one : δ ≤ 1) :
    ∃ z : B.Pt, z.type (I (.generic _) C, I B y) < δ := by
  by_contra! bad
  set A₀ : F.Sub Unit := I (.generic _) C
  have le_one (N A : F.Sub Unit) : exc N A ≤ 1 := (excess_le_rk₂ ..).trans (by simpa using rk_mono (le_top (a := N)))
  obtain ⟨M, decay, M0⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - δ / 4) (by linarith) (by linarith)).eventually_le_const (u := 1 / 32) (by simp)).and
    (eventually_gt_atTop 0)).exists
  have g0 : 0 < exc ⊤ A₀ / (24 * M) := by positivity
  obtain ⟨A, fin, near⟩ := (dense_finite_top top).exists_dist_lt A₀ (lt_min g0 (lt_min (half_pos pos) (half_pos p)))
  simp only [lt_min_iff] at near
  have half : exc ⊤ A₀ ≤ 2 * exc ⊤ A := by linarith [excess_triangle₄ ⊤ A A₀, excess_le_dist₂ A A₀, dist_comm A A₀, near.2.1]
  have ρ : 0 < exc ⊤ A := by linarith
  obtain ⟨X, x⟩ : ∃ X, Separates v (1 / 2) X :=
    let ⟨W, mem, width⟩ := v.exists_frame (w := 5 / (1 / 2)) (by positivity)
    let ⟨α, x, _⟩ := (thin_separates v mem one_half_pos width).exists; ⟨_, x⟩
  obtain ⟨b, rank⟩ : ∃ b, X.rank * exc ⊤ A ^ M = 4 * b := ⟨_, (mul_div_cancel₀ _ four_ne_zero).symm⟩
  have b0 : 0 < b := by linarith [mul_pos x.finite.over.pos (pow_pos ρ M)]
  have b1 : b ≤ 1 := by
    have : X.rank ≤ 1 := le_one X.source X.kernel
    linarith [mul_le_of_le_one_right X.rank_nonneg (pow_le_one₀ (n := M) ρ.le (le_one ⊤ A))]
  obtain ⟨η, η0, small⟩ := exists_between (lt_min g0 (lt_min one_pos (show 0 < b ^ 4 / 3 ^ M by positivity)))
  simp only [lt_min_iff] at small
  have all {ι : Type} [Finite ι] (A : F.Sub ι) : v.field A := top ▸ trivial
  obtain ⟨D, A', E, e, van, d, a⟩ := field_le_slow v S.nhd_mem (σ := .id F) (fun A => (v.act.one_apply (all A)).symm) (all A₀) η η0
  have nearly : Nearly v E (1 / (6 * M)) ⊤ A D := ⟨A', van, by
    grw [excess_triangle₄ A' A₀ A, excess_le_dist₂ A₀ A, a, small.1, near.1, half]; exact le_of_eq (by ring)⟩
  obtain ⟨ψ, ne, supp, thin, le⟩ := (thin_ne_zero.and ((thin_support S.nhd_mem).and ((thin_le (inv_pos.2 (one_pos.trans_le S.one_le_bound))).and
    (thin_le_profile (ψ := (1 / 2 : ℝ) • E) (by simpa))))).exists
  obtain ⟨T₁, c₁, oA⟩ := exists_on A
  obtain ⟨T₂, c₂, oD⟩ := exists_on D
  replace c := c.union (c₁.union c₂)
  replace poly : Poly R (T ∪ (T₁ ∪ T₂)) I := poly.mono Set.subset_union_left
  replace oA : On (T ∪ (T₁ ∪ T₂)) A := On.inr (On.inl oA)
  replace oD : On (T ∪ (T₁ ∪ T₂)) D := On.inr (On.inr oD)
  generalize T ∪ (T₁ ∪ T₂) = T at c poly oA oD
  have unit := x.finite.mul (Polarised.Finite.pow fin M)
  obtain ⟨n, tiny, big⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).mul_const
    (v.variety.cls (X * sys ⊤ A ^ M) ⬝ v.variety.cls (X * sys ⊤ A ^ M))).eventually_lt_const (u := ψ.area / 8) (by simpa using area_pos.2 ne)).and
    (eventually_ge_atTop 30)).exists
  obtain ⟨l⟩ := Layout.nonempty (X ^ n) c
  have eq := Letter.sys_layout l (M * n) (Class.top _) oA
  have pow := eq.trans (show _ = (X * sys ⊤ A ^ M) ^ n by rw [mul_pow, pow_mul])
  have fl := pow ▸ unit.pow n
  have cl : v.variety.const l.N := by simpa [← l.sys_eq] using (x.finite.pow n).over.source
  have cs : v.variety.const (l.source (M * n) ⊤) := by simpa using fl.over.source
  have rl : exc (l.source (M * n) ⊤) (l.kernel (M * n) A) = (4 * b) ^ n := by simpa [rank] using congrArg Sys.rank pow
  have sub {B : Fibre v.variety.const} {y : Q → B.κ.Sub Unit} (o : ∀ p, On (R p) (y p)) : l.parametrisedWords ⊤ I (M * n) (4 * n) B y ≤ B.c (l.source (M * n) ⊤) :=
    (l.specialised_ideal_words_eq_words cl v.const.top (Class.top _) (poly.on o) (by simp) _ _).trans_le inf_le_left
  have low := x.le_colength_of_near (e := 1 / 4) (g := 1 / 16) (s := 4 * n) (u := 1 / 4) (t := fun m => m / 4 + 1) (δ := (b ^ 4) ^ n) top supp
    (by grw [peak_le.2 thin, mul_inv_le_one]; linarith [S.one_le_bound]) fl ((Sys.over_sys.2 ⟨v.const.top, trivial, ρ⟩).pow _) eq
    (poly.poly_parametrisedWords l cl v.const.top (Class.top _) _ (4 * n)) (Letter.countable_used l _) (Letter.on_source l _ (Class.top _)) (Letter.on_kernel l _ oA) part oy oC
    (sub oy) (sub (B := .generic _) oC) (Letter.on_graded l _ (Class.top _) oD le_rfl _)
    ((Letter.excess_graded_words_le l _ poly oC cl v.const.top (Class.top _) oD le_top d _ (n + 1)).trans (by
      grw [show rk l.N ≤ 1 by simpa using le_one l.N ⊥, pow_le_pow_of_le_one η0.le small.2.1.le n.le_succ, small.2.2]; simp [div_pow, pow_mul, mul_div_cancel₀]))
    (fun m => by grw [Nat.cast_succ, Nat.cast_div_le]; simp [div_eq_inv_mul])
    (squeeze_zero (fun _ => by rw [rl]; positivity) (fun m => by
      rw [rl, ← pow_mul, ← pow_mul, mul_pow, mul_pow, ← pow_mul b]
      grw [pow_le_pow_of_le_one b0.le b1 (show n * m ≤ 4 * (n * (m / 4 + 1)) by rw [mul_left_comm]; gcongr; omega), mul_div_mul_right _ _ (by positivity),
        ← le_self_pow₀ (show (1 : ℝ) ≤ 4 by simp) (show n ≠ 0 by omega), ← div_pow])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by positivity) (by norm_num)))
    (((Letter.graded_layout l _ nearly (by positivity) cl v.const.top (Class.top _) oA oD).nearly _ n).mono (fun g => by
      have := le g; simp only [Divisor.smul_apply] at this ⊢
      grw [this, max_eq_left (by positivity), max_eq_left (by positivity), ← le_max_left]
      exacts [le_of_eq (by push_cast; ring), E.nonneg g]) (by
      rw [show 3 * (1 / (6 * M)) * (M * n : ℕ) - n = -(n / 2 : ℝ) by push_cast; field_simp; ring, Real.exp_neg]
      grw [← Real.add_one_le_exp, ← big]; norm_num) le_rfl)
    (by positivity) (by positivity) (by linarith)
  have high := colength_le_of_potential (ε := 1 / 4) (d := (1 / 2) ^ n) fl (v.whole top) one_pos le_rfl (by positivity) (by positivity) le_rfl (sub oy) fun w => ?_
  · rw [colength_top fl le_rfl, pow, Variety.cls_pow unit, smul_dot, dot_smul] at high
    exact (low.trans high).not_gt (by linear_combination mul_lt_mul_of_pos_left tiny (show (0 : ℝ) < 4 * n ^ 2 by positivity))
  have h₁ := (reducedExcess_le_excess _ _ one_pos).trans_eq (w.type_source cs (inf_le_left (b := l.kernel (M * n) A)))
  rw [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← GaussianFoundations.excess_eq_rank_sub_rank_inf₂, rl] at h₁
  have h₂ := (le_type_words_few_letters l (σ := δ / 4) poly oy cl oA w.centre (by linarith)
    (by nlinarith [bad w.centre, (abs_le.1 (w.centre.abs_type_sub A₀ A (I B y))).2, le_one ⊤ A, near.2.2]) (M * n) (4 * n)).trans
    (red_le_excMod (w.j (l.parametrisedWords ⊤ I (M * n) (4 * n) B y)) (w.x (l.source (M * n) ⊤ ⊓ l.kernel (M * n) A)) one_pos)
  rw [Sys.rank_pow, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow, rank] at h₂
  have : 0 ≤ 1 - δ / 4 := by linarith
  rw [sup_eq_right.2 (sub oy), Arc.potential, Arc.potential, rl]
  grw [h₁, ← h₂, decay]; exact le_of_eq (by field_simp; norm_num)

instance : PointsExtend := ⟨fun v _ top B Q _ C y part ε e => by
  have := Fintype.ofFinite Q
  choose R r oC using fun p => exists_on (C p)
  choose R' r' oy using fun p => exists_on (y p)
  replace oC (p) : On (R p ∪ R' p) (C p) := On.inl (oC p)
  replace oy (p) : On (R p ∪ R' p) (y p) := On.inr (oy p)
  obtain ⟨T, I, c, poly, pos, h⟩ := exists_product_type_mul_le (k := v.variety.const) (B := B) (fun p => (r p).union (r' p)) oC oy .univ
  obtain ⟨z, l⟩ := exists_type_lt_of_excess_pos v top poly c part oC oy pos (lt_min (mul_pos pos e) one_pos) (min_le_right ..)
  exact ⟨z, fun p => lt_of_mul_lt_mul_left ((h z p (by simp)).trans_lt (l.trans_le (min_le_left ..))) pos.le⟩⟩

end SteinbergRankThree.Gauss
