import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Grid.IdealContainment
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Ideals.Pullback
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.Main
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Descent

noncomputable section
namespace RankTwoForms.Hybrid.Grid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Lin.Sub Nagata Varieties
variable {K L : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {q : ℕ} {W : Sys (Fun K.k)} {ρ : ℝ}

theorem mk_eq_zero {ξ : (fam L u).Cl} (a : (fam L u).dot (fam L u).rulings ξ = 0) (b : 0 ≤ (fam L u).dot ξ ξ) : NS.mk ξ = 0 := by
  have z : ‖ξ - 0‖ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by simpa [length_sq, a]) (sq_nonneg _))
  refine NS.coe_injective (Cyc.ext fun c => ?_)
  obtain ⟨c, rfl⟩ := Cyc.mk_surjective c
  simp only [NS.coe_zero, zero_mul, map_zero]
  induction c using Cycles.pow_induction with
  | pow η _ m =>
    obtain rfl | n := eq_or_ne m 1
    · rw [pow_one, ← NS.coe_mk, deg_mk_mul_mk, dot_comm, dot_eq_of_length z, map_zero]
    · simpa [Fin.prod_univ_succ, NS.coe_mk] using Cyc.deg_prod_eq_zero (s := .univ) (Fin.cons (NS.mk ξ) fun _ : Fin m => NS.mk η) (by simpa)
  | _ => simp [mul_add, *]

variable (pos : ∀ i, 0 < u i) (top : Tendsto u 𝒩 atTop)
include top

include pos in
theorem nef_of_terms {ξ : (fam L u).Cl} {a} (h : HasTerms ξ fun _ => a) (x : Surf.Nef a) : (NS.mk ξ).Nef := by
  obtain ⟨X, -, l⟩ := exists_isLine pos top x
  have e : project u L.S ξ = a := Surf.ext_dot (funext fun i => by simpa [eq_comm] using h.fst top i) fun Y => by
    by_cases y : L.S.Fixed Y
    · rw [← (isLine_cls pos y).inter, ← dot_apply]; exact (hasTerms_pow top y).dot_eq top h
    · simp [Surf.cls_of_not y]
  suffices NS.mk (ξ - (fam L u).cls X) = 0 by rw [map_sub, sub_eq_zero] at this; exact this ▸ NS.nef_cls X
  refine mk_eq_zero (by rw [map_sub]; simp only [dot_rulings, ← project_fst, e, l.eq, sub_self]) ?_
  have i := l.inter
  simp only [← dot_apply] at i
  simp [h.dot_eq top h, dot_comm ξ (cls _ X), i, e, l.eq]

theorem counts_pow (x : K.S.Fixed W) (f : K.Hom L) (w) (p : 0 ≤ ρ) : Counts u w ρ (Nagata.up f fun i => W ^ u i) (Nagata.up f fun i => W ^ u i) := by
  intro Y k c Λ y t _ l
  have a : (fam L u).Line (Nagata.up f fun i => W ^ u i) := ((fixed_map f x).fixed_line top (tendsto_self top)).congr (by simp [up_apply])
  have b := y.fixed_line top t
  simpa [(a.mul b).hull_eq l, cls_mul a.rational b.rational]

theorem exists_sections (h : O.Small B) (x : K.S.Fixed W) (f : K.Hom L) (z : Fin q → Centre K L) (e : ∀ a, (z a).toHom = f) (ρ0 : 0 < ρ) :
    letI P := Nagata.up f fun i => W ^ u i; letI v := (fam L u).vol ((fam L u).cls P)
    ∃ Y U, L.OverSub Y ∧ (fam K u).Rational U ∧ (∀ᶠ i in 𝒩, (Y i).whole = (P * Nagata.up f U) i) ∧ (fam L u).cls (Nagata.up f U) ≤ ρ • (fam L u).rulings ∧
      (∀ a, O.error (z a) B (1 • u) Y ≤ 0) ∧ v ≤ limShare (fam L u) Y * (fam L u).hull (fun i => (Y i).sub) v + q * (O.weight B + 5 * ρ) := by
  obtain ⟨v, c, rfl⟩ : ∃ (v : Fin q → PartialFieldEmb K.S.V.field L.k) (c : ∀ a {ι : Type} [Finite ι] (X : K.k.Sub ι), v a (Fun.const _ X) = f.emb X),
      z = fun a => ⟨f, v a, c a⟩ :=
    ⟨fun a => (z a).value, fun a _ _ X => e a ▸ (z a).value_const X, funext fun a => Centre.ext_value fun _ _ _ => rfl⟩
  let z (a) : Centre K L := ⟨f, v a, c a⟩
  have line := x.fixed_line top (tendsto_self top)
  obtain ⟨T, thin, pad, late⟩ := ((eventually_width_le_of_mem .univ ρ0).and ((eventually_isPad_up f).and (eventually_all.2 fun a => colength_le_weight_mul_sq h (z a) top one_pos ⟨_, line.even.normLe⟩
    line.rational (counts_pow top x f _ ρ0.le) (lt_add_one _) ρ0))).exists
  choose N A eq using fun n => (Nagata.up f (T.sys * fun i => W ^ u i) n).exists_rep
  choose S s sites using fun n => Sys.exists_sites (N n) (A n)
  choose b away apart using fun n => Jets.exists_copies O z B (fun _ => 1 * u n) (s n)
  have off (i n) := And.intro (On.compl (sites n).1 (away n i).2.symm) (On.compl (sites n).2 (away n i).2.symm)
  choose p p0 null length using fun i => late i N A (b · i) eq (off i)
  have o : (fam L u).Over fun n => sys (N n) (A n) := funext eq ▸ over_up f (T.over.mul line.over)
  let J i n := (b n i).relations (N n) (A n) (p i n)
  have on (i n S) (x : On S (N n)) (y : On S (A n)) : On (S ∪ (b n i).sites) (J i n) :=
    on_minimiser (p0 i n) (Class.inf _ (On.inl x) (On.inr (by simpa using (b n i).on_source))) (Class.sup _ (On.inl y) (On.inr (by simpa using (b n i).on_kernel)))
  have j (i) : L.OverSub _ := o.mono fun n o => (b n i).over_relations o (off i n) (p0 i n)
  let P n i := Fun.map f.emb (b n i).trivial
  let D n i := Fun.map f.emb (b n i).kernel
  let Z n i := (b n i).vanishing (N n) (J i n)
  let Y n := common (N n) (A n) (P n) (D n) (Z n)
  have a : ∀ᶠ n in 𝒩, Apart (L := L) (fun i => (b n i).sites) (N n) (A n) (P n) (D n) (Z n) := o.mono fun n o => by
    refine ⟨apart n, (off · n), fun i => by simpa [P, D] using And.intro (b n i).on_trivial (b n i).on_kernel, fun {i k} ne => ?_, o,
      fun i => by simpa only [SitedFieldEmbedding.sysMap_sys] using! (fixed_map f (b n i).null.1).isOver, fun i => by simpa [P, D] using (b n i).exc_trivial_kernel,
      fun i => (b n i).over_sections o (off i n) (p0 i n)⟩
    exact Class.inf _ (Class.inf _ (off k n).1 (by simpa using On.compl (b n i).on_trivial (apart n ne))) (Class.sup _ (Class.inf _ (off k n).1
      (On.compl (b n i).on_hamming (apart n ne))) (Set.union_eq_left.2 (apart n ne).subset_compl_left ▸ on i n _ (off k n).1 (off k n).2))
  have y : L.OverSub Y := a.mono fun _ a => a.isOver_common
  have Q : Null u fun n => ∏ i, sys (b n i).trivial (b n i).kernel := .of_terms (.of_forall fun n =>
    ⟨.prod fun i _ => (b n i).null.1, (Surf.cls_prod fun i _ => (b n i).null.1).trans (Finset.sum_eq_zero fun i _ => (b n i).null.2)⟩)
  have whole : ∀ᶠ n in 𝒩, Nagata.up f T.sys n * (Nagata.up f (fun i => W ^ u i) * Nagata.up f fun n => ∏ i, sys (b n i).trivial (b n i).kernel) n = (Y n).whole :=
    a.mono fun n a => (a.whole.trans (by simp [eq, up_apply, P, D, mul_assoc])).symm
  generalize (fun n => ∏ i, sys (b n i).trivial (b n i).kernel) = R at Q whole
  have share := (fam L u).tendsto_lim (y.mono fun n y => ⟨share_nonneg (Y n), y.share_le_one⟩)
  refine ⟨Y, _, y, T.rational.mul Q.1, whole.mono fun n e => by simp only [← e, map_mul, Pi.mul_apply]; ac_rfl, ?_, fun i => ?_, ?_⟩
  · rw [map_mul, cls_mul pad.box.even.rational (Q.up f).1, (Q.up f).cls, add_zero]; exact cls_box_le pad.box (by simpa using thin)
  · exact (le_of_tendsto_of_tendsto (O.tendsto_error _ B _ y) (O.tendsto_error _ B _ (a.mono fun _ a => a.part i)) (a.mono fun _ a => a.share_le _ i)).trans
      ((Origin.Copy.error_sections (b · i) h (tendsto_thick top one_pos) o (off i) (p0 i)).trans (O.error_le _ B _ (j i) (null i)))
  have l : (fam L u).Line (Nagata.up f fun i => W ^ u i) := ((fixed_map f x).fixed_line top (tendsto_self top)).congr (by simp [up_apply])
  have l0 := Growth.vol_nonneg (Nef.cls (𝓕 := fam L u) (Nagata.up f fun i => W ^ u i))
  have ox := l.over.mul (Q.up f).1.over
  refine ((l.hull_eq l0).trans (min_self _)).ge.trans <| ((covers_mul l.over (Q.up f).1.over).hull_le ox l.over l0).trans <|
    pad.hull_le_sub ox l0 ?_ (share.congr' (whole.mono fun n e => by simp only [e]; rfl))
  filter_upwards [whole, a, y, eventually_all.2 length] with n e a y length
  refine e ▸ ⟨⟨_, _, _, y.part, y.le, rfl, rfl⟩, (div_le_iff₀ y.whole.pos).1 (a.colength_le.trans ?_)⟩
  exact (Finset.sum_le_sum fun i _ => length i).trans (by simp [mul_assoc])

omit top in
theorem dot_centres (h : O.Small B) (w : (K.upow (tower q)).Hom L) {a b} (n : a ≠ b) :
    Surf.dot (O.divisor ((K.centres q a).push w) B) (O.divisor ((K.centres q b).push w) B) = 0 := by
  simp [h.proper.divisor_push, h.dot_divisor_centres, n]

include pos in
theorem fits_balls (h : O.Small B) (x : K.S.Fixed W) (w : (K.upow (tower q)).Hom L)
    (big : 2 * O.weight B * q + 4 * O.degree B * ((K.S.cls W).1 0 + (K.S.cls W).1 1) < Surf.dot (K.S.cls W) (K.S.cls W)) :
    Fits (fam L u) (∏ a, fun i => O.ham ((K.centres q a).push w) B (u i)) (NS.cls _ (Nagata.up (w.comp (K.diag _)) fun i => W ^ u i)) := by
  let f := w.comp (K.diag _)
  let z a := (K.centres q a).push w
  have ideal (a) : IsIdeal (fam L u) fun i => O.ham (z a) B (u i) := by simpa using isIdeal_hamming_of_small h (z a) top one_pos
  have eq : (Nagata.up f fun i => W ^ u i) = fun i => (Fun.map f.emb).sysMap W ^ u i := by ext; simp [up_apply]
  have t := hasTerms_pow top (fixed_map f x)
  rw [← eq, cls_map f x] at t
  have sum (s : Finset (Fin q)) : HasTerms ((fam L u).cls (Nagata.up f fun i => W ^ u i) - ∑ a ∈ s, idealDivisor (fam L u) fun i => O.ham (z a) B (u i))
      fun _ => w.cl ((K.diag _).cl (K.S.cls W) - ∑ a ∈ s, (1 : ℝ) • O.divisor (K.centres q a) B) := by
    induction s using Finset.cons_induction with
    | empty => simpa only [Finset.sum_empty, sub_zero, f, Ground.Hom.cl_comp] using t
    | cons a s _ ih => simpa only [Finset.sum_cons, sub_add_eq_sub_sub_swap, map_sub, one_smul, z, h.proper.divisor_push] using ih.sub (Schwarz.terms top h (z a))
  have e : NS.cls _ (Nagata.up f fun i => W ^ u i) - divisor (fam L u) (∏ a, fun i => O.ham (z a) B (u i)) =
      NS.mk ((fam L u).cls (Nagata.up f fun i => W ^ u i) - ∑ a, idealDivisor (fam L u) fun i => O.ham (z a) B (u i)) := by
    simp [divisor_prod fun a _ => ideal a, (ideal _).divisor_eq_mk_idealDivisor]
  have vol := (congrArg NS.vol e).trans ((NS.vol_mk _).trans (vol_eq_dot _))
  rw [(sum _).dot_eq top (sum _), w.change.dot_cl, h.dot_sub_sum] at vol
  simp only [one_pow, Finset.sum_const, Finset.card_fin, nsmul_one] at vol
  have nef := Surf.nef_cls (S := K.S) W
  have r := rational_up f (rational_pow top x)
  refine fits_of_count (.prod fun a _ => ideal a) (e ▸ nef_of_terms pos top (sum _) (w.change.nef (h.nef_sub_sum (t := 4 * O.degree B) nef (by simp) (by simp) (by simpa using big.le))))
    (vol ▸ by linarith [mul_nonneg (O.degree_nonneg B) (add_nonneg (nef.fst_nonneg 0) (nef.fst_nonneg 1))])
    (Growth.vol_nonneg (Nef.cls (𝓕 := fam L u) (Nagata.up f fun i => W ^ u i))) fun δ d => ?_
  obtain ⟨ρ, ρ0, small⟩ := exists_pos_mul_lt d (5 * q + 1)
  have : 0 ≤ q * ρ := by positivity
  obtain ⟨Y, U, y, rat, whole, thin, err, many⟩ := exists_sections top h x f z (fun _ => rfl) ρ0
  have based (a) : (z a).Based u Y := ⟨y, _, (rational_pow top x).mul rat, whole.mono fun _ e => e.trans (map_mul (Fun.map f.emb).sysMap _ _).symm⟩
  replace rat := rational_up f rat
  have part : IsPart (fam L u) Y := ⟨y, (r.mul rat).of_eventuallyEq (whole.mono fun _ => .symm)⟩
  have roots := Growth.hasRoots_of_ray (𝓕 := fam L u) (tendsto_natCast_atTop_atTop.comp top) (fun _ _ => (fixed_map f x).fixed_ray top) (tendsto_self top)
  rw [← eq] at roots
  refine ⟨Y, part, fun M Q σ m q s k => (flat_of_roots roots).mul_right rat.over m q s (k.mp (whole.mono fun n e => by simp only [e]; exact id)), ?_, ?_, ?_⟩
  · rw [NS.cls, cls_congr whole, ← NS.cls, NS.cls_mul r rat, add_sub_cancel_left]
    exact (NS.norm_le_iff.2 ⟨(neg_nonpos.2 (smul_nonneg ρ0.le NS.H_nonneg)).trans (NS.cls_nonneg _), by simpa using NS.mk_mono thin⟩).trans (by linarith)
  · refine (localShare_prod_le (fun a _ => ideal a) (fun a _ b _ n => ?_) part).trans (Finset.sum_nonpos fun a _ => ?_)
    · simpa using divisor_ham_add_ham_eq_zero_of_orthogonal h h (z := z a) (z' := z b) rfl top one_pos one_pos (dot_centres h w n)
    obtain ⟨-, a', b⟩ := localShare_le_of_error h (z a) top one_pos (based a) (err a)
    have c := Cyc.deg_mul_nonneg (localShare_nonneg (ideal a) part) (.of NS.nef_H)
    obtain ⟨ξ, e⟩ := NS.mk_surjective (localShare (fam L u) (fun i => O.ham (z a) B (u i)) Y)
    simp only [one_mul, ← e, deg_mk_mul_mk] at a' b c ⊢
    exact (mk_eq_zero ((dot_comm ..).trans (a'.antisymm c)) (by simpa using b)).le
  · have := vol_eq_dot ((fam L u).cls (Nagata.up f fun i => W ^ u i))
    rw [t.dot_eq top t, f.change.dot_cl] at this
    exact vol ▸ by linarith

end RankTwoForms.Hybrid.Grid
