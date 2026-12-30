import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.ImageQuotient

noncomputable section
namespace SteinbergForms.Lifting
open GaussianFoundations RankTwoForms ValuedField Filter Topology Finset Nets CategoryTheory

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Fintype α] [DecidableEq α] {n W : ℕ} {A : Nets (Fin 2) n} {P : Unit → A.Parts} {ν : Sides Unit (Fin 2)}
  {F : Functional P ν W}

theorem sum_of_ext (long : F.IsLong) {σ : _ → Type} [∀ a, Finite (σ a)] {R : Rep K A.degrees σ} (adic : R.IsAdic P) {V : Finset α → _} {L : Finset α → _}
    (N : ∀ s, R.Lattice (V s) (L s)) {M : α → Piece K P} {r : α → ℝ} (zero : ∀ a, L ∅ a = ⊥) (pos : 0 ≤ r)
    (ext : ∀ θ ≥ 0, ∀ s, ∀ i ∉ s, ∃ Q, ((N s).cut θ).mod.Ext ((N (insert i s)).cut θ).mod Q ∧ Q.ranks = r i • ((M i).lattice.cut θ).mod.ranks) :
    (∀ U, A.defect U (N univ).1.mod ≤ ∑ i, r i * (M i).defect U) ∧ |(N univ).number F - ∑ i, r i * (M i).number F| ≤ 3 * W * ∑ i, r i * (M i).defect W := by
  have z (W θ) : A.size W ((N ∅).cut θ).mod = 0 := by simp [size, zero]
  have d (U θ) (p : 0 < θ) (s) : A.defect U ((N s).cut θ).mod ≤ ∑ i ∈ s, r i * A.defect U ((M i).lattice.cut θ).mod := by
    induction s using Finset.induction with
    | empty => simpa [z] using A.defect_le_size U ((N ∅).cut θ).mod
    | insert i s m ih => obtain ⟨_, ⟨_, _, e⟩, same⟩ := ext θ p.le s i m; grw [(A.defect_short U e).2.1, ih, sum_insert m, defect_of_ranks same, add_comm]
  have t (U) := tendsto_finsetSum univ fun i _ => ((M i).lattice.tends.defect U).const_mul (r i)
  simp only [id, ← mul_div_assoc, ← sum_div] at t
  refine ⟨fun U => le_of_tendsto_of_tendsto ((N univ).tends.defect U) (t U) ((eventually_gt_atTop 0).mono fun θ p => div_le_div_of_nonneg_right (d U θ p _) p.le),
    ge_of_tendsto ((t W).const_mul _) ((eventually_gt_atTop 0).mono fun θ p => ?_)⟩
  have chain (s : Finset α) : ∃ (k : ℕ) (X Y : ℕ → A.Mod (Subquot.Obj (Data.lin K))), X 0 = ((N ∅).cut θ).mod ∧ X k = ((N s).cut θ).mod ∧
      (∀ j < k, (X j).Ext (X (j + 1)) (Y j)) ∧ ∀ f : A.Mod (Subquot.Obj (Data.lin K)) → ℝ, (∀ P Q c, P.ranks = c • Q.ranks → f P = c * f Q) →
        ∑ j ∈ range k, f (Y j) = ∑ i ∈ s, r i * f ((M i).lattice.cut θ).mod := by
    induction s using Finset.induction with
    | empty => exact ⟨0, fun _ => _, fun _ => ((N ∅).cut θ).mod, rfl, rfl, by simp, by simp⟩
    | insert i s m ih =>
      obtain ⟨k, X, Y, a, b, c, d⟩ := ih
      obtain ⟨Q, e, same⟩ := ext θ p.le s i m
      refine ⟨k + 1, Function.update X (k + 1) ((N (insert i s)).cut θ).mod, Function.update Y k Q, by simpa, by simp,
        Nat.forall_lt_succ_right.2 ⟨fun j l => by simpa [l.ne, (l.trans k.lt_succ_self).ne] using c j l, by simpa [b] using e⟩, fun f h => ?_⟩
      rw [sum_range_succ_comm, sum_insert m, ← d f h, Function.update_self, h _ _ _ same]
      exact congrArg _ (sum_congr rfl fun j l => by simp [(mem_range.1 l).ne])
  obtain ⟨k, X, Y, a, b, c, e⟩ := chain univ
  have tors (s) := adic.tors (P := (N s).cut θ) fun _ => le_rfl
  have x := long.sub (b ▸ tors _) c
  rw [a, b, e (F ·.ranks) fun _ _ _ e => by rw [e, F.smul], e (A.defect W) fun _ _ _ e => defect_of_ranks e W,
    abs_nonpos_iff.1 ((F.valid.abs_le (tors ∅)).trans (by simp [z]))] at x
  grw [d W θ p ∅] at x
  simp only [sum_empty, sub_zero, zero_add, abs_le] at x
  have y := abs_le.1 (((N univ).abs_number_sub_le adic long p).trans (by grw [d W θ p]))
  have w := abs_le.1 ((abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun i _ => (abs_mul (r i) _).trans_le
    (mul_le_mul (abs_of_nonneg (pos i)).le ((M i).abs_number_sub_le long p) (abs_nonneg _) (pos i))))
  simp only [mul_sub, sum_sub_distrib, mul_left_comm _ (W : ℝ), ← mul_sum, ← mul_div_assoc, ← sum_div] at w
  exact abs_le.2 ⟨by linear_combination x.1 / θ + y.1 + w.2, by linear_combination x.2 / θ + y.2 + w.1⟩

omit [Fintype α] in
theorem Rep.Stable.finsetSup {L : Lin} {B J : Type} [Ring B] [Algebra ℚ B] {𝒜 : Degrees B J} {σ : J → Type} [∀ a, Finite (σ a)] {R : Rep L 𝒜 σ} {X : α → _}
    (h : ∀ i, R.Stable (X i)) (s : Finset α) : R.Stable fun a => s.sup (X · a) := by
  induction s using Finset.induction with
  | empty => exact .bot
  | insert i s _ k => simpa only [sup_insert] using! (h i).sup k

abbrev Piece.span {M N : Piece K P} (φ : α → M.Hom N) (s : Finset α := univ) : Piece K P := ⟨N.adic, .finsetSup (fun i => (φ i).image.stable) s⟩

theorem window_of_hom {a b s L} (m : s ∈ A.hom a b) (l : b ∈ window (Fin 2) L) : s = 0 ∨ a ∈ window (Fin 2) L :=
  (Forms.hom_cases m).imp_right fun ⟨_, e, _⟩ => mem_window.2 fun k => by subst e; exact le_self_add.trans (mem_window.1 l k)

abbrev Piece.trunc (M : Piece K P) (L : ℕ) : Piece K P :=
  have z (a b) : M.R.act a b 0 = 0 := by simpa using M.R.act_add (zero_mem (A.hom a b)) (zero_mem _)
  .mk (V := fun a => if a ∈ window _ L then M.V a else ⊥) (R := ⟨fun a b s => if b ∈ window _ L then M.R.act a b s else 0,
    fun p q => by split_ifs <;> simp [M.R.act_add p q], fun p q => by
      split_ifs with l k; exacts [M.R.act_mul p q, by simp [(window_of_hom p l).resolve_right k, z], by simp, by simp]⟩)
    ⟨⟨fun i => (M.adic.small i).imp fun _ h => ⟨h.1, fun a X => by dsimp only; split_ifs; exacts [h.2 a X, by simp]⟩⟩,
      fun m => by dsimp only; split_ifs; exacts [M.adic.integral m, by simp]⟩
    ⟨fun m l => by dsimp only at l ⊢; split_ifs at l ⊢ <;> first | exact M.stable.mem m l | simp_all,
      fun l => by dsimp only at l ⊢; split_ifs at l ⊢; exacts [M.stable.one l, by simp_all]⟩

abbrev Piece.Hom.trunc {M N : Piece K P} (φ : M.Hom N) (L : ℕ) : (M.trunc L).Hom (N.trunc L) :=
  ⟨φ.app, fun _ _ _ _ m l => by dsimp only at l ⊢; split_ifs at l ⊢ <;> first | exact φ.comm m l | simp_all, fun a => by dsimp only; split_ifs; exacts [φ.le a, by simp]⟩

theorem Piece.like_trunc {Λ : Type} {l : Filter Λ} {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {A : Λ → Nets (Fin 2) n} {P : ∀ j, Unit → (A j).Parts}
    (M : ∀ j, Piece (K j) (P j)) (u) {L : Λ → ℕ} (big : Tendsto L l atTop) {V : ∀ _, _} (s : ∀ j, ((M j).trunc (L j)).R.Stable (V j))
    (e : ∀ j, ∀ a ∈ window _ (L j), V j a = (M j).V a) : Like l u M fun j => ⟨((M j).trunc (L j)).adic, s j⟩ := by
  refine like_of_hom (fun j => ⟨fun a => if a ∈ window _ (L j) then 1 else 0, fun a b s x m _ => ?_, fun a => by split_ifs with m <;> simp [e, m]⟩) fun a =>
    (Asymptotics.isLittleO_zero ..).congr' ((eventually_all.2 fun k => big.eventually_ge_atTop (a k)).mono fun j m => by simp [Hom.error, mem_window.2 m, e, two_mul]) .rfl
  have z : (M j).R.act a b 0 = 0 := by simpa using (M j).R.act_add (zero_mem ((A j).hom a b)) (zero_mem _)
  dsimp only; split_ifs with p q
  exacts [rfl, by simp [(window_of_hom m p).resolve_right q, z], rfl, rfl]

variable (n W) in
theorem Piece.exists_copies : ∃ C : ℕ, ∀ {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Fintype α] [DecidableEq α] {A : Nets (Fin 2) n} {P : Unit → A.Parts} {ν}
    {F : Functional P ν W} {M N : Piece K P} (φ : α → M.Hom N), F.IsLong → (∀ i a, ((φ i).app a).act (ball 0) ≤ ball 0) →
    (∀ s a, ∀ i ∉ s, M.V a ⊓ ((φ i).app a).preimage ((span φ s).V a) = ⊥) →
    (∀ U, (span φ).defect U ≤ Fintype.card α * M.defect U) ∧ |(span φ).number F - Fintype.card α * M.number F| ≤ Fintype.card α * (C * M.defect C) := by
  obtain ⟨C, near⟩ := lattice_near Unit (Fin 2) n W
  refine ⟨C + 5 * W, fun {K _ _ α _ _ A P ν F M N} φ long int free => ?_⟩
  have le (s : Finset α) (a) : s.sup (fun i => ((φ i).app a).act (lat (M.V a))) ≤ ball 0 := Finset.sup_le fun i _ => (act_mono _ (lat_le_ball _)).trans (int i a)
  have c (i) := ((φ i).comm.map sub).mono fun a => lat_le_sub (M.V a)
  have h (s) : N.R.Lattice (span φ s).V fun a => s.sup fun i => ((φ i).app a).act (lat (M.V a)) :=
    ⟨(span φ s).stable, .finsetSup (fun i => M.lattice.stable.image (c i)) s, fun a => (le s a).within, fun a => by simp⟩
  obtain ⟨x, y⟩ := sum_of_ext long N.adic h (M := fun _ => M) (r := 1) (by simp) zero_le_one fun θ _ s i m => by
    let T := (h (insert i s)).cut θ
    have l (a) : ((h s).cut θ).top a ≤ T.top a := sup_mono (subset_insert ..)
    let Q : (N.R.map sub).Pair := ⟨T.top, _, T.upper, (h s).stable.sup T.lower, sup_le l T.le, fun a => (T.fin a).trans le_sup_right.within⟩
    have z (a) : lat (M.V a) ⊓ ((φ i).app a).submodulePreimage (((h s).cut θ).top a) = ⊥ := span_eq_bot.1 (by simpa using free s a i m)
    have bot (a) : Q.bot a = ((φ i).app a).act (twist |θ| (lat (M.V a))) ⊔ ((h s).cut θ).top a := by
      simp only [Q, T, Pi.sup_apply, sup_insert, GaussianFoundations.Hom.map_sup, act_twist]; exact (sup_left_comm ..).trans (congrArg _ (sup_eq_left.2 (twist_le _ (abs_nonneg θ))))
    have into (a) : lat (M.V a) ⊓ ((φ i).app a).submodulePreimage (Q.bot a) ≤ twist |θ| (lat (M.V a)) := fun x k => by
      obtain ⟨_, r, w, q, e⟩ := Lin.Sub.mem_sup.1 (bot a ▸ Lin.Map.mem_preimage.1 (Lin.Sub.mem_inf.1 k).2)
      obtain ⟨y, p, rfl⟩ := Lin.Map.mem_image.1 r
      rwa [(sub_eq_zero (a := x) (b := y)).1 (Lin.Sub.mem_bot.1 ((z a).le (Lin.Sub.mem_inf.2 ⟨sub_mem (Lin.Sub.mem_inf.1 k).1 (twist_le _ (abs_nonneg θ) p),
        Lin.Map.mem_preimage.2 (by rwa [map_sub, ← e, add_sub_cancel_left])⟩)))]
    have k := (c i).sends (P := M.lattice.cut θ) (Q := Q) (fun a => le_sup (f := fun i => ((φ i).app a).act _) (mem_insert_self i s)) fun a => le_sup_left.trans (bot a).ge
    have := k.isIso into fun a => sup_insert.trans_le (sup_le_sup_left le_sup_left _)
    refine ⟨Q.mod, Rep.Pair.ext_of (funext fun a => ?_) (inf_eq_right.2 Q.le).symm (sup_eq_left.2 Q.le), by simpa using (Degrees.Mod.ranks_congr (asIso k.hom)).symm⟩
    simp only [Pi.inf_apply, sup_insert, GaussianFoundations.Hom.map_sup]
    rw [← inf_sup_assoc_of_le _ (twist_le _ (abs_nonneg θ)), sup_eq_right, inf_comm]
    grw [twist_le _ (abs_nonneg θ), Lin.Map.act, ← Lin.Map.image_inf_preimage]
    exact (congrArg _ (z a)).trans_le (by simp)
  simp only [Pi.one_apply, one_mul, sum_const, card_univ, nsmul_eq_mul] at x y
  have e := near (M := span φ) (N := span φ) ⟨fun _ => 1, Rep.commutes_one, fun _ => (Lin.Map.image_one _).le⟩ (h _) (span φ).lattice long
    fun a => (act_one _).trans_le (le_lat_iff.2 ⟨((h _).span_eq a).le, le _ a⟩)
  simp only [Hom.error, Lin.Map.image_one, two_mul, sub_self, sum_const_zero, add_zero, number_eq] at e
  replace e : |(h univ).number F - (span φ).number F| ≤ _ := (congrArg (fun x => |_ - x|) ((span φ).number_eq (F := F))).ge.trans e
  refine ⟨x, ?_⟩
  have mono {U} (l : U ≤ C + 5 * W) : M.defect U ≤ M.defect (C + 5 * W) := defect_le_defect _ l
  replace x (U) : (span φ).defect U ≤ _ := x U
  grw [abs_sub_le _ ((h univ).number F), abs_sub_comm, e, y, x, x, mono (U := W) (by omega), mono (U := C) (by omega)]
  push_cast; linarith

end SteinbergForms.Lifting
