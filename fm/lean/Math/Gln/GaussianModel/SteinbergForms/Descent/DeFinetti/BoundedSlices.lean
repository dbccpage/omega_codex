import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.RandomFactor

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Twigs Equiv Finset Filter Topology
open Function (update update_apply update_self update_injective update_eq_iff comp comp_def Injective not_injective_iff)
open GaussianFoundations.Laurent (Op)

variable {K F : Lin} {J ι γ α : Type} [Fintype ι] [Fintype γ] [Fintype α] {ε : ℝ} {Z : Set Site}

open Classical in
theorem exists_small_support (v : ι → γ → ℝ) {p : ι → ℝ} (z : 0 ≤ p) :
    ∃ p' : ι → ℝ, 0 ≤ p' ∧ #{i | p' i ≠ 0} ≤ Fintype.card γ ∧ ∀ x, ∑ i, p' i * v i x = ∑ i, p i * v i x := by
  induction e : #{i | p i ≠ 0} using Nat.strong_induction_on generalizing p with | _ n ih
  by_cases l : n ≤ Fintype.card γ; exact ⟨p, z, e ▸ l, fun _ => rfl⟩
  obtain ⟨c, sum, sub, pos⟩ : ∃ c : ι → ℝ, ∑ i, c i • v i = 0 ∧ (∀ i, p i = 0 → c i = 0) ∧ ∃ i, 0 < c i := by
    obtain ⟨c, sum, i, m, ne⟩ := (not_linearIndepOn_finset_iff (R := ℝ) (v := v) (s := {i | p i ≠ 0})).1 fun h => l (e ▸ by
      simpa only [Module.finrank_fintype_fun_eq_card, coe_sort_coe, Fintype.card_coe] using LinearIndependent.fintype_card_le_finrank h)
    exact ⟨fun l => if p l ≠ 0 then c i * c l else 0, by simp only [ite_smul, zero_smul, ← sum_filter, mul_smul, ← smul_sum, sum, smul_zero], by simp +contextual, i, by simp_all⟩
  obtain ⟨i, m, min⟩ := exists_min_image {i | 0 < c i} (fun i => p i / c i) (by simpa [Finset.Nonempty])
  replace m := (mem_filter.1 m).2
  obtain ⟨p', a, b, k⟩ := ih _ (e ▸ card_lt_card ⟨fun l => by simp; grind, fun s => by simpa [m.ne'] using @s i (by simp; grind)⟩) (p := fun l => p l - p i / c i * c l)
    (fun l => sub_nonneg.2 (if h : 0 < c l then (le_div_iff₀ h).1 (min l (by simpa)) else
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg (z i) m.le) (not_lt.1 h)).trans (z l))) rfl
  exact ⟨p', a, b, fun x => by simp [k, sub_mul, mul_assoc, ← mul_sum, show ∑ i, c i * v i x = 0 by simpa using congrFun sum x]⟩

open Classical in
theorem exists_small_supports (a b : γ → α) (ne : ∀ x, a x ≠ b x) (r : γ → ι → ι → ℝ) {p : α → ι → ℝ} (z : 0 ≤ p) (s : Finset α) : ∃ p' : α → ι → ℝ, 0 ≤ p' ∧
    (∀ a ∈ s, #{i | p' a i ≠ 0} ≤ Fintype.card (Option γ)) ∧ (∀ a, ∑ i, p' a i = ∑ i, p a i) ∧
      ∀ x, ∑ i, ∑ l, p' (a x) i * p' (b x) l * r x i l = ∑ i, ∑ l, p (a x) i * p (b x) l * r x i l := by
  induction s using Finset.induction with | empty => exact ⟨p, z, by simp⟩ | insert c s _ ih
  obtain ⟨p, z, few, tot, eq⟩ := ih
  obtain ⟨u, y, l, e⟩ := exists_small_support (fun i => Option.elim' 1 fun x => if a x = c then ∑ l, p (b x) l * r x i l else ∑ l, p (a x) l * r x l i) (z c)
  refine ⟨update p c u, le_update_iff.2 ⟨y, fun a _ => z a⟩, fun a m => ?_, fun a => ?_, fun x => ?_⟩
  · obtain rfl | n := eq_or_ne a c; exacts [by simpa using l, by simpa [n] using few a (by simpa [n] using m)]
  · obtain rfl | n := eq_or_ne a c; exacts [by simpa [tot] using e none, by simp [n, tot]]
  have := e (some x); rw [← eq]
  by_cases h : a x = c; subst c; simpa [(ne x).symm, mul_sum, mul_assoc] using this
  by_cases k : b x = c; swap; simp [h, k]
  subst c; rw [sum_comm, sum_comm (f := fun i l => p (a x) i * _ * _)]; simpa [h, mul_sum, mul_assoc, mul_left_comm] using this

variable [Tensor K] [Tensor F] [Preorder J] [Fintype J] [DecidableEq J] {L : Layout K J} {e : SitedFieldEmbedding K F} {𝒢 : ℕ → Set (Rep F J)}

omit [Preorder J] [DecidableEq J] in
theorem value_both {R : Type} [Ring R] (f g : J → J → R) (C) : value (both f g) C = value f (.of fun v' v => value g (.of fun u' u => C (v', u') (v, u))) := by
  simp only [value, Fintype.sum_prod_type, Matrix.of_apply, mul_sum, both, mul_assoc]; exact sum_congr rfl fun _ _ => sum_comm

theorem Pair.exists_half (φ : Pair L Z) {ρ : Rep F J} (o : ρ.LiesOn L.U) (b : Bool) : ∃ C ∈ adm L.U, ∀ {σ : Rep F J}, σ.LiesOn L.U →
    ‖bif b then φ.eval e ρ.f σ.f else φ.eval e σ.f ρ.f‖ = ‖value σ.f C‖ := by
  have off {a b} (n : a ≠ b) (v u' u) : On (φ.g a '' L.U v)ᶜ (φ.g b • ρ.f u' u).graph :=
    On.compl (on_smul (o u' u) _) ((φ.apart n).mono (Set.image_mono fun _ m => .inr (L.U_subset _ m)) (Set.image_mono fun _ m => .inr (L.U_subset _ m)))
  suffices ∃ C : Matrix J J (Op F), (∀ v' v, On (φ.g b '' L.U v)ᶜ (C v' v).graph) ∧ ∀ {σ : Rep F J}, σ.LiesOn L.U →
      (bif b then φ.eval e ρ.f σ.f else φ.eval e σ.f ρ.f) = value (φ.g b • σ.f · ·) C from
    let ⟨C, o, h⟩ := this
    ⟨_, trim_mem (C := C.map ((φ.g b)⁻¹ • ·)) fun v' v => On.mono (on_smul (o v' v) _) (Set.image_subset_iff.2 fun _ n m => n ⟨_, m, by simp⟩),
      fun k => by rw [h k, value_trim, ← op_norm_smul (φ.g b)⁻¹, smul_value]; simp⟩
  cases b
  · exact ⟨_, fun v' v => by exact value_mem (off (by simp) v) fun u' u => by simpa using On.mono (φ.on_C (v', u') (v, u)) (T := (φ.g false '' L.U v)ᶜ) (by grind),
      fun _ => value_both ..⟩
  exact ⟨_, fun v' v => by exact value_mem (off (by simp) v) fun u' u => by simpa using On.mono (φ.on_C (u', v') (u, v)) (T := (φ.g true '' L.U v)ᶜ) (by grind),
    fun k => (value_both ..).trans (value_comm (fun _ _ _ _ => (commute (on_smul (k _ _) _) (off (by simp) ..)).symm) _)⟩

variable [Complete K] [IsRich K]

theorem Layout.Narrow.exists_model (h : L.Narrow e 𝒢) (z : Z.Countable) (φ : γ → Pair L Z) (k : γ → ℕ) (q m) (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : Fin q → Rep F J, (∀ i, ρ i ∈ 𝒢 n ∧ (ρ i).LiesOn L.U ∧ (ρ i).total = 1) → ∃ M : MatrixModel q m ε L, ∀ (x) (π : Fin (k x) × Bool ↪ Fin q),
      ‖(List.ofFn fun t : Fin (k x) => (φ x).G t • (φ x).eval (M.j.comp (udiag _ K)) (M.f (π (t, false))).f (M.f (π (t, true))).f).prod‖ ≤
        ∏ t, ‖(φ x).eval e (ρ (π (t, false))).f (ρ (π (t, true))).f‖ + ε := by
  classical
  obtain ⟨g, d⟩ := exists_disjoint_copies (Fin q) (z.union L.countable_all)
  choose C mem eq using fun y : Σ x, Fin (k x) × Bool ↪ Fin q => (φ y.1).exists_formula z d y.2
  replace d := d.mono fun _ _ => Disjoint.mono (Set.image_mono Set.subset_union_right) (Set.image_mono Set.subset_union_right)
  obtain ⟨R, r, on⟩ := Site.exists_large (eventually_all.2 fun y : _ × _ × _ => eventually_on (C y.1 y.2.1 y.2.2).graph)
  filter_upwards [h q g (R \ ⋃ i, g i '' L.rest) m ε p d (r.mono Set.sdiff_subset) (Set.disjoint_iUnion_right.1 Set.disjoint_sdiff_left) (univ.image C)
    (forall_mem_image.2 fun y _ => ⟨mem y, fun w' w => On.inter (on (y, w', w)) (On.mono (mem y w' w).2 (Set.compl_subset_compl.2
      (Set.subset_union_of_subset_right (Set.iUnion_mono fun _ => Set.image_mono Set.subset_union_left) _)))⟩)] with n h ρ hρ
  obtain ⟨P, le⟩ := h ρ (hρ · |>.1)
  obtain ⟨M, rank⟩ := P.exists_model d (s := fun y => (C y).map star) fun y w' w => ⟨fun n => by simp [(mem y w' w).1 n, -Op.mapHom_apply], by
    rw [Matrix.map_apply, Op.mapHom_apply, Op.graph_map]
    refine (udiag _ K).on (On.mono (On.inter (on (y, w', w)) (mem y w' w).2) fun x ⟨a, b⟩ c => c.elim (Set.disjoint_left.1 P.disjoint · (.inl ⟨a, fun c => ?_⟩)) (b <| .inr ·))
    exact b (.inr (Set.iUnion_mono (fun _ => Set.image_mono Set.subset_union_left) c))⟩
  refine ⟨M, fun x π => ?_⟩
  rw [← eq ⟨x, π⟩ ⟨fun i v' v => On.mono (M.liesOn i v' v) Set.inter_subset_left, M.sum, fun i l n =>
    M.comm n ((d n).mono (Set.image_mono Set.subset_union_right) (Set.image_mono Set.subset_union_right)),
    commute_of_flat (Nullstellensatz.FlatTheory.trans flat_star M.flat)⟩]
  refine (le_of_eq (.trans ?_ (rank ⟨x, π⟩))).trans ((le _ (mem_image_of_mem C (mem_univ _))).trans_eq ?_)
  · congr 2; exact Matrix.ext fun _ _ => Op.graph_inj.1 (by simp)
  have o i v' v := On.mono ((hρ i).2.1 v' v) (L.U_subset v')
  rw [eq ⟨x, π⟩ ⟨(hρ · |>.2.1), fun i => ?_, fun i l n _ _ _ _ => commute (on_smul (o ..) _) (On.compl (on_smul (o ..) _) (d n)), fun a b => (commute b (by simpa)).symm⟩,
    norm_prod_of_disjoint (fun s t n => (φ x).copies (Fin.val_injective.ne n)) fun t =>
      on_smul (On.mono ((φ x).on_eval e Set.subset_union_right (o _) (o _)) Set.sdiff_subset) _]; simp
  have : (∑ v, (ρ i).f v v).range = ⊤ := eq_of_le_of_rk_le le_top (by simpa [norm_sum_idem (ρ i).idempotents, Rep.total] using (hρ i).2.2.ge)
  exact Op.ext fun v => (Op.mem_range_idem (v := fun _ => v) (ρ i).idempotents.isIdempotentElem_sum).1 (this.ge trivial)

theorem Rep.total_le (ρ : Rep F J) : ρ.total ≤ 1 := (norm_sum_idem ρ.idempotents _).ge.trans (op_le_one _)

theorem Layout.Narrow.exists_stage (h : L.Narrow e 𝒢) {W : α → ℕ → Rep F J} (s : ∀ a, L.Slices (W a) 𝒢) (z : Z.Countable) (inf : Z.Infinite) (d : Disjoint L.shared Z)
    (φ : γ → Pair L Z) (k : γ → ℕ) (a : γ → Bool ↪ α) (m) (pos : 0 < ε) : ∀ᶠ n in atTop, ∃ T : Stage L Z α m (2 * ε), (∀ a, (W a n).total / 2 - ε ≤ ‖T.E a‖) ∧
      ∀ x, ‖(List.ofFn fun t : Fin (k x) => (φ x).G t • (φ x).eval (T.j.comp (udiag _ K)) (T.f (a x false)).f (T.f (a x true)).f).prod‖ ≤
        (‖(φ x).eval e (W (a x false) n).f (W (a x true) n).f‖ / 4 + ε) ^ k x + ε + (k x * 2) ^ 2 * ε := by
  classical
  obtain ⟨r, fine, r0⟩ := (((tendsto_inv_atTop_nhds_zero_nat.mul_const (1 + 2 * m * ∑ t, |L.c t|)).eventually_le_const (u := ε) (by simpa)).and (eventually_gt_atTop 0)).exists
  filter_upwards [eventually_all.2 fun a => (s a).mix _ (lt_min pos one_pos),
    (Iic (Fintype.card α * Fintype.card (Option γ) * r)).eventually_all.2 fun q _ => h.exists_model z φ k q m pos] with n mix model
  choose c p ρ p0 mem tot le using mix
  simp only [le_min_iff, abs_le] at tot
  have two a : ∑ t, p a t ≤ 2 := by linarith [(tot a).2.2, (W a n).total_le]
  let R x (i l : Σ a, Fin (c a)) := ‖(φ x).eval e (ρ i.1 i.2).f (ρ l.1 l.2).f‖
  have sig a (f : (Σ a, Fin (c a)) → ℝ) : ∑ i, (if i.1 = a then p i.1 i.2 else 0) * f i = ∑ t, p a t * f ⟨a, t⟩ := by simp [Fintype.sum_sigma]
  obtain ⟨u, u0, few, sum, eq⟩ := exists_small_supports (a · false) (a · true) (by simp) R (p := fun a i => if i.1 = a then p i.1 i.2 else 0)
    (fun a i => ite_nonneg (p0 ..) le_rfl) univ
  replace sum a : ∑ i, u a i = ∑ t, p a t := (sum a).trans (by simpa using sig a 1)
  let S := univ.biUnion fun a => {i | u a i ≠ 0}
  let v := (Fintype.equivFin (S × Fin r)).symm
  have mean a (f : (Σ a, Fin (c a)) → ℝ) : ∑ i, u a (v i).1 / 2 / r * f (v i).1 = (∑ i, u a i * f i) / 2 := by
    rw [v.sum_comp fun i => u a i.1 / 2 / r * f i.1, ← sum_subset (subset_univ S) (by simp +contextual [S]), ← sum_coe_sort S, Fintype.sum_prod_type, sum_div]
    congr! 1; simp; field_simp
  have one a : ∑ i, u a (v i).1 / 2 / r = (∑ t, p a t) / 2 := by simpa [sum] using mean a 1
  obtain ⟨M, rank⟩ := model _ (by simpa using Nat.mul_le_mul_right r (card_biUnion_le_card_mul _ _ _ few)) (fun i => ρ _ (v i).1.1.2) fun i => ⟨mem .., (s (v i).1.1.1).slice (mem ..)⟩
  obtain ⟨T, E, bound⟩ := M.exists_stage inf d (p := fun a i => u a (v i).1 / 2 / r) (fun a i => by have : 0 ≤ u a (v i).1 := u0 ..; positivity) (fun a => by linarith [one a, two a])
    pos.le (by positivity) (fun a i => by grw [single_le_sum (f := u a) (fun i _ => u0 a i) (mem_univ _), sum, two]; simp) fine
  refine ⟨T, fun a => by linarith [E a, one a, (tot a).1.1], fun x => (bound _ _ (a x) (fun i l => R x (v i).1 (v l).1) (fun _ _ => op_nonneg _) (rank x)).trans ?_⟩
  gcongr
  · exact sum_nonneg fun i _ => sum_nonneg fun l _ => mul_nonneg (by have : 0 ≤ u (a x false) (v i).1 := u0 ..; have : 0 ≤ u (a x true) (v l).1 := u0 ..; positivity) (op_nonneg _)
  have same := eq x
  simp only [mul_assoc, ← mul_sum, sig, mean _ (R x _)] at same ⊢
  rw [mean _ fun i => (∑ l, u _ l * R x i l) / 2]; simp only [← mul_div_assoc, ← sum_div, same]
  have on a t := ((s a).slice (mem a t)).1
  have l t : ∑ l, p (a x true) l * R x ⟨a x false, t⟩ ⟨_, l⟩ ≤ ‖(φ x).eval e (ρ _ t).f (W (a x true) n).f‖ + ε := by
    obtain ⟨C, c, e⟩ := (φ x).exists_half (e := e) (on _ t) true
    simp only [Bool.cond_true] at e; simp only [R, e (on _ _), e ((s _).liesOn n)]; grw [le _ C c, min_le_left]
  grw [sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (l t) (p0 _ t)]
  obtain ⟨C, c, e⟩ := (φ x).exists_half (e := e) ((s (a x true)).liesOn n) false
  simp only [Bool.cond_false] at e; simp only [e (on _ _), e ((s _).liesOn n), mul_add, sum_add_distrib, ← sum_mul]; grw [le _ C c, min_le_left, two]; linarith

end SteinbergForms.Descent
