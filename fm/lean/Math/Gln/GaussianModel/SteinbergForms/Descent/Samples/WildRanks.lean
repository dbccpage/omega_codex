import Gln.GaussianModel.SteinbergForms.Descent.Samples.SectorTruncation

noncomputable section

namespace SteinbergForms.Descent.Sample
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Angle Filter Finset
open GaussianFoundations.Laurent (Op)

variable {Ω : Lin} [Tensor Ω] {J J' : Type} [Preorder J] [Fintype J] [DecidableEq J] [Preorder J'] [Fintype J'] [DecidableEq J']

theorem exists_extension {f : J' → J} (m : Monotone f) (inj : f.Injective) {U : J →o Set Site} {A : Matrix J' J' (Op Ω)} (a : A ∈ adm (U.comp ⟨f, m⟩)) :
    ∃ B ∈ adm U, (∀ ρ : J → J → Op Ω, value ρ B = value (fun w' w => ρ (f w') (f w)) A) ∧ ∀ X : Cx Ω J, X.dg.rank B = (X.comap f m).dg.rank A := by
  have ite (p : Prop) [Decidable p] (a : Op Ω) (x) : (if p then a else 0) x = if p then a x else 0 := by split <;> rfl
  refine ⟨∑ w', ∑ w, .single (f w') (f w) (A w' w), sum_mem fun w' _ => sum_mem fun w _ => ?_, fun ρ => ?_, fun X => ?_⟩
  · by_cases l : w ≤ w'; exacts [single_mem (m l) (a w' w).2, by simp [(a w' w).1 l]]
  · change AddMonoidHom.mk' (value ρ) (by simp [value, mul_add, sum_add_distrib]) _ = _
    simp only [map_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => value_single ..
  have k (x : J × X.ι → Ω.M) (v i) : X.dg.hom (∑ w', ∑ w, .single (f w') (f w) (A w' w)) x (v, i) =
      ∑ w', if f w' = v then (X.comap f m).dg.hom A (fun p => x (f p.1, p.2)) (w', i) else 0 := by
    simp [Dg.hom_apply X.dg, Dg.hom_apply (X.comap f m).dg, Matrix.single_apply, ite, ite_and]
  generalize ∑ w', ∑ w, Matrix.single (f w') (f w) (A w' w) = B at k
  have e (x) : Lin.Map.ofMat (.pull (Prod.map f id)) (X.dg.hom B x) = (X.comap f m).dg.hom A fun p => x (f p.1, p.2) := by
    rw [Lin.Map.ofMat_apply, Mat.pull_app]; exact funext fun p => (k ..).trans (by simp only [inj.eq_iff, sum_ite_eq', mem_univ, ↓reduceIte]; rfl)
  refine le_antisymm (quotRank_le_of_injective_map (.ofMat (.pull (Prod.map f id))) (fun _ h => ?_) fun _ h b => ?_)
    (excess_le_of_onto (.ofMat (.pull (Prod.map f id))) (fun _ h => ?_) fun x _ b => Lin.Sub.mem_pi.2 fun w => by simpa using! Lin.Sub.mem_pi.1 b (f w)) <;>
      obtain ⟨x, i, rfl⟩ := Lin.Map.mem_image.1 h
  · exact Lin.Map.mem_image.2 ⟨fun p => x (f p.1, p.2), Lin.Sub.mem_pi.2 fun w => Lin.Sub.mem_pi.1 i (f w), (e x).symm⟩
  · rw [e] at b; refine Lin.Sub.mem_pi.2 fun v => Set.mem_of_eq_of_mem (s := (X.bounds 0 v : Set _)) (funext (k x v)) (fun_sum_mem fun w _ => ?_)
    split_ifs with c; exacts [c ▸ Lin.Sub.mem_pi.1 b w, zero_mem (X.bounds 0 v)]
  refine ⟨_, Lin.Map.mem_image.2 ⟨fun p => ∑ w, if f w = p.1 then x (w, p.2) else 0, Lin.Sub.mem_pi.2 fun v =>
    fun_sum_mem (X := X.cycles 0 v) (f := fun w j => if f w = v then x (w, j) else 0) fun w _ => ?_, rfl⟩, ?_⟩
  · split_ifs with c; exacts [c ▸ Lin.Sub.mem_pi.1 i w, zero_mem (X.cycles 0 v)]
  · rw [e]; simp [inj.eq_iff]

theorem exists_within [Complete Ω] [IsRich Ω] {U : J →o Set Site} (u : ∀ w, (U w).Countable) {A : Matrix J J (Op Ω)} (a : A ∈ adm U) {t : J → Ω.Sub Unit}
    (o : ∀ w', On (U w')ᶜ (t w') ∧ ∀ w, (A w' w).range ≤ t w') : ∃ r, Within U A r ∧ ∀ w, rk (r w) ≤ rk (t w) + ∑ w', ‖A w' w‖ := by
  choose p i on e using fun w => exists_proj (X := univ.inf fun w' => (A w' w).ker) (u w) (Class.finsetInf _ fun w' _ => Twigs.ker_mem (a w' w).2)
  have k (w) := Twigs.op_sub Twigs.op_one (on w)
  refine ⟨fun w => t w ⊔ (1 - p w).range, ⟨a, fun w => Class.sup _ (o w).1 (Twigs.range_mem (k w)), fun w' w x => ((o w').2 w).trans le_sup_left (by simp),
    fun w => ⟨_, k w, fun x => ⟨SetLike.le_def.1 le_sup_right (by simp), ?_⟩⟩⟩, fun w => (rk_sup_le ..).trans (add_le_add_right ?_ _)⟩
  · simpa using (e w).le (by simp : (fun _ => p w x) ∈ _)
  have norm (a : Op Ω) : ‖a‖ = exc ⊤ a.ker := by
    convert (diag Unit a).rk_image ⊤ using 1; refine congrArg rk ?_; swap; congr 1
    all_goals ext; simp [GaussianFoundations.Laurent.unit_fun_eq]
    exact ⟨fun ⟨y, e⟩ => ⟨fun _ => y, e⟩, fun ⟨_, e⟩ => ⟨_, e⟩⟩
  refine (norm _).trans_le ((excess_mono₃ le_rfl (fun x h => ?_ : (p w).range ≤ _)).trans ?_)
  · obtain ⟨y, h⟩ : ∃ y, p w y = x () := by simpa using h
    simp [← h, ← Op.mul_apply, i, sub_mul]
  rw [e]; induction (univ : Finset J) using Finset.cons_induction with
  | empty => simp
  | cons v s _ ih => grw [inf_cons, sum_cons, excess_inf_le₂, ih, norm]

variable {h n s d : ℕ} {γ : ℝ}

theorem Slow.eventually_chance (S : Slow γ h s d) : ∀ᶠ n : ℕ in atTop, ∀ (P : Finset (Coin h n s)) T, ∑ R, chance d γ P R T / γ ^ h ≤ n ^ (d + 1) := by
  have := S.pos
  filter_upwards [eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop ((d + 1) * (h * s + 1) ^ d * Real.exp 1 / γ ^ h)] with n one big P T
  have card : #{R : Finset (Coin h n s) | #R ≤ d} ≤ (d + 1) * ((h * s + 1) * n) ^ d := by
    rw [show ({R | #R ≤ d} : Finset (Finset (Coin h n s))) = (range (d + 1)).biUnion (univ.powersetCard ·) by ext; simp]
    refine (card_biUnion_le_card_mul _ _ _ fun k m => ?_).trans_eq (by rw [card_range])
    grw [card_powersetCard, Nat.choose_le_pow]; gcongr; exacts [Nat.mul_pos (by simp) one, by simp [add_mul], by simpa using m]
  grw [← sum_div, ← sum_filter_of_ne fun R _ e => (chance_ne e).2, sum_le_card_nsmul _ _ _ fun _ _ => S.chance_mem.2, nsmul_eq_mul, card]
  push_cast; linear_combination (norm := (rw [mul_pow]; exact le_of_eq (by ring))) n ^ d * big

theorem sum_chance_empty (p : 0 < γ) (four : 4 ∣ h) (P : Finset (Coin h n s)) : ∑ T, (-1) ^ (h - #T) * (chance d γ P ∅ T / γ ^ h) = 1 := by
  have := sum_coef_empty (h := h) (s := s) (n := n) (γ := γ)
  rw [show (-(γ * Complex.I)) ^ h = (γ ^ h : ℝ) by obtain ⟨k, rfl⟩ := four; push_cast; rw [pow_mul, pow_mul]; congr 1; ring_nf; simp] at this
  simp only [← mul_div_assoc]; rw [← sum_div, div_eq_one_iff_eq (by positivity), ← Complex.ofReal_re (γ ^ h), ← this, Complex.re_sum]
  exact sum_congr rfl fun T _ => by simpa [chance] using (Complex.re_ofReal_mul ((-1) ^ (h - #T)) _).symm

theorem Reg.sum_le {C : CoinSiteAssignment Ω (Coin h n s)} {Y y μ δ} (r : Reg d μ δ C Y y) (H : Slow γ h s d) (q S T) :
    ∑ R, chance d γ (unselectedIndices q) R T / γ ^ h * (Y.restrict y r.pos R).rank (Finset.map (picked q) S) ≤
      (∑ R : Finset (Coin h n s), chance d γ (unselectedIndices q) R T / γ ^ h) * ((1 + (h * s + d)) ^ d * μ ^ #S) := by
  have := r.pos; have := Y.unit_pos; have := H.pos
  rw [sum_mul]; refine sum_le_sum fun R _ => ?_
  by_cases z : chance d γ (unselectedIndices q) R T = 0; simp [z]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg H.chance_mem.1 (by positivity))
  have : (Y.restrict y r.pos R).rank (S.map (picked q)) ≤ Y.rank (S.map (picked q) ∪ R) / μ ^ #R := by
    simp only [Diagram.rank, Diagram.restrict, div_div]; gcongr; exact le_sup_left
  grw [this, r.rank_le, card_union_of_disjoint (.mono_right (chance_ne z).1 (by simp +contextual [disjoint_left])), card_map, pow_add, mul_comm, ← mul_assoc,
    mul_div_cancel_right₀ _ (by positivity)]
  push_cast; gcongr; exacts [by exact_mod_cast (card_le_univ S).trans (by simp), (chance_ne z).2]

theorem eventually_pick (α : Type) [Finite α] (s N : ℕ) (e : h = 4 * (d + N + 1)) {M : ℝ} (p : 0 < M) (b : ℝ) (pb : 0 < b) : ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : Lin} [Tensor Ω] {x : Coin h n s → Ω.Sub Unit} {μ q} {D : α → Diagram Ω (Vertex h n s)}, 0 < μ →
      (∀ a, excess x μ (M * (√n ^ h + 1)) q (fun p => ((D a).comap (Vertex.of p) (Vertex.of p).monotone).toTwoTermComplex) ≤ 0) →
        (∀ a S T, (D a).rank ⟨q, disjSum S T⟩ ≤ (n ^ (d + 1) * b + 1) * μ ^ #S) → ∃ p, ∀ a r,
          defect x p r ((D a).comap (Vertex.of p) (Vertex.of p).monotone).toTwoTermComplex ≤ 1 / n ^ N * (D a).unit * μ ^ (#r.1.2 + h) := by
  have := Fintype.ofFinite α
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (Fintype.card α * (2 * M) * (Fintype.card (Finset (Fin h × Fin s)) * Fintype.card (Finset (Fin h)) * (b + 1)))] with n one big Ω _ x μ q D pμ ex rank
  let f (p a r) := defect x p r ((D a).comap (Vertex.of p) (Vertex.of p).monotone).toTwoTermComplex / μ ^ (#r.1.2 + h) / (D a).unit
  have key (a) (_ : a ∈ univ) : ∑ r, ∑ p, f p a r ≤
      M * (√n ^ h + 1) * (Fintype.card (Finset (Fin h × Fin s)) * (Fintype.card (Finset (Fin h)) * (n ^ (d + 1) * b + 1))) := by
    simp only [f, ← sum_div _ _ (D a).unit]; rw [div_le_iff₀ (D a).unit_pos]
    grw [sub_nonpos.1 (ex a), sum_le_card_nsmul _ _ _ fun S _ => sum_le_card_nsmul _ _ ((n ^ (d + 1) * b + 1) * (D a).unit) fun T _ => ?_]
    · simp only [nsmul_eq_mul, card_univ, mul_assoc, le_rfl]
    rw [(presents_toComplex _).h_eq, div_le_iff₀ (by positivity), mul_right_comm, ← div_le_iff₀ (D a).unit_pos]; exact rank a S T
  obtain ⟨p, -, l⟩ := exists_le_of_sum_le ⟨q, mem_univ q⟩ (f := fun p => ∑ a, ∑ r, f p a r) (g := fun _ => 1 / n ^ N) <| by
    have : √n ^ h = n ^ (2 * (d + N + 1)) := by rw [e, show 4 * _ = 2 * (2 * (d + N + 1)) by ring, pow_mul, Real.sq_sqrt n.cast_nonneg]
    grw [← sum_comm_cycle, sum_le_card_nsmul _ _ _ key, this, add_le_add_right (one_le_pow₀ (n := 2 * (d + N + 1)) one) ((n : ℝ) ^ _),
      add_le_add_right (one_le_pow₀ (n := d + 1) one) ((n : ℝ) ^ _ * b)]
    simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_one_div]
    grw [le_div_iff₀ (by positivity), ← pow_le_pow_right₀ one (show 3 * (d + N + 1) + 1 ≤ h by omega)]
    linear_combination n ^ (3 * (d + N + 1)) * big
  have nn (a r) : 0 ≤ f p a r := div_nonneg (div_nonneg (Cx.size_nonneg ..) (by positivity)) (D a).unit_pos.le
  refine ⟨p, fun a r => ?_⟩
  rw [← div_le_iff₀ (by positivity), ← div_le_iff₀ (D a).unit_pos]
  exact ((single_le_sum (fun r _ => nn a r) (mem_univ r)).trans (single_le_sum (fun a _ => sum_nonneg fun r _ => nn a r) (mem_univ a))).trans l

end SteinbergForms.Descent.Sample
