import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.ReductionChain
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.ApproximateCombination
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.ContactLimits

noncomputable section

namespace FormsAsCovers.Blur.Thick.Rules
open Grand GaussianFoundations.Galois GaussianFoundations.Laurent MulOpposite Matrix Filter Topology
open GaussianFoundations hiding red
open QuaternionForms hiding red ulim
open FormsAsCovers.Blur.Contact (red lat)
open FormsAsCovers.Blur.True (ground)
open Grand.Variety (Consts emb excess)
open Submodule (span subset_span)
open scoped Pointwise Grand.Volume

section
variable {K F E ι H : Type} [OpField K] [OpField F] [Consts K F] [VField E] [Fintype ι] [Fintype H] {ε : ℝ} {S : Set Site} {θ : Far.Pos} {e : Equation F}

theorem exists_pack (s : S.Countable) {b : H → F} (l : Lies Sᶜ b) {T : Set Site} (t : T.Countable) : ∃ (p : K) (β : H → K) (m : F), 0 < ‖p‖ ∧ p * p = p ∧ Lies (S ∪ T)ᶜ p ∧ Lies Sᶜ m ∧
    m * emb K F p = emb K F p ∧ emb K F p * m = m ∧ ∀ h, m * emb K F (β h) = emb K F p * b h := by
  classical
  obtain ⟨R, r, on⟩ := exists_lies b
  obtain ⟨u, off, mul, pos⟩ : ∃ u : Option H → Option H → K, Lies (S ∪ T ∪ R)ᶜ u ∧ (∀ i j k l, u i j * u k l = if j = k then u i l else 0) ∧ 0 < ‖u none none‖ := by
    obtain ⟨u, mul, -, n⟩ := GaussianFoundations.Laurent.exists_matrix_units (R := K) (Option H)
    obtain ⟨g, -, l⟩ := (Lies.of_fixed (x := (1 : K)) smul_one).exists_copy ((s.union t).union r) (Nominal.lies u)
    exact ⟨g • u, l, by simp [← smul_mul', mul], by simp only [Pi.smul_apply, rank_smul, n]; positivity⟩
  have lies (i j) := (OpHom.lies_iff (emb K F)).2 ((off.apply i).apply j)
  have comm (h) : Commute (b h) (emb K F (u none none)) := Apart.commute ⟨R, on.apply h, (lies ..).mono (by grind)⟩
  refine ⟨u none none, fun h => u h none, emb K F (u none none) + ∑ h : H, b h * emb K F (u none h), pos, by simp [mul], ((off.apply _).apply _).mono (by grind),
    (lies_prod.2 ⟨l, off.mono (by grind)⟩).of fun g e => ?_, ?_, ?_, fun h => ?_⟩
  · simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at e
    simp only [smul_add, Finset.smul_sum, smul_mul', ← map_smul, e]
  · simp [add_mul, Finset.sum_mul, mul_assoc, ← map_mul, mul]
  · simp [mul_add, Finset.mul_sum, (comm _).symm.left_comm, ← map_mul, mul]
  · simp [add_mul, Finset.sum_mul, mul_assoc, ← map_mul, mul, apply_ite (emb K F), (comm h).eq]

theorem faint_of_thin {Z : Set E} : Dense.Thin θ ε Z → Faint θ ⊥ ε Z := .imp fun w ⟨n, h⟩ => ⟨by simpa [exc], fun z m => (h z m).imp fun x l => ⟨0, by simp, by
  obtain ⟨c, s⟩ := exists_splits θ (z - w * x)
  simpa [norm_le_zero_iff.1 (s.rank_left.trans_le l)] using s.rest⟩⟩

theorem exists_letter (s : S.Countable) (on : Lies S (Sum.elim e.a e.b))
    (quasi : ∃ u : _ → F, Lies S u ∧ ∀ i, Sum.elim e.a e.b ⬝ᵥ u * Sum.elim e.a e.b i = Sum.elim e.a e.b i) {b : H → F} {c : H → e.κ × e.ι → K} (off : Lies Sᶜ b)
    (near : ∑ i, ‖e.m i.1 i.2 - ∑ h, b h * emb K F (c h i)‖ ≤ ε) (pos : 0 < ε) : ∃ (l : Letter K e Sᶜ) (m : F), Lies Sᶜ m ∧ ∀ {E : Type} [VField E] {θ : Far.Pos} (y x : F →ₒ E),
      (∀ a, 0 ≤ v (y a)) → (∀ a, 0 ≤ v (x a)) → (∀ c, y (emb K F c) = x (emb K F c)) → Dense.Thin θ ε (.range fun i => y (e.a i) - ∑ j, y (e.b j) * x (e.m j i)) →
      exc (red θ (linEmb (y.comp (emb K F)) l.rel)) (red θ (linEmb y (kerRow (Sum.elim e.a e.b)) ⊔ (ran (x m)).pow _)) +
        exc ⊤ (red θ (ran (y (emb K F l.p))) ⊔ red θ (ran (x m))) < 3 * ε * exc ⊤ (ran (x m)) := by
  obtain ⟨M, eq⟩ : ∃ M : _ → F, ∀ i, ∑ h, b h * emb K F (c h i) = M i := ⟨_, fun _ => rfl⟩
  simp only [eq] at near
  obtain ⟨T, t, lM⟩ := exists_lies M
  obtain ⟨p, β, m, p0, idem, lp, lm, mp, pm, mβ⟩ := exists_pack (K := K) s off t
  let l : Letter K e Sᶜ := ⟨p, fun j i => ∑ h, β h * c h (j, i), idem, lp.mono (by grind), by simpa⟩
  refine ⟨l, 1 - m, lies_sub (.of_fixed smul_one) lm, fun {E _ θ} y x iy ix same thin => ?_⟩
  have mm : m * m = m := by nth_rw 2 [← pm]; rw [← mul_assoc, mp, pm]
  have q : exc ⊤ (ran (x (1 - m))) = ‖p‖ := by
    have := le_antisymm (pm ▸ rank_mul_le_left (emb K F p) m) (mp ▸ rank_mul_le_left m (emb K F p))
    rw [exc, top_sup_eq, rk_ran, x.rank_map, rank_one_sub mm]; simp_all
  have apart {a : F} (l : Lies S a) : x m ⫫ y a := .symm ⟨S, (y.lies_iff).2 l, (x.lies_iff).2 lm⟩
  have mem (z) : ran (z - x m * z) ≤ ran (x (1 - m)) := ran_le_ran.2 ⟨z, by simp [sub_mul]⟩
  have two := Onto.excess_top_le_of_onto (θ := θ) (B := ran (x (1 - m))) (ε := 0) (iy (emb K F p)) ⟨_, Submodule.smul_mem _ (op (𝒪.mk _ (ix m))) (subset_span rfl), 0, by simp,
    Set.singleton_subset_iff.2 ⟨0, _, mem 1, by change _ ≤ v (1 - y (emb K F p) * x m - _); simp [same, ← map_mul, pm]⟩⟩
  obtain ⟨w, dvd, nw⟩ := Variety.exists_dvd_all .univ fun i : e.κ × e.ι => y (e.b i.1) * x (e.m i.1 i.2 - M i)
  have faint : Faint θ ⊥ (ε + ε) (.range fun i => y (e.a i) - ∑ j, y (e.b j) * x (M (j, i))) :=
    ((faint_of_thin thin).add ((Faint.of_dvd (Z := {z | w ∣ z}) fun _ => id).weaken
      (nw.trans ((Finset.sum_le_sum fun _ _ => (Laurent.rank_mul_le_right ..).trans_eq (x.rank_map _)).trans near)))).subset <| Set.range_subset_iff.2 fun i =>
      ⟨_, ⟨i, rfl⟩, _, Finset.dvd_sum (s := .univ) fun j _ => dvd (j, i) (by simp), by simp [mul_sub]⟩
  obtain ⟨w, nw, low⟩ := faint.mul (Faint.of_dvd (Z := {x (emb K F p)}) (w := x (emb K F p)) (by simp)) (Set.finite_range _) (by simp)
    (Set.range_subset_iff.2 fun _ => (integers E).sub_mem (iy _) (v_dot (fun _ => iy _) fun _ => ix _)) (by simpa using ix _) (On (S ∪ T)).bot (On _).bot
    (Set.forall_mem_range.2 fun i => (lies_prod.2 ⟨on.mono Set.subset_union_left, lM.mono Set.subset_union_right⟩).of fun g e => by
      simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply, Sum.forall, Sum.elim_inl, Sum.elim_inr] at e
      simp only [smul_sub, Finset.smul_sum, smul_mul', ← map_smul, e]) (.single (x.lies_iff.2 ((OpHom.lies_iff _).2 lp)))
  obtain ⟨u, lu, split⟩ := quasi
  have prim : Primitive (linEmb y (kerRow (Sum.elim e.a e.b))) (y <| Sum.elim e.a e.b ·) (y <| u ·) := ⟨fun _ => iy _, fun _ => iy _, (linEmb_kerRow ..).symm, fun z => by
    rw [← mul_dot]; congr 1; ext i; simpa only [dotProduct, map_mul, map_sum] using congrArg y (split i)⟩
  have one := prim.excess_reduction_le_norm (θ := θ) (B := ran (x (1 - m))) (w := w) (ran_apart (.symm ⟨S, lies_pi.2 fun i => y.lies_iff.2 (lu.apply i), x.lies_iff.2 (lies_sub (.of_fixed smul_one) lm)⟩)) <|
    dot_mem (X := l.rel) (κ := y.comp (emb K F)) (fun _ => iy _) <| by
      refine Finset.sup_induction (p := fun C : (lin K).Sub _ => ∀ ξ : _ → K, ξ ∈ C → _ ⬝ᵥ (y.comp (emb K F) <| ξ ·) ∈ Rules.low θ _ w) (fun ξ m => ?_) (fun _ a _ b ξ m => ?_) fun i _ ξ k => ?_
      · simp [(Lin.Sub.mem_bot.1 m : ξ = 0)]
      · obtain ⟨s, ms, t, mt, rfl⟩ := Lin.Sub.mem_sup.1 m
        simpa only [Pi.add_apply, map_add, ← dotProduct_add] using! add_mem (a s ms) (b t mt)
      obtain ⟨o, k⟩ := Converse.mem_line.1 k
      simp only [← k, map_mul, dot_mul]
      refine Submodule.smul_mem _ (op (𝒪.mk _ (iy (emb K F o)))) ?_
      obtain ⟨z, b, l', d⟩ := low (Set.mul_mem_mul ⟨i, rfl⟩ rfl)
      refine ⟨z, _, ran_add_le (mem ((y <| Sum.elim e.a e.b ·) ⬝ᵥ (y.comp (emb K F) <| l.vec i ·))) (l'.trans (by simp)), d.trans_eq (congrArg _ ?_)⟩
      suffices x m * (y <| Sum.elim e.a e.b ·) ⬝ᵥ (y.comp (emb K F) <| l.vec i ·) = (y (e.a i) - ∑ j, y (e.b j) * x (M (j, i))) * x (emb K F p) by rw [this]; abel
      have mc (j) : m * emb K F (l.c j i) = M (j, i) * emb K F p := by
        rw [(Apart.commute ⟨T, lM.apply _, (OpHom.lies_iff _).2 (lp.mono (by grind))⟩).eq, ← eq]; simp only [l, map_sum, Finset.mul_sum, map_mul, ← mul_assoc, mβ]
      refine (congrArg _ (l.dot_vec (y.comp (emb K F)).toRingHom _ i)).trans ?_
      change _ * (_ * y (emb K F p) - ∑ j, _ * y (emb K F _)) = _
      simp only [mul_sub, Finset.mul_sum, (apart (on.apply _)).commute.left_comm, same, ← map_mul x, mp, mc, sub_mul, Finset.sum_mul, mul_assoc]; rfl
  rw [q]
  rw [x.rank_map, OpHom.rank_map, show exc ⊤ (⊥ ⊔ ⊥ : (lin E).Sub Unit) = 1 by simp [exc]] at nw
  linarith [mul_pos pos p0]

theorem Alphabet.word_pos {J : Type} (𝒜 : Alphabet K F J) {z} (m : z ∈ 𝒜.pairs) (pos : ∀ j, 0 < exc ⊤ (z.B j)) :
    ∀ {w : List (Option J × 𝔖)}, (w.map fun l => l.2 '' 𝒜.Λ l.1).Pairwise Disjoint → 0 < exc ⊤ (z.word w)
  | [], _ => by simp [Pair.word, exc]
  | l :: w, .cons a b => (mul_pos (by simpa [exc, Converse.rk_smul] using pos l.1) (𝒜.word_pos m pos b)).trans_eq (excess_top_sup_eq_mul ((𝒜.on z m l.1).image l.2)
    ((𝒜.on_word m w).mono (Set.iUnion₂_subset fun _ k => (List.forall_mem_map.1 a _ k).subset_compl_left))).symm

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (𝓖 : Setting L n) {ι E : Type} [Finite ι] [VField E]

local notation "𝕊" => Sht (matrices L) n
local notation "𝔽" => Op (Sht (matrices L) n)
local notation "𝕂" => Op (SubField.lin (True.Ground.k (ground 𝓖)))

def values {k : Lin} [Tensor k] [Complete k] [Products k] (y : SitedFieldEmbedding k (lin E)) : Op k →ₒ E := (ofOp E).comp (.ofFEmb y)

theorem linEmb_values {k : Lin} [Tensor k] [Complete k] [Products k] (y : SitedFieldEmbedding k (lin E)) (X : Lin.Sub _ ι) : linEmb (values y) X = y ((ofOp (Op k)).toSitedFieldEmbedding X) :=
  congr($(lin_ext (σ := linEmb (values y)) (τ := y.comp (ofOp (Op k)).toSitedFieldEmbedding) (by simp [values])) X)

def const : SitedFieldEmbedding (lin 𝕂) 𝕊 := (ofOp 𝔽).toSitedFieldEmbedding.comp (linEmb (emb 𝕂 𝔽))

theorem const_eq : const 𝓖 = (ground 𝓖).k.incl.comp (ofOp 𝕂).toSitedFieldEmbedding := lin_ext fun a => by simpa [const, -graph_ofFEmb] using! graph_ofFEmb (ground 𝓖).k.incl a

theorem const_iff {X : Lin.Sub 𝕊 ι} : Dense.legFunctions _ n X ↔ ∃ Y, const 𝓖 Y = X := by
  rw [const_eq]
  refine ⟨fun m => ?_, fun ⟨Y, e⟩ => e ▸ (ground 𝓖).k.range_incl.le (SitedFieldEmbedding.range_self _ _)⟩
  obtain ⟨Y, -, rfl⟩ := (ground 𝓖).k.range_incl.ge m
  exact ⟨(toOp 𝕂).toSitedFieldEmbedding Y, by rw [SitedFieldEmbedding.comp_apply, ← SitedFieldEmbedding.comp_apply (σ := (ofOp 𝕂).toSitedFieldEmbedding), ← OpHom.toFEmb_comp]; simp⟩

theorem exists_view {y : Galois.Point 𝕊 (lin E)} (h : ∀ {ι : Type} [Finite ι] (X Y : Lin.Sub 𝕊 ι), Dense.legFunctions _ n X → Dense.legFunctions _ n Y →
    ∀ θ, exc (red θ (y X)) (red θ (y Y)) = exc X Y) : ∃ V : View 𝕂 𝔽 E, V.y = y.after (ofOp 𝔽).toSitedFieldEmbedding := by
  replace h (θ) {ι : Type} [Finite ι] (X Y : Lin.Sub _ ι) := (h _ _ ((const_iff 𝓖).2 ⟨X, rfl⟩) ((const_iff 𝓖).2 ⟨Y, rfl⟩) θ).trans ((const 𝓖).excess_hom_eq X Y)
  let σ := (y.after (const 𝓖)).toSitedFieldEmbedding fun ι _ X Y => by simpa [exc, Point.after] using (h 1 X Y).ge.trans ((red 1).excess_spec_le ..)
  exact ⟨⟨y.after (ofOp 𝔽).toSitedFieldEmbedding, (values σ).comp (toOp _), fun c => Contact.Exact.v_nonneg (y := σ) (fun θ _ _ => h θ) _,
    fun X => congr($(lin_ext (σ := σ) (τ := linEmb ((values σ).comp (toOp _))) (by simp [values])) X)⟩, rfl⟩

theorem map_kerRow [Fintype ι] (r : ι → 𝔽) : (ofOp 𝔽).toSitedFieldEmbedding (kerRow r) = Op.null fun _ : Unit => r := map_null _ (by simp)

variable {𝓖} in
@[reducible] def rule {ι : Type} [Fintype ι] (r : ι → 𝔽) (C : (lin 𝕂).Sub ι) {p : 𝕂} {S : Set Site} (s : S.Countable) (l : Lies S r) (o : Lies Sᶜ p) : Rule L n :=
  ⟨ι, r, const 𝓖 C, const 𝓖 (ran p), (const_iff 𝓖).2 ⟨_, rfl⟩, (const_iff 𝓖).2 ⟨_, rfl⟩, S, s, l, (const 𝓖).on (on_ran o)⟩

theorem exists_rule_of_equation (e : Equation 𝔽) {ε : ℝ} (pos : 0 < ε) : ∃ (S : Set Site) (s : S.Countable) (on : _) (l : Letter 𝕂 e Sᶜ) (B : Lin.Sub 𝕊 Unit), On Sᶜ B ∧
    ∀ (θ : Far.Pos) z, e.Holds θ ε z → (rule (Sum.elim e.a e.b) l.rel s on l.lies).Holds θ (3 * ε) (z.y.comp (Sht.flow _ n θ.1.log)).toPoint (z.x (Sht.flow _ n θ.1.log B)) := by
  classical
  obtain ⟨_, -, quasi, ⟨u, -, rfl⟩, -⟩ := exists_pivot ⊤ (Sum.elim e.a e.b)
  obtain ⟨S, s, on⟩ := exists_lies (Sum.elim e.a e.b, u)
  rw [lies_prod] at on
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt pos (Fintype.card (e.κ × e.ι))
  obtain ⟨H, _, b, c, off, near⟩ := Ladder.exists_near 𝓖 (fun i : e.κ × e.ι => e.m i.1 i.2) s q
  obtain ⟨l, m, lm, h⟩ := exists_letter s on.1 ⟨u, on.2, fun i => by simpa only [dotProduct_single_one] using quasi (Pi.single i 1) trivial⟩ off
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => near i).trans (by simpa using small.le)) pos
  refine ⟨S, s, on.1, l, (ofOp 𝔽).toSitedFieldEmbedding (ran m), SitedFieldEmbedding.on _ (on_ran lm), fun θ z k => ?_⟩
  have := h (values (z.y.comp (Sht.flow _ n θ.1.log))) (values (z.x.comp (Sht.flow _ n θ.1.log)))
    (Contact.Exact.comp (fun θ _ _ X Y => by simpa using z.isContact.left θ (Sht.act _ z.label.1⁻¹ X) (Sht.act _ z.label.1⁻¹ Y)) _).v_nonneg (z.isContact.right.comp _).v_nonneg
    (fun c => congrArg (ofOp _) (Op.graph_inj.1 (by
      simpa using z.same (Dense.legFunctions_flow ((const_iff 𝓖 (X := (emb 𝕂 𝔽 c).graph)).2 ⟨(toOp _ c).graph, by simp [const]⟩) θ.1.log))))
    (θ := θ) (by simp only [values, OpHom.ofFEmb_comp]; exact k)
  simpa only [← linEmb_ran, linEmb_comp, SitedFieldEmbedding.comp_apply, linEmb_values, map_kerRow] using! this

variable {𝓖} in
set_option maxHeartbeats 800000 in
theorem isStout {μ : Law L n} (h : μ.IsSpread 𝓖) (q : ℕ) : μ.IsStout 𝓖 q (4⁻¹ ^ (q + 1) / 144) := fun J _ a δ d0 => by
  have pos : (0 : ℝ) < 4⁻¹ ^ (q + 1) / 144 := by positivity
  have small := (mul_div_cancel₀ (4⁻¹ ^ (q + 1) : ℝ) (b := 144) (by simp)).le
  generalize (4⁻¹ ^ (q + 1) / 144 : ℝ) = ε at *
  choose S s on l B off holds using fun e => exists_rule_of_equation 𝓖 e pos
  obtain ⟨c, c0, h⟩ := h J (fun j => B (.single (a j))) (3 * ε) (by positivity) δ d0
  refine ⟨min (c / 2) (c * (c / 2) / 2 ^ (frank n - 1)), by positivity, fun θ t0 e likely => ?_⟩
  let eq (j : Option J) := j.elim e (.single <| a ·)
  obtain ⟨T, t, k₀, often⟩ := h ⟨θ, t0⟩ (B e) (fun j => rule _ (l (eq j)).rel (s _) (on _) (l _).lies) (Option.rec (off _) fun _ => off _) <| likely.trans_le <| by
    have bdd (s : Set (Touch L n)) : Embed.Bdd (s.indicator 1) := ⟨1, fun z => by by_cases m : z ∈ s <;> simp [m]⟩
    refine le_of_tendsto_of_tendsto' (Embed.tendsto_mean μ (bdd _)) (Embed.tendsto_mean μ (bdd _)) fun _ => Finset.expect_le_expect fun _ _ =>
      Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le_one) _
    rintro z m (_ | j); exacts [holds e ⟨θ, t0⟩ z m.1, holds _ ⟨θ, t0⟩ z (m.2 j)]
  choose R sub r lies using fun j => (l (eq j)).lies.exists_countable
  let 𝒜 : Alphabet 𝕂 𝔽 J := ⟨fun j => T \ S (eq j) ∪ R j, fun j => (t.mono Set.sdiff_subset).union (r j),
    {z | ∃ θ, z.θ = halve θ ∧ ∀ j, Lies (T \ S (eq j)) (z.B j) ∧ (l (eq j)).Holds z.V θ (6 * ε) (z.B j)}, fun z ⟨_, _, h⟩ j => (h j).1.mono Set.subset_union_left⟩
  have spells (j) : 𝒜.Spells j (eq j) (6 * ε) := ⟨⟨(l _).p, (l _).c, (l _).idem, (lies j).mono Set.subset_union_right,
    (on _).mono (Set.subset_compl_comm.1 (Set.union_subset (fun _ m => m.2) (sub j)))⟩, fun z ⟨θ, e, h⟩ => ⟨θ, e, (h j).2.1, (h j).2.2⟩⟩
  refine ⟨k₀ + 1, (often.and_eventually (eventually_ge_atTop 0)).mono fun u ⟨resists, u0⟩ k big U N ρ Λ Λ0 one sized few many => le_of_not_gt fun lt => ?_⟩
  have := sized.finite.of_finite_image (flow _).injective.injOn |>.fintype
  rw [← Subtype.range_coe (s := U)] at one sized few
  obtain ⟨ρ', l', lt⟩ := (((continuous_mul_const _).tendsto ρ).eventually_lt_const lt).exists_gt
  obtain ⟨A, w, p, C, X, G, ⟨ca, ln, lX, lG, lp⟩, len, num, dis, rG, cover, hull, faint⟩ := exists_rule (fun j => spells (some j)) (spells none) pos.le small few l'
  obtain ⟨E, _, θ, y, B, exact, letters, fails⟩ := resists (k + 1) (by omega) w (rule _ C ca ln lp) len num
    (.cons (List.forall_mem_map.2 fun _ m => (List.forall_mem_map.1 (List.pairwise_cons.1 dis).1 _ m).mono_right (Set.image_mono Set.subset_union_left))
      (List.pairwise_map.2 ((List.pairwise_map.1 dis.of_cons).imp (.mono (Set.image_mono Set.subset_union_left) (Set.image_mono Set.subset_union_left))))) one
    (sized.mono ((min_le_left ..).trans (half_le_self c0.le))) <| by
    refine ⟨const 𝓖 X, const 𝓖 G, c / 2 * Λ, by positivity, (const_iff 𝓖).2 ⟨_, rfl⟩, (const_iff 𝓖).2 ⟨_, rfl⟩, SitedFieldEmbedding.on _ lX, SitedFieldEmbedding.on _ lG,
      by simpa using (const 𝓖).toLax.mono cover, ?_, fun _ m le => ?_⟩
    · have := (rk_nonneg _).trans rG
      grw [(const 𝓖).rk_eq, rG, show k + 1 ≤ 2 * k by omega, Nat.cast_mul, mul_assoc, mul_pow, mul_left_comm, lt.le, min_le_right]
      exact le_of_eq (by push_cast; field_simp)
    obtain ⟨Y, rfl⟩ := (const_iff 𝓖).1 m
    have := hull Y Λ Λ0
    rw [← (ofOp 𝔽).toSitedFieldEmbedding.excess_hom_eq, map_kerRow] at this
    rw [(const 𝓖).excess_hom_eq, ← div_le_iff₀ Λ0] at le
    exact le_trans (by linarith [min_le_left (c / 2) (c * (c / 2) / 2 ^ (frank n - 1))]) (sub_le_iff_le_add'.2 this)
  obtain ⟨V, hV⟩ := exists_view 𝓖 fun X Y a b θ => exact θ X Y a b
  have e₁ {ι : Type} [Finite ι] (X : Lin.Sub _ ι) : y (const 𝓖 X) = linEmb V.κ X := by rw [← V.const, hV]; rfl
  have e₂ {ι : Type} [Fintype ι] (r : ι → 𝔽) : y (Op.null fun _ : Unit => r) = V.y (kerRow r) := by rw [← map_kerRow, hV]; rfl
  simp only [Rule.Holds, Rule.kernel, e₁, e₂, linEmb_ran, show 2 * (3 * ε) = 6 * ε by ring] at letters fails
  have mem : ⟨E, V, halve θ, B⟩ ∈ 𝒜.pairs := ⟨θ, rfl, fun j => ⟨(letters j).1, (le_add_of_nonneg_right (exc_nonneg ..)).trans (letters j).2.1.le, (letters j).2.2⟩⟩
  exact fails ((faint _ mem).trans_lt (mul_lt_mul_of_pos_right (by norm_num)
    (𝒜.word_pos mem (fun j => pos_of_mul_pos_right ((add_nonneg (exc_nonneg ..) (exc_nonneg ..)).trans_lt (letters j).2.1) (by positivity)) dis.of_cons)))

end FormsAsCovers.Blur.Thick.Rules
