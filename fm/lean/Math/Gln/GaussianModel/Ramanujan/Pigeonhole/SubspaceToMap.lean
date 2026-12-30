import Gln.GaussianModel.Ramanujan.Pigeonhole.RankOnePacking
import Gln.GaussianModel.Ramanujan.Pigeonhole.Rado
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RamanujanBound.Pigeon
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Finset Maass
open scoped BigOperators

variable {L : Lin} [Tensor L] [Complete L] [Products L] {S₀ : Set Site}

theorem exists_between {e : Op L} {B : L.Sub Unit} {r : ℝ} (c0 : S₀.Countable) (i : e * e = e) (oe : Lies S₀ᶜ e) (oB : On S₀ᶜ B) (l : B ≤ e.range)
    (lo : rk B ≤ r) (hi : r ≤ ‖e‖) : ∃ q : Op L, q * q = q ∧ e * q = q ∧ q * e = q ∧ ‖q‖ = r ∧ B ≤ q.range ∧ Lies S₀ᶜ q := by
  obtain ⟨E, -, a, b, rank, -⟩ := (Products.out (L := L)).rich.exists_general_between (Y := fun _ : Unit => B) (fun _ => auxiliaryOperator_top) trivial trivial l lo hi
  obtain ⟨p, pp, rfl, -⟩ := Op.exists_proj (exists_isCompl E).choose_spec
  have ep : e * p = p := Op.ext fun x => (Op.mem_range_idem i).1 (b (x := fun _ => p x) (by simp))
  have range : (p * e).range = p.range := le_antisymm Op.range_mul_le (by simpa [mul_assoc, ep, pp] using Op.range_mul_le (x := p * e) (y := p))
  obtain ⟨S, sS, cS, oe⟩ := oe.exists_countable
  obtain ⟨S', sS', cS', oB⟩ := On.exists_countable oB
  obtain ⟨T, cT, d, oT⟩ := exists_on_union (S ∪ S') (p * e).graph
  obtain ⟨g, fix, fresh⟩ := exists_copy (cS.union cS') cT c0 d
  rw [← oe.fixed fun s m => fix s (.inl m), ← On.fixed oB fun s m => fix s (.inr m)]
  refine ⟨g • (p * e), ?_, ?_, ?_, by rw [rank_smul, ← Op.rk_range, range, rank], by simpa [-smul_mul', range] using a,
    by rw [Op.lies_iff, Op.graph_smul]; exact On.mono (On.copy oT fix) (Set.union_subset (Set.union_subset sS sS') fresh.subset_compl_left)⟩ <;>
    rw [← smul_mul'] <;> congr 1
  · rw [mul_assoc, ← mul_assoc e, ep, ← mul_assoc, pp]
  · rw [← mul_assoc, ep]
  · rw [mul_assoc, i]

theorem exists_along (a b : Op L) (Z : L.Sub Unit) : ∃ x, exc (a - b * x * a).range Z ≤ 1 - rk (Z ⊔ b.range) := by
  obtain ⟨z, -, -, rfl⟩ := Op.exists_proj (exists_isCompl Z).choose_spec.symm
  obtain ⟨y, h⟩ := Op.regular (z * b)
  refine ⟨y * z, ?_⟩
  rw [← norm_mul_eq, show z * (a - b * (y * z) * a) = (z - z * b * y * z) * a by noncomm_ring]
  have : z.ker ⊔ b.range ≤ (z - z * b * y * z).ker := sup_le (fun _ => by simp +contextual) fun v m => by
    obtain ⟨w, e⟩ := Op.mem_range.1 m
    simpa [← e, sub_eq_zero] using (DFunLike.congr_fun h w).symm
  grw [this, Op.rk_ker, rank_mul_le_left]; simp

omit [Complete L] [Products L] in
theorem exc_range_sub_le (x y : Op L) (Z) : exc (x - y).range Z ≤ exc x.range Z + exc y.range Z := by
  grw [← excess_sup_le₂, sub_eq_add_neg, Op.range_add_le, ← mul_neg_one y, Op.range_mul_le]

omit [Complete L] [Products L] in
theorem norm_le_excess_add_rank {x y : Op L} (l : x.range ≤ y.range) (Z) : ‖x‖ ≤ exc x.range Z + rk (Z ⊓ y.range) := by grw [← l, excess_eq_rank_sub_rank_inf₂, inf_comm]; simp

theorem norm_commutator_le {U P N : Op L} (ii : P * P = P) (jj : N * N = N) (c1 : U * P = P * U) (c2 : U * N = N * U) (x x' : Op L) (Z Z') :
    ‖N * x * P * (P * U) - U * N * (N * x' * P)‖ ≤
      exc (P - N * x' * P).range Z' + exc Z' (pre U Z) + exc (P - N * x * P).range Z + rk (Z ⊓ N.range) := by
  rw [show N * x * P * (P * U) - U * N * (N * x' * P) = N * x * (P * P) * U - U * (N * N) * x' * P by noncomm_ring, ii, jj]
  refine (norm_le_excess_add_rank (y := N) (by simpa only [c2, mul_assoc, ← mul_sub] using Op.range_mul_le) Z).trans (add_le_add ?_ le_rfl)
  rw [show N * x * P * U - U * N * x' * P = U * (P - N * x' * P) - (P - N * x * P) * U by simp [mul_sub, sub_mul, c1, mul_assoc]]
  refine (exc_range_sub_le ..).trans (add_le_add ?_ (excess_mono₃ Op.range_mul_le le_rfl))
  rw [range_mul, excess_img_operator]; exact excess_triangle₄ ..

variable {J A c : Type} [Fintype A] [DecidableEq A] [Fintype c] [Nonempty c]

structure OpRelation (S₀ : Set Site) (G : Letters (Op L) J A c) (η : ℝ) where
  q : Bool → A → Op L
  σ : ℝ
  φ : c → Op L
  pos : 0 < σ
  idem (s) : OrthogonalIdempotents (q s)
  lies (s a) : Lies S₀ᶜ (q s a)
  sum (s) : ∑ a, ‖q s a‖ = σ
  disjoint (a) : ‖q true a‖ = 0 ∨ ‖q false a‖ = 0
  corner (v) : (∑ a, q false a) * φ v * ∑ a, q true a = φ v
  large : 2 * (σ - 𝔼 v, ‖φ v‖) ≤ η * σ
  comm (l) : 𝔼 v, ‖φ v * (∑ a, G.u l a v * q true a) - (∑ a, G.u l a v * q false a) * φ (G.τ l v)‖ ≤ η * σ

theorem Packed.keep {G : Letters (Op L) J A c} {C : ℝ} (h : Packed S₀ G C) (oG : ∀ l a v, Lies S₀ (G.u l a v)) {B : A → L.Sub Unit}
    (o : ∀ a, On S₀ᶜ (B a)) (le : ∀ a, B a ≤ (h.e a).range) (l v) (Y Y' : L.Sub Unit) :
    exc (Y' ⊔ univ.sup B) (pre (∑ a, h.e a * G.u l a v) (Y ⊔ univ.sup B)) ≤ exc Y' (pre (∑ a, h.e a * G.u l a v) Y) := by
  have ce (a) := ((oG l a v).apart (h.lies a) h.disjoint).commute.eq
  refine le_trans (excess_mono₃ le_rfl ?_) (excess_sup_right_le Y' _ (univ.sup B))
  refine sup_le (fun y m => mem_pre.2 (le_sup_left (a := Y) (mem_pre.1 m))) (Finset.sup_le fun a _ y m => mem_pre.2 ?_)
  apply show B a ≤ Y ⊔ univ.sup B from le_sup_of_le_right (le_sup (mem_univ a))
  have e : (∑ a, h.e a * G.u l a v) * h.e a = G.u l a v * h.e a := by simp [sum_mul, ← ce, mul_assoc, h.idem.mul_eq]
  replace e := DFunLike.congr_fun e (y ())
  rw [Op.mul_apply, Op.mul_apply, (Op.mem_range_idem (h.idem.idem a).eq).1 (le a m)] at e
  rw [e]; exact Op.apply_mem (On.indep_compl (Op.lies_iff.1 (oG l a v)) (o a)).symm m

theorem Packed.cancel {G : Letters (Op L) J A c} {C : ℝ} (h : Packed S₀ G C) (c0 : S₀.Countable) (oG : ∀ l a v, Lies S₀ (G.u l a v)) :
    ∃ (q : Bool → A → Op L) (σ : ℝ) (Z : c → L.Sub Unit), 0 < σ ∧ (∀ s, OrthogonalIdempotents (q s)) ∧ (∀ s a, Lies S₀ᶜ (q s a)) ∧
      (∀ s, ‖∑ a, q s a‖ = σ) ∧ (∀ a, ‖q true a‖ = 0 ∨ ‖q false a‖ = 0) ∧ (∀ s a a', h.e a' * q s a = if a' = a then q s a else 0) ∧
      (∀ s a a', q s a * h.e a' = if a = a' then q s a else 0) ∧ 𝔼 v, rk (Z v) ≤ 1 - σ ∧
      (∀ s, 𝔼 v, (1 - rk (Z v ⊔ (∑ a, q s a).range)) ≤ C * (σ + σ)) ∧
      ∀ l, 𝔼 v, exc (Z (G.τ l v)) (pre (∑ a, h.e a * G.u l a v) (Z v)) ≤ C * (σ + σ) := by
  obtain ⟨m, dm⟩ : ∃ m : A → ℝ, ∀ a, m a = max (h.w true a) (h.w false a) := ⟨_, fun _ => rfl⟩
  have m0 (s a) : h.w s a ≤ m a := by cases s <;> simp [dm]
  have m1 (a) : m a ≤ ‖h.e a‖ := by simp [dm, h.w_le]
  obtain ⟨σ, dσ⟩ : ∃ σ, ∀ s, ∑ a, (m a - h.w s a) = σ := ⟨∑ a, m a - 𝔼 v, rk (h.Y v), fun s => by rw [h.rank s, sum_sub_distrib]⟩
  have small := h.small
  rw [sum_congr (g := fun a => (m a - h.w true a) + (m a - h.w false a)) rfl fun a _ => by rw [dm]; clear * -; grind, sum_add_distrib, dσ, dσ] at small
  have pos : 0 < σ := (dσ true ▸ sum_nonneg fun a _ => sub_nonneg.2 (m0 ..)).lt_of_ne (by rintro rfl; linarith [h.nonneg])
  have one : ∑ a, ‖h.e a‖ = 1 := by rw [← norm_sum_orthogonal h.idem.1, h.idem.complete, norm_one]
  have w0 (s a) : 0 ≤ h.w s a := h.w_nonneg s a
  obtain ⟨B, b, big⟩ := rado c0 h.countable h.disjoint (fun p : A × Option Bool => h.lies p.1) (fun t : Bool × c => h.Y t.2)
    (fun t => univ ×ˢ {none, some t.1}) (sub_pos.2 small) (r := fun p => p.2.elim (‖h.e p.1‖ - m p.1) (m p.1 - h.w · p.1))
    (by rintro ⟨a, _ | s⟩ <;> simp [m0, m1])
  choose q qq eq qe norm le lies using fun s a => exists_between c0 (h.idem.idem a) ((h.lies a).mono h.disjoint.subset_compl_left)
    (b (a, some s)).1 (b _).2.1 (b _).2.2 ((sub_le_self _ (w0 s a)).trans (m1 a))
  simp only [Option.elim] at norm
  have eq' (s a a') : h.e a' * q s a = if a' = a then q s a else 0 := by rw [← eq, ← mul_assoc, h.idem.mul_eq]; split <;> simp [*]
  have qe' (s a a') : q s a * h.e a' = if a = a' then q s a else 0 := by rw [← qe, mul_assoc, h.idem.mul_eq]; split <;> simp
  have idem (s) : OrthogonalIdempotents (q s) := ⟨qq s, fun a a' n => by beta_reduce; rw [← qe, mul_assoc, eq']; simp [n]⟩
  have total (s) : ‖∑ a, q s a‖ = σ := by simp only [norm_sum_orthogonal (idem s), norm, dσ]
  obtain ⟨B₀, dB⟩ : ∃ B₀, B₀ = univ.sup fun a => B (a, none) := ⟨_, rfl⟩
  have upper : 𝔼 v, rk (h.Y v ⊔ B₀) ≤ 1 - σ := by
    have : rk B₀ ≤ ∑ a, (‖h.e a‖ - m a) := dB ▸ (apply_sup_le_sum rk_bot (rk_sup_le ..) _).trans (sum_le_sum fun a _ => (b _).2.2)
    grw [expect_le_expect fun v _ => rk_sup_le (h.Y v) B₀, expect_add_distrib, Fintype.expect_const, this, h.rank true, ← dσ true]
    simp only [sum_sub_distrib]; linarith
  have lower (s) : 𝔼 v, (1 - rk (h.Y v ⊔ B₀ ⊔ (∑ a, q s a).range)) ≤ C * (σ + σ) := by
    choose X Z off sub big using fun v => big (s, v)
    have hall := h.hall s (fun a v => X v (a, none) ⊔ X v (a, some s)) Z (fun _ _ => (On _).sup (off ..) (off ..))
      fun a v => sup_le (sub v (a, none)) (sub v (a, some s))
    have each (v) : 1 - rk (h.Y v ⊔ B₀ ⊔ (∑ a, q s a).range) + rk (h.Y v) + exc (Z v) (h.Y v) -
        ∑ a, rk (X v (a, none) ⊔ X v (a, some s)) * (‖h.e a‖ - h.w s a) ≤ ∑ a, h.w s a + (C * (σ + σ) - h.ε) := by
      have a : (univ ×ˢ {none, some s}).sup B ⊔ h.Y v ≤ h.Y v ⊔ B₀ ⊔ (∑ a, q s a).range := by
        rw [sup_comm, sup_assoc, sup_product_left]; gcongr; refine Finset.sup_le fun a _ => ?_
        rw [sup_insert, sup_singleton]
        exact sup_le_sup (dB ▸ le_sup_of_le (mem_univ a) le_rfl) ((le s a).trans (by
          simpa [sum_mul, (idem s).mul_eq] using Op.range_mul_le (x := ∑ a, q s a) (y := q s a)))
      have b : ∑ a, (‖h.e a‖ - h.w s a - rk (X v (a, none) ⊔ X v (a, some s)) * (‖h.e a‖ - h.w s a)) ≤
          ∑ a, ((‖h.e a‖ - m a) * (1 - rk (X v (a, none))) + (m a - h.w s a) * (1 - rk (X v (a, some s)))) := sum_le_sum fun a _ => by
        nlinarith only [m0 s a, m1 a, rk_mono (le_sup_left (a := X v (a, none)) (b := X v (a, some s))),
          rk_mono (le_sup_right (a := X v (a, none)) (b := X v (a, some s)))]
      have c := big v
      simp only [sum_product, sum_pair (Option.some_ne_none s).symm, Option.elim, sum_sub_distrib, exc] at b c ⊢
      linarith [rk_mono a]
    have := expect_le univ_nonempty fun v _ => each v
    simp only [expect_sub_distrib, expect_add_distrib, expect_sum_comm, ← expect_mul] at this ⊢
    linarith [h.rank s]
  refine ⟨q, σ, (h.Y · ⊔ B₀), pos, idem, lies, total, fun a => ?_, eq', qe', upper, lower,
    fun l => le_trans (expect_le_expect fun v _ => ?_) ((h.move l).trans small.le)⟩
  · simpa [norm, dm, sub_eq_zero] using le_total ..
  rw [dB]; exact h.keep oG (fun a => (b (a, none)).1) (fun a => (b (a, none)).2.1) ..

theorem Packed.relation {G : Letters (Op L) J A c} {C : ℝ} (h : Packed S₀ G C) (c0 : S₀.Countable) (oG : ∀ l a v, Lies S₀ (G.u l a v)) :
    Nonempty (OpRelation S₀ G (8 * C)) := by
  obtain ⟨q, σ, Z, pos, idem, lies, total, disjoint, eq, qe, upper, lower, move⟩ := h.cancel c0 oG
  have meet (s) : 𝔼 v, rk (Z v ⊓ (∑ a, q s a).range) ≤ C * (σ + σ) := by
    have a := expect_congr (s := univ) rfl fun v _ => rk_sup_add_inf (Z v) (∑ a, q s a).range
    have b := lower s
    simp only [expect_add_distrib, expect_sub_distrib, Fintype.expect_const, Op.rk_range, total] at a b; linarith
  choose x near using fun v => exists_along (∑ a, q true a) (∑ a, q false a) (Z v)
  have ii (s) := ((idem s).isIdempotentElem_sum (s := univ)).eq
  refine ⟨q, σ, fun v => (∑ a, q false a) * x v * ∑ a, q true a, pos, idem, lies, fun s => by rw [← norm_sum_orthogonal (idem s), total], disjoint,
    fun v => ?_, ?_, fun l => ?_⟩
  · simp only [← mul_assoc, ii]; simp only [mul_assoc, ii]
  · have each (v) : σ ≤ ‖(∑ a, q false a) * x v * ∑ a, q true a‖ + (1 - rk (Z v ⊔ (∑ a, q false a).range)) + rk (Z v ⊓ (∑ a, q true a).range) := by
      have := exc_range_sub_le (∑ a, q true a - (∑ a, q false a) * x v * ∑ a, q true a) (-((∑ a, q false a) * x v * ∑ a, q true a)) (Z v)
      grw [near, excess_le_rk₂ (Op.range (-_)), Op.rk_range, norm_neg, sub_neg_eq_add, sub_add_cancel] at this
      linarith [norm_le_excess_add_rank (x := ∑ a, q true a) le_rfl (Z v), total true]
    have := le_expect univ_nonempty fun v _ => each v
    simp only [expect_add_distrib] at this; linarith [lower false, meet true]
  refine (expect_le_expect (g := fun v => (1 - rk (Z (G.τ l v) ⊔ (∑ a, q false a).range)) + exc (Z (G.τ l v)) (pre (∑ a, h.e a * G.u l a v) (Z v)) +
    (1 - rk (Z v ⊔ (∑ a, q false a).range)) + rk (Z v ⊓ (∑ a, q false a).range)) fun v _ => ?_).trans ?_
  · have cq (s a) := ((oG l a v).apart (lies s a) disjoint_compl_right).commute.eq
    have ce (a) := ((oG l a v).apart (h.lies a) h.disjoint).commute.eq
    have left (s) : (∑ a, h.e a * G.u l a v) * ∑ a, q s a = ∑ a, G.u l a v * q s a := by simp [sum_mul_sum, ← ce, mul_assoc, eq]
    have right (s) : (∑ a, q s a) * ∑ a, h.e a * G.u l a v = ∑ a, G.u l a v * q s a := by simp [sum_mul_sum, ← mul_assoc, qe, cq]
    rw [← right true, ← left false]
    grw [← near, ← near]
    exact norm_commutator_le (ii _) (ii _) ((left _).trans (right _).symm) ((left _).trans (right _).symm) ..
  · simp only [expect_add_distrib]
    rw [Fintype.expect_bijective _ (Function.Involutive.bijective (G.τ_τ l)) _ (fun v => 1 - rk (Z v ⊔ (∑ a, q false a).range)) fun _ => rfl]
    linarith [lower false, meet false, move l]

end RamanujanBound.Pigeon
