import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.TestProducts
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.SharpTests
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.MeanGap
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.BlockBezout

namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField Finset Filter Topology
open scoped Pointwise

variable {L : Lin} [Tensor L] {τ N : Type} [Fintype τ] {G : N → N → Prop} {e θ : ℝ}

theorem excess_tiles_le_card_mul {O : τ → L.Sub Unit} {Z : τ → τ → L.Sub Unit} (h : ∀ s t, exc (O s) (Z s t) ≤ e) :
    exc (univ.sup O) (univ.sup fun s => univ.inf (Z s)) ≤ Fintype.card (τ × τ) * e := by
  have a (s : τ) (F : Finset τ) : exc (O s) (F.inf (Z s)) ≤ #F * e := by
    induction F using cons_induction with
    | empty => simp [exc]
    | cons t F _ i => rw [inf_cons, card_cons]; push_cast; linarith [excess_inf_le₂ (O s) (Z s t) (F.inf (Z s)), h s t]
  have b (F : Finset τ) : exc (F.sup O) (F.sup fun s => univ.inf (Z s)) ≤ #F * #(univ : Finset τ) * e := by
    induction F using cons_induction with
    | empty => simp [exc]
    | cons s F _ i => rw [sup_cons, sup_cons, card_cons]; push_cast; exact (excess_sup_sup ..).trans (by linarith [a s univ])
  simpa using b univ

theorem parted_tiles [ValuedField L] {S : τ × τ → Set Site} (d : Pairwise fun p q => Disjoint (S p) (S q)) {O : τ × τ → N × τ → L.Sub Unit}
    {β : τ × τ → ℝ} (h : ∀ p, SeparationWitness (S p) (fun i j => G i.1 j.1 ∧ (i.2, j.2) = p) 0 θ (e * β p) (O p)) (r : ∀ p i, rk (O p i) ≤ β p) (pos : 0 < θ) :
    Parted G 0 0 (Fintype.card (τ × τ) * (e * ∏ p, β p)) fun i => univ.sup fun s => univ.inf (O · (i, s)) := by
  classical
  have one {p i Z} (o : On (S p) Z) (x : exc (O p i) Z ≤ e * β p) : exc (univ.inf (O · i)) Z ≤ e * ∏ p, β p := by
    have ind {Z : L.Sub Unit} (o : On (S p) Z) : Indep Z ((univ.erase p).inf (O · i)) :=
      .symm (.finsetInf fun q m => On.indep ((h q).on i).2.1 o (d (ne_of_mem_erase m)))
    rw [← insert_erase (mem_univ p), inf_insert, prod_insert (by simp), ← mul_assoc]
    refine (excess_mono₃ le_rfl inf_le_left).trans ((isProduct_inf.excess_tensor_eq (ind ((h p).on i).2.1) (ind o)).trans_le ?_)
    refine mul_le_mul x ?_ (rk_nonneg _) ((exc_nonneg ..).trans x)
    rw [rk_finsetInf_indep fun p _ q _ n => On.indep ((h p).on i).2.1 ((h q).on i).2.1 (d n)]
    gcongr <;> simp [r]
  choose Λ n o row using fun s => exists_threshold univ (d.comp_of_injective (Prod.mk_right_injective s)) fun t => ⟨(h (s, t)).norm, (h (s, t)).lies⟩
  obtain ⟨Λ', n', -, col⟩ := exists_threshold univ (fun s t n => Set.disjoint_iUnion₂_left.2 fun _ _ => Set.disjoint_iUnion₂_right.2 fun _ _ =>
    d fun e => n congr(($e).1)) (S := fun s => ⋃ t ∈ univ, S (s, t)) fun s => ⟨n s, o s⟩
  refine ⟨Λ', n', θ, pos, fun i _ => ?_⟩
  choose M l oM row using fun s => row s _ (fun t => ⟨(h (s, t)).le (i, s), ((h _).on _).1⟩) #(univ : Finset τ)
  obtain ⟨M', l', -, col⟩ := col M (fun s => ⟨l s, oM s⟩) 1
  have big {s t} {Z : L.Sub Unit} (o : On (S (s, t)) Z) : On (⋃ t ∈ univ, S (s, t)) Z := On.mono o (Set.subset_iUnion₂_of_subset t (mem_univ _) le_rfl)
  have oZ (s t : τ) := ((h (s, t)).on (i, s)).2.2
  refine ⟨M', l', _, ?_, excess_tiles_le_card_mul fun s t => one (oZ s t).1 ((h _).excessLeLower _), fun j g =>
    ⟨univ.inf fun s => univ.sup fun t => (h (s, t)).Z' (i, s) (j, t), ?_, ?_⟩⟩
  · simpa [atLeast_one, -card_univ] using (col _ fun s => (On _).atLeast fun t _ => big (oZ s t).1).1 _ fun s =>
      ⟨by simp, (row s _ fun t => (oZ s t).1).1 (fun _ => 0) fun t => ⟨le_rfl, (h _).low _⟩⟩
  · simpa only [atLeast_one, atLeast_card, Nat.cast_one, one_mul] using (col _ fun s => (On _).atLeast fun t _ => big ((oZ s t).2 (j, t))).2 ((1 : ℕ) * θ)
      (by positivity) (fun s => (row s _ fun t => (oZ s t).2 (j, t)).2 θ pos.le (fun t => (h _).up ⟨g, rfl⟩) 1 1 (add_comm ..).le) #(univ : Finset τ) 1 le_rfl
  · refine le_trans (excess_mono₃ le_rfl ?_) (excess_tiles_le_card_mul fun t s => one ((oZ s t).2 (j, t)) ((h _).excessLeUpper ..))
    exact Finset.sup_le fun t m => inf_mono_fun fun s _ => le_sup_of_le m le_rfl

namespace Coords.BezoutWitnessCost
variable [Datum] {K : Lin} [Tensor K] {ι : Type} [Fintype ι] {𝒞 : Coords K} {𝒮 : 𝒞.BezoutWitnessCost ι} {P : Val K} {y : ι → CMPoint}

theorem simple_tiles [Finite N] {c c' : Set Addr} {κ : τ × τ → ℝ} {loss gain : ℝ} {u : N → ι → Addr} {f : τ → ι → Addr}
    (h : ∀ p, 𝒮.Sharp P y c (κ p) 0 0 loss gain (fun i : N × τ => u i.1 + f i.2) fun i j => G i.1 j.1 ∧ (i.2, j.2) = p) (pos : 0 ≤ loss)
    (l : Fintype.card (τ × τ) * loss < gain) (cov : ∀ v ∈ Set.univ.pi fun _ : ι => c', ∃ s, v - f s ∈ Set.univ.pi fun _ => c) :
    𝒮.Simple P y c' (∑ p, κ p) 0 0 u G := fun ε pε => by
  filter_upwards [eventually_all.2 h, eventually_ge_atTop 0, ((Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 l))).const_mul
    (Fintype.card (τ × τ) : ℝ)).eventually_le_const (u := ε) (by simpa)] with t h pt small
  choose T β O car r h using h
  have pβ (p : τ × τ) := (car p).pos
  obtain ⟨θ, k, pθ⟩ := ((eventually_all.2 fun p => ((h p).mono (a' := 0) (b' := 0) (e' := Real.exp (-gain * t) * (Real.exp (loss * t) * β p)) (by simp) (by simp)
    (by gcongr; exact le_mul_of_one_le_left (pβ p).le (Real.one_le_exp (by positivity)))).eventually le_rfl (by have := pβ p; positivity)).and
      self_mem_nhdsWithin).exists
  obtain ⟨S, cS, k⟩ := Site.exists_large (eventually_all.2 fun p => (k p).and (Site.eventually_subset (car p).countable))
  obtain ⟨g, cg, -⟩ := exists_copies (τ × τ) Set.countable_empty cS Set.countable_empty (by simp)
  refine ⟨_, _, fun i => univ.sup fun s => univ.inf fun p => perm (g p) (O p (i, s)), (Carries.prod (F := univ)
    (fun p _ => (car p).copy (g p) (Set.image_mono (k p).2) (cS.image _)) (cg.pairwise.set_pairwise _)).cover le_rfl fun i v m => ?_, ?_⟩
  · obtain ⟨s, m⟩ := cov v m
    exact ⟨(i, s), _, m, by simp, le_sup_of_le (mem_univ s) le_rfl⟩
  refine ((parted_tiles cg.pairwise (fun p => (k p).1.some.copy (g p)) (by simpa using r) pθ).of_le (by simp)).mono (by simp) (by simp) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right small (prod_nonneg fun p _ => (pβ p).le))
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_assoc (Real.exp _), ← Real.exp_add, ← mul_assoc, sum_const, card_univ, nsmul_eq_mul]
  congr 3; simp only [id]; ring

variable (𝒮) in
theorem tiles (F : Finset Addr) (H : Set Addr) {R : (ι → Addr) → Set (ι → Addr) → Prop} (h : ∀ v v' : ι → Addr, (∀ i, v i ∈ F ∧ v' i ∈ F) →
    ∃ (J : Type) (_ : Finite J) (l : J → 𝒞.Letter ι), (∀ j, ∀ w ∈ H, w * (l j).isogeny.1.1 ∈ 𝒞.periods (l j).coord) ∧
      ∃ δ > 0, ∀ η > 0, ∃ Γ : 𝒞.Gauge ι J, Γ.letter = l ∧ Γ.Even y η ∧
        ∀ u s, R u s → ∃ Y, Continuous Y ∧ ∀ u' ∈ s, Γ.result P y Y (u' + v') + δ ≤ Γ.result P y Y (u + v)) :
    ∃ κ, ∃ V ∈ 𝓝 (0 : Addr), 𝒮.Sep P y (↑F + (V + H)) κ R := by
  classical
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt one_pos (Fintype.card ((ι → F) × (ι → F)) : ℝ)
  have each (p : (ι → F) × (ι → F)) : ∃ V ∈ 𝓝 (0 : Addr), ∀ᶠ M in atTop, ∃ κ, ∀ W ⊆ V, ∀ (n : ℕ) (u : Fin n → ι → Addr) (G : Fin n → Fin n → Prop),
      (∀ i, (∃ j, G i j) → ∃ s, R (u i) s ∧ ∀ j, G i j → u j ∈ s) →
        𝒮.Sharp P y (W + H) κ 0 0 (ε * M) M (fun i : Fin n × (ι → F) => u i.1 + fun s => (i.2 s).1) fun i j => G i.1 j.1 ∧ (i.2, j.2) = p := by
    obtain ⟨J, _, l, per, δ, pδ, h⟩ := h _ _ fun i => ⟨(p.1 i).2, (p.2 i).2⟩
    obtain ⟨η, pη, C, -, g, pg, V, nV, sh⟩ := 𝒮.exists_sharp (fun j => (l j).coord) (half_pos pδ) pε
    obtain ⟨Γ, rfl, ev, h⟩ := h _ (half_pos pη)
    refine ⟨{v | ∀ j, v * (Γ.letter j).isogeny.1.1 ∈ V}, eventually_all.2 fun j => (continuous_mul_const _).tendsto' _ _ (zero_mul _) nV,
      (tendsto_id.atTop_div_const pg).eventually ((eventually_gt_atTop 0).and <| eventually_all.2 fun j =>
      (tendsto_id.atTop_mul_const (Real.exp_pos (Γ.letter j).scale)).eventually_ge_atTop 1) |>.mono fun M ⟨pM, lM⟩ => ?_⟩
    obtain ⟨κ, pκ, lκ⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => eventually_ge_atTop (M / g * (Γ.letter j).degree))).exists
    refine ⟨C * κ, fun W sW n u G r => ?_⟩
    convert sh (ev.sampled (half_lt_self pη) (half_lt_self pδ) (N := Fin n × (ι → F)) ?_) le_rfl le_rfl pκ pM (fun j => ⟨rfl, ?_⟩) (fun j => ⟨lM j, lκ j⟩) using 1
    iterate 4 simp [mul_div_cancel₀ _ pg.ne']
    · rintro i ⟨j, g, rfl⟩
      obtain ⟨s, r, m⟩ := r _ ⟨_, g⟩
      obtain ⟨Y, c, h⟩ := h _ _ r
      exact ⟨Y, c, fun k ⟨g, e⟩ => (Prod.ext_iff.1 e).2.symm.subst (motive := fun x : ι → F => Γ.result P y Y (u k.1 + fun s => (x s).1) + δ ≤ _) (h _ (m _ g))⟩
    · rintro _ ⟨v, m, w, k, rfl⟩
      exact ⟨_, sW m j, _, per j w k, (add_mul ..).symm⟩
  choose V nV each using each
  obtain ⟨M, pM, each⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 each)).exists
  choose κ each using each
  refine ⟨_, _, iInter_mem.2 nV, .of_simple fun n u G r => simple_tiles (f := fun (x : ι → F) s => (x s).1)
    (fun p => each p _ (Set.iInter_subset V p) n u G r) (by positivity) (by nlinarith) fun v m => ?_⟩
  choose f mf w mw e using fun i => m i trivial
  exact ⟨fun i => ⟨_, mf i⟩, fun i _ => by simpa only [Pi.sub_apply, ← e i, add_sub_cancel_left] using mw i⟩

end Coords.BezoutWitnessCost
end SteinbergRankThree.Separation
