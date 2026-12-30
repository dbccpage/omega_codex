import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Joining.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.SumIntersectionWords
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.BaseCurve.Limit
import Gln.Reciprocity.FontaineMazur.Extension.Defs
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Joining.Transfer
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Joining.Local

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} [IsThick 𝓠] {A : ℝ → G.Sub} {ε a r : ℝ}

open Joining

theorem IsLetter.exists_stands {σ t : ℝ} {y W : ℝ → G.Sub} {s : Set (ℕ ⊕ ℕ)} (h : IsLetter P 𝓠 σ t y s W) (pos : 0 < t)
    (hσ : 0 < σ) : ∃ B : Spot → G.Sub, (∀ i, G.IsSupportedOnFactors s (B i)) ∧
      ∀ᶠ d in atTop, Stands P 𝓠 d (2 * σ) t y W fun i => res P d i (B i) := by
  obtain ⟨A, hA, on, h | rfl⟩ := h
  · exact ⟨_, fun _ => on _, Stands.of_closes hA h pos hσ⟩
  · exact ⟨fun i => A i.u, fun _ => on _, .of_forall fun _ => .right hA pos (by positivity)⟩

variable (P) in
theorem Joining.eventually_steady (B B' : Spot → G.Sub) (c : ℝ) (hε : 0 < ε) : ∀ᶠ d in atTop,
    mean (fun i => relVal (res P d i (B i)) (res P d i (B' i))) <
      mean (fun i => relVal (res P (d + c) i (B i)) (res P (d + c) i (B' i))) + ε := by
  have lim := tendsto_atTop_ciInf (f := fun d => mean fun i => relVal (res P d i (B i)) (res P d i (B' i)))
    (fun d d' le => (hasMean_relVal ..).le (hasMean_relVal ..) (.of_forall fun i => by
      rw [relVal_res, relVal_res]; exact relAt_mono_depth (by gcongr)))
    ⟨0, forall_mem_range.2 fun d => (HasMean.const 0).le (hasMean_relVal ..) (.of_forall fun _ => relVal_nonneg ..)⟩
  exact lim.eventually_lt ((lim.comp (IsRange.tendsto_add atTop c)).add_const ε) (lt_add_of_pos_right _ hε)

theorem Joining.eventually_small (C : ℝ) (hε : 0 < ε) : ∀ᶠ σ in 𝓝[>] (0 : ℝ), 0 < σ ∧ C * σ < ε :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ((tendsto_id.const_mul C).eventually_lt_const (by rwa [mul_zero])))

theorem exists_distributes [G.SplitPlaces] (base : G.HasBaseCurve P) {α : Type} (Φ : Word α) (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ (t : ℝ) (y : ℝ → G.Sub), IsSample P σ t y → ∀ (s : Set (ℕ ⊕ ℕ)) (W : α → ℝ → G.Sub) (X X' : ℝ → G.Sub),
      (∀ k ∈ Φ.letters, IsLetter P 𝓠 σ t y sᶜ (W k)) → IsLetter P 𝓠 σ t y s X → IsLetter P 𝓠 σ t y s X' → ∀ᶠ u in atTop,
        val (Φ.eval (W · u) ⊓ (X u ⊔ X' u)) + val (Φ.eval (W · u) ⊓ (X u ⊓ X' u)) ≤
          val (Φ.eval (W · u) ⊓ X u) + val (Φ.eval (W · u) ⊓ X' u) + ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / 4)
  filter_upwards [eventually_small (1000 * loss Φ) hε] with σ ⟨hσ, small⟩ t y hy s W X X' hW hX hX'
  choose! C on hC using fun k hk => (hW k hk).exists_stands hy.pos hσ
  obtain ⟨B, hB, x⟩ := hX.exists_stands hy.pos hσ
  obtain ⟨B', hB', x'⟩ := hX'.exists_stands hy.pos hσ
  obtain ⟨d, w, x, x', steady⟩ := ((Stands.word base hy hσ (by linarith) Φ hC).and (x.and (x'.and
    (eventually_steady P B B' (log (n + 1)) (by positivity : 0 < ε / 4))))).exists
  have le : 2 * σ ≤ loss Φ * (2 * σ) := le_mul_of_one_le_left (by positivity) (one_le_loss Φ)
  replace x := x.mono hy.pos le
  replace x' := x'.mono hy.pos le
  obtain ⟨sup, inf⟩ := Stands.sup_and_inf base hy hσ (by linarith) x x'
  have w' := w.mono (τ' := 7 * (loss Φ * (2 * σ))) hy.pos (by linarith)
  have h₁ := (Stands.sup_and_inf base hy hσ (by linarith) w' sup).2
  have h₂ := (Stands.sup_and_inf base hy hσ (by linarith) w' inf).2
  have h₃ := (Stands.sup_and_inf base hy hσ (by linarith) w x).2
  have h₄ := (Stands.sup_and_inf base hy hσ (by linarith) w x').2
  set Z := fun i => Φ.eval fun k => res P d i (C k i) with hZ
  have reduced := (((hasMean_val fun i => Z i ⊓ (res P d i (B i) ⊔ res P d i (B' i))).add
      (hasMean_val fun i => Z i ⊓ (res P d i (B i) ⊓ res P d i (B' i)))).add
      (hasMean_relVal (fun i => res P (d + log (n + 1)) i (B i)) fun i => res P _ i (B' i))).le
    ((((hasMean_val fun i => Z i ⊓ res P d i (B i)).add (hasMean_val fun i => Z i ⊓ res P d i (B' i))).add
      (hasMean_relVal (fun i => res P d i (B i)) fun i => res P d i (B' i))).add (.const (1 / (n + 1)))) <| .of_forall fun i => by
    refine distributes_reduce (depth_pos P d i) (depth_pos P _ i) ?_ (hB i) (hB' i) ?_
    · rw [← Nat.cast_smul_eq_nsmul ℝ, depth, depth, smul_smul, neg_add, exp_add, exp_neg (log _), exp_log (by positivity)]
      congr 1
      push_cast
      field_simp
    · exact Φ.eval_induction (p := fun Z : Residue G P d i => G.LatOn sᶜ Z.lat) (Ground.latOn_o.vadd _) Ground.latOn_o
        Ground.LatOn.sup Ground.LatOn.inf fun k hk => (on k hk i).red _
  simp only [hZ] at reduced
  refine (((tendsto_limVal h₁.algebraic).add (tendsto_limVal h₂.algebraic)).eventually_lt
    (((tendsto_limVal h₃.algebraic).add (tendsto_limVal h₄.algebraic)).add_const ε) ?_).mono fun _ => le_of_lt
  linarith [h₁.le, h₂.le, h₃.ge base hy, h₄.ge base hy]

theorem exists_near_given (base : G.HasBaseCurve P) (hA : Algebraic P atTop 𝓠 A)
    (lim : Tendsto (fun u => val (A u)) atTop (𝓝 a)) (hr : 0 < r) :
    ∃ q > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ (t : ℝ) (y : ℝ → G.Sub), IsSample P σ t y → ∀ R : ℕ → ℝ → G.Sub,
      (∀ e, Closes P σ t y (fun u => (G.copy (.inr e : ℕ ⊕ ℕ)).sub (A u)) (R e)) → ∀ᶠ u in atTop,
        q ≤ val (atLeast (fun e => R e u ⊓ G.tensor.right ((G.copy (.inr e : ℕ ⊕ ℕ)).sub (A u))) n ⌈(a - r) * n⌉₊) := by
  obtain ⟨η, hη, le⟩ := exists_pos_mul_lt (lt_min hr one_pos) 3
  obtain ⟨le, one⟩ := lt_min_iff.1 le
  obtain ⟨Q, hQ, fixed⟩ := hA η hη
  obtain ⟨s, hs, share⟩ := IsThick.exists_share Q hQ
  refine ⟨η * s / 2, by positivity, (eventually_gt_atTop 0).mono fun n hn => ?_⟩
  filter_upwards [eventually_small (28 * loss (Word.atLeast .var n ⌈(a - r) * n⌉₊) + 4) (mul_pos hη hs)]
    with σ ⟨hσ, small⟩ t y hy R hR
  have letter (e : ℕ) := (Stands.of_closes (hA.map _) (hR e) hy.pos hσ).mono fun d h =>
    (Stands.sup_and_inf base hy hσ (by linarith) h (.right (hA.map (G.copy (.inr e : ℕ ⊕ ℕ))) hy.pos (by positivity))).2
  obtain ⟨d, w, near⟩ := ((Stands.word base hy hσ (by linarith) (Word.atLeast .var n ⌈(a - r) * n⌉₊) fun e _ => letter e).and
    (eventually_relVal_res_le fixed)).exists
  simp only [Word.eval_atLeast, Word.eval] at w
  refine (tendsto_limVal w.algebraic).eventually_const_le ?_
  have key := le_trans ((hasMean_val _).share_le share hη.le (fun _ => CompleteMetricLattice.val_nonneg _) ?_) (w.ge base hy)
  · linarith
  filter_upwards [near, tendsto_high.eventually (lim.eventually_const_le (sub_lt_self a hη))] with i near large mem
  refine le_val_atLeast (Bundle.Red.val_top.trans G.dim_eq) hn (by linarith) fun e _ => ?_
  replace near := near mem
  rw [relVal_res, ← relAt_map (G.copy (.inr e : ℕ ⊕ ℕ)), ← relVal_res, relVal, val_res, Embedding.val_sub] at near
  linarith

end FontaineMazurTheory.Monodromy
