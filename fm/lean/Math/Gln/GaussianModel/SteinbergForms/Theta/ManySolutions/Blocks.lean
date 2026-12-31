import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.LiouvilleInfinite

noncomputable section
namespace SteinbergForms.Theta.Many
open GaussianFoundations Lin.Sub Maass Filter Topology Finset NumberField Module
open GaussianFoundations.Motives (Qbar)
open Fintype (card)
open Real (exp)
open scoped Matrix

variable {τ : Scale} {ι κ : τ → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {K α γ : Type} [Field K] [NumberField K] [Fintype α] [Fintype γ]
  {L : Lin} [World L] {W : AllFields τ L} [HasAdic W] (j : K →+* Qbar) {R : Chart ι} (full : IsFull W R) {Y : α → L.Sub Unit} {b c ε η θ : ℝ}
include full

theorem sum_mass_le {κ : α → τ → Type} [∀ a i, Fintype (κ a i)] {A : ∀ a i, Matrix (κ a i) (ι i) K} (h : ∀ a, Adic.Admissible (A a)) (p : 0 ≤ b)
    (l : ∀ᶠ i in τ.𝒰, 0 < card (ι i) ∧ ∑ a, (card (κ a i) : ℝ) ≤ b * card (ι i)) : ∑ a, (1 - rk ((ofMatrices W j R A).ker a)) ≤ b := by
  refine le_of_tendsto (tendsto_finsetSum univ fun a _ => (full.tendsto_rk (adm_map j (h a)).low).const_sub 1) (l.mono fun i ⟨z, l⟩ => ?_)
  refine le_trans ((sum_le_sum fun a _ => ?_).trans (sum_div ..).ge) (div_le_of_le_mul₀ (by simp) p l)
  have e := ((A a i).map j).mulVecLin.finrank_range_add_finrank_ker
  have r := ((A a i).map j).rank_le_card_height
  rw [finrank_fintype_fun_eq_card, ← Matrix.rank] at e
  rw [one_sub_div (by positivity)]; gcongr; rify at e r; linarith

variable [∀ i, Fintype (κ i)] [∀ i, Nonempty (κ i)]

theorem le_count_of_cells {A : α → ∀ i, Matrix (κ i) (ι i) K} {k : ℕ} (h : ∀ a, HeightLe (A a) k) (n : ∀ a, Neutral (Y a)) (p : 0 < θ) (pε : 0 ≤ ε) (pη : 0 ≤ η) (pb : 0 ≤ b)
    (hc : c ∈ Set.Icc 0 1) (poly : τ.Poly fun i => card (ι i)) (rows : ∀ᶠ i in τ.𝒰, 0 < card (ι i) ∧ (card α * card (κ i) : ℝ) ≤ b * card (ι i))
    (cells : ∀ σ : K →+* ℂ, ∃ (γ : Type) (_ : Fintype γ) (cl : α → γ) (X : γ → L.Sub Unit), (∀ g, rk (X g) = c) ∧ (∀ a, exc (X (cl a)) (Y a) ≤ η) ∧
      ∀ᶠ i in τ.𝒰, ∃ d : γ → ℕ, ∑ g, (d g : ℝ) ≤ (1 + ε) * card (ι i) ∧ ∀ g, ∃ S : Submodule ℂ (ι i → ℂ), card (ι i) ≤ finrank ℂ S + d g ∧
        ∀ a, cl a = g → ∀ x ∈ S, ∀ r, ‖((A a i).map σ *ᵥ x) r‖ ≤ exp ((-θ - 3) * τ.N i) * ‖x‖) :
    c - ε - b * η - 3 * k / θ ≤ (ofMatrices W j R A).count Y := by
  classical
  refine le_count_of_small j full h n p fun w => ?_
  obtain ⟨γ, _, cl, X, rank, near, cells⟩ := cells w.embedding
  let M (g : γ) (i) : Matrix (α × κ i) (ι i) K := .of fun r u => if cl r.1 = g then A r.1 i r.2 u else 0
  have hM (g) : HeightLe (M g) k := (eventually_all.2 h).mono fun i h r u => by
    simp only [M, Matrix.of_apply]; split; exacts [h .., ⟨isIntegral_zero, house_le_iff.2 fun _ => by simp [Real.exp_nonneg]⟩]
  obtain ⟨f, hf⟩ := (Filter.skolem (α := fun i => (γ → Finset (α × κ i)) × (γ → Matrix (α × κ i) (α × κ i) K)) (P := fun i f =>
      ∑ g, (#(f.1 g) : ℝ) ≤ (1 + ε) * card (ι i) ∧ ∀ g, (∀ r t, w (f.2 g r t) ≤ 1) ∧ ∀ r u, w (M g i r u - ∑ t ∈ f.1 g, f.2 g r t * M g i t u) ≤ exp ((-θ - 2) * τ.N i))).1 <| by
    filter_upwards [cells, (poly.add (.const 1)).le_exp one_pos] with i ⟨d, sum, h⟩ big
    obtain ⟨t, l, l'⟩ := exists_rat_btwn (show card (ι i) * exp ((-θ - 3) * τ.N i) < exp ((-θ - 2) * τ.N i) by
      rw [show (-θ - 2) * τ.N i = 1 * τ.N i + (-θ - 3) * τ.N i by ring, Real.exp_add]; gcongr; push_cast at big; linarith)
    have e : ‖w.embedding t‖ = t := by simpa using (l.le.trans' (by positivity) : (0 : ℝ) ≤ t)
    choose S dim small using h
    choose s u card le using fun g => exists_rows w.embedding (M g i) (Real.exp_pos ((-θ - 3) * τ.N i)) (S g) (dim g) (fun x m r => by
      by_cases e : cl r.1 = g
      · simpa [M, Matrix.mulVec, e] using small g _ e x m r.2
      · simp [M, Matrix.mulVec, e]; positivity) (l.trans_eq e.symm)
    simp only [e, w.norm_embedding_eq] at le
    exact ⟨(s, u), (sum_le_sum fun g _ => Nat.cast_le.2 (card g)).trans sum, fun g => ⟨(le g).1, fun _ _ => ((le g).2 ..).trans l'.le⟩⟩
  let Ψ (g : γ) (i) : Matrix ((f i).1 g) (ι i) K := (M g i).submatrix Subtype.val id
  have hΨ (g) : Adic.Admissible (Ψ g) := (hM g).admissible.submatrix _ _
  have few (g) : τ.Poly fun i => Fintype.card ((f i).1 g) := ((Scale.Poly.const ⌈1 + ε⌉₊).mul poly).mono <| hf.mono fun i h => by
    rw [Fintype.card_coe]; rify; grw [← Nat.le_ceil (1 + ε), ← h.1]; exact single_le_sum (f := fun g => (#((f i).1 g) : ℝ)) (by simp) (mem_univ g)
  choose U hU close using fun a => exists_admissible (fun v i => (.of fun r t => if v = w then (f i).2 (cl a) (a, r) t else 0 : Matrix (κ i) ((f i).1 (cl a)) K))
    (fun v => hf.mono fun i h _ _ => by by_cases e : v = w <;> simp [e, (h.2 _).1]) (-θ - k - 3)
  let B a i := U a i * Ψ (cl a) i
  have hB (a) : Adic.Admissible (B a) := (hU a).mul (hΨ _) (few _)
  refine ⟨B, hB, fun a => ?_, ?_⟩
  · filter_upwards [hf, close a w, hM (cl a), (few (cl a)).le_exp one_pos] with i h close size big r u
    calc _ = w ((M (cl a) i (a, r) u - ∑ t ∈ (f i).1 (cl a), (f i).2 (cl a) (a, r) t * M (cl a) i t u) -
          ∑ t : (f i).1 (cl a), (U a i r t - (f i).2 (cl a) (a, r) t) * M (cl a) i t u) := by
          rw [← sum_coe_sort]; simp only [sub_mul, sum_sub_distrib, sub_sub_sub_cancel_right]; exact congrArg (fun x => w (x - B a i r u)) (ite_eq_left rfl).symm
      _ ≤ exp ((-θ - 2) * τ.N i) + Fintype.card ((f i).1 (cl a)) • (exp ((-θ - k - 3) * τ.N i) * exp (k * τ.N i)) :=
          (w.1.sub_le_add ..).trans <| add_le_add ((h.2 _).2 ..) <| (w.1.sum_le ..).trans <| sum_le_card_nsmul _ _ _ fun t _ =>
            (map_mul w ..).trans_le (mul_le_mul (by simpa using close r t) (house_le_iff.1 (size ..).2 w) (by simp) (by positivity))
      _ ≤ 2 * exp ((-θ - 2) * τ.N i) := by grw [nsmul_eq_mul, big, ← Real.exp_add, ← Real.exp_add]; ring_nf; rfl
      _ ≤ _ := (mul_le_mul_of_nonneg_right (two_le_exp i) (by positivity)).trans_eq (by rw [← Real.exp_add]; ring_nf)
  have m₁ := sum_mass_le j full hB pb (by simpa using rows)
  have m₂ := sum_mass_le j full hΨ (b := 1 + ε) (by positivity) (by filter_upwards [rows, hf] with i a b using ⟨a.1, by simpa using b.1⟩)
  have c₁ := (ofMatrices W j R B).count_comap_le_add (fun a => a) (fun a => a) (fun a => X (cl a)) Y
  have c₂ := (ofMatrices W j R Ψ).count_comap_le_add (fun a => a) (fun a => a) (fun _ => ⊤) X
  have c₃ : (ofMatrices W j R Ψ).count X ≤ (ofMatrices W j R B).count fun a => X (cl a) :=
    Config.count_comap_le (.ofSubspaces W (.id _) R id) (p := fun a i => LinearMap.ker ((Ψ a i).map j).mulVecLin) (q := fun a i => LinearMap.ker ((B a i).map j).mulVecLin)
      fun a => .inr (.inr ⟨cl a, admissibleCommonKer_mono (.of_forall fun i => by simpa only [B, id, Matrix.map_mul, Matrix.mulVecLin_mul] using LinearMap.ker_le_ker_comp ..), le_rfl⟩)
  have top (g) : exc ⊤ (X g) = 1 - c := by simp [excess_of_ge₂ le_top, rank]
  simp only [Config.comap_id, Config.count_top, excess_self₃, zero_add, top, ← sum_mul] at c₁ c₂
  grw [sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (near a) (by simpa using rk_mono (le_top (a := (ofMatrices W j R B).ker a))), ← sum_mul, m₁] at c₁
  nlinarith [hc.1, hc.2]

end SteinbergForms.Theta.Many
