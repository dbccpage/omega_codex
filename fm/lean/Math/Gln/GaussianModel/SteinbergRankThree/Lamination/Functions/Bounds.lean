import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Restrictions
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.NefWideWeights

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MulOpposite Matrix
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P H κ κ' : Type} [Leaf P] {α : Type*} {𝕜 𝕜' : Coef}
  {R R' : ℕ} {t u : ℝ} {a b : Bop K} {z : P}
  [TopologicalSpace H] [MeasureTheory.MeasureSpace H]

theorem Conjugate.level_eq {y : P} (c : Conjugate 𝕜 y z) : level y = level z :=
  le_antisymm (level_le.2 (c.mem (level_le.1 le_rfl))) (level_le.2 (Conjugate.mem (fun f h => (c f h).symm) (level_le.1 le_rfl)))

theorem isMetric_stair (b : ℕ → ℝ) : IsMetric (stair b : σ → H → P → ℝ≥0) where
  step R := .const fun (i : σ) (z : region P R) => size (b (level z.1)) i
  le R _ := ((Set.finite_Iic R).image b).bddAbove.imp fun _ h => .of_forall fun _ _ m => size_mono (h ⟨_, level_le.2 m, rfl⟩)
  ge R _ := ((Set.finite_Iic R).image b).bddBelow.imp fun _ h => .of_forall fun _ _ m => size_mono (h ⟨_, level_le.2 m, rfl⟩)

namespace Cuts

open Jets

variable {L : Cuts K P H} {Z : Set H} {ρ τ : σ → H → P → ℝ≥0} {s s' : L.Fun}

namespace LeOver

theorem enlarge (h : L.LeOver 𝕜 s ρ) (l : 𝕜 ≤ 𝕜') : L.LeOver 𝕜' s ρ := fun R Z τ m k => (h R Z τ m k).mono (.of_forall fun _ _ m => sec_enlarge m l)

theorem of_regions (h : ∀ R, ∀ ε > 0, ∃ ρ, L.LeOver 𝕜 s ρ ∧ ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, ρ i g z ≤ size ε i * τ i g z) :
    L.LeOver 𝕜 s τ := fun R Z _ m k => In.of_forall_pos fun ε p =>
  let ⟨_, h, l⟩ := h R ε p; h R Z _ m (by filter_upwards [k, l] with i k l g m z r; grw [l g m.2 z r, k g m z r])

theorem mono (h : L.LeOver 𝕜 s ρ) (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, ρ i g z ≤ τ i g z) : L.LeOver 𝕜 s τ :=
  fun R Z _ m k => h R Z _ m (by filter_upwards [k, l R] with i k l g m z r; grw [l g m.2 z r, k g m z r])

theorem zero : L.LeOver 𝕜 (0 : L.Fun) ρ := fun _ _ _ _ _ => by rw [← coe_only, map_zero]; exact Spanned.zero

theorem add (h : L.LeOver 𝕜 s ρ) (k : L.LeOver 𝕜 s' ρ) : L.LeOver 𝕜 (s + s' : L.Fun) ρ := fun R Z τ m l => by
  simp only [coe_add, Pi.add_apply, mul_add]; exact Spanned.add (h R Z τ m l) (k R Z τ m l)

theorem neg (h : L.LeOver 𝕜 s ρ) : L.LeOver 𝕜 (-s : L.Fun) ρ := fun R Z τ m l => by
  simp only [coe_neg, Pi.neg_apply, mul_neg]; exact Spanned.neg (h R Z τ m l)

theorem sub (h : L.LeOver 𝕜 s ρ) (k : L.LeOver 𝕜 s' ρ) : L.LeOver 𝕜 (s - s' : L.Fun) ρ := sub_eq_add_neg s s' ▸ h.add k.neg

theorem sum {F : Finset α} {s : α → L.Fun} (h : ∀ n ∈ F, L.LeOver 𝕜 (s n) ρ) : L.LeOver 𝕜 (∑ n ∈ F, s n : L.Fun) ρ :=
  Finset.sum_induction s (fun s => L.LeOver 𝕜 s ρ) (fun _ _ => add) zero h

theorem isClosed : IsClosed {s : P → Bop K | L.LeOver 𝕜 s ρ} := by
  simp only [LeOver, Set.ofPred_forall]
  iterate 5 refine isClosed_iInter fun _ => ?_
  exact Spanned.isClosed.preimage (f := fun (s : P → Bop K) z => L.cut _ * s z) (by fun_prop)

theorem in_scaled (h : L.LeOver 𝕜 s ρ) (m : MeasurableSet Z) {τ : σ → P → ℝ≥0}
    (l : ∀ᶠ i in σ.𝒰, ∀ g ∈ Z ∩ L.window, ∀ z ∈ region P R, size t i * ρ i g z ≤ τ i z) :
    L.In (fun i => Sec 𝕜 (region P R) fun z => size (-t) i * τ i z) fun z => L.cut Z * s z :=
  h R Z _ m (by simpa only [size_neg, le_inv_mul_iff₀ (size_pos ..)])

theorem smul (h : L.LeOver 𝕜 s ρ) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) : L.LeOver 𝕜 (op a • s : L.Fun) fun i g z => size t i * ρ i g z := fun R Z τ m k => by
  simp only [Jets.smul_apply, ← mul_assoc]; exact (h.in_scaled m k).mul_right l (by simp)

theorem left (h : L.LeOver 𝕜 s ρ) (o : L.Off a) (c : ∀ Z, MeasurableSet Z → Commute (L.cut Z) a) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) :
    L.LeOver 𝕜 (L.left a s) fun i g z => size t i * ρ i g z := fun R Z τ m k => by
  simp only [o.left_apply, (c Z m).left_comm]; exact (h.in_scaled m k).mul_left o l (by simp)

theorem only (h : L.LeOver 𝕜 s ρ) (m : MeasurableSet Z) (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ Z ∩ L.window, ∀ z ∈ region P R, ρ i g z ≤ τ i g z) :
    L.LeOver 𝕜 (L.only Z s) τ := fun R Y τ n k => by
  rw [← coe_only, only_only n m, coe_only]
  exact h R _ _ (n.inter m) (by filter_upwards [k, l R] with i k l g m z r; grw [l g ⟨m.1.2, m.2⟩ z r, k g ⟨m.1.1, m.2⟩ z r])

theorem fine (h : L.LeOver 𝕜 s ρ) (w : IsWeight ρ) (R) : ∀ᶠ Z in L.fine, L.In (fun i => Sec 𝕜 (region P R) (ρ i Z.pt)) (L.only Z.set s) :=
  (fine_weight w R).mono fun Z k => coe_only Z.set s ▸ h R _ _ Z.measurable (.of_forall fun i g m _ r => (k i g m.1 r).le)

variable [OpensMeasurableSpace H]

theorem of_fine (h : ∀ R, ∀ᶠ Z in L.fine, L.In (fun i => Sec 𝕜 (region P R) (ρ i Z.pt)) (L.only Z.set s)) : L.LeOver 𝕜 s ρ :=
  fun R _ _ m k => spanned_of_fine m <| (h R).mono fun Y h l =>
    (coe_only Y.set s ▸ h).mono (k.mono fun _ k => Sec_mono le_rfl (k _ ⟨l Y.mem, Y.subset Y.mem⟩))

theorem of_forall_pos (h : ∀ ε > 0, L.LeOver 𝕜 s fun i g z => size ε i * ρ i g z) : L.LeOver 𝕜 s ρ := of_regions fun _ ε p => ⟨_, h ε p, by simp⟩

theorem of_cover {F : Finset α} {Z : α → Set H} (m : ∀ n ∈ F, MeasurableSet (Z n)) (c : ∀ g ∈ L.window, ∃ n ∈ F, g ∈ Z n)
    (h : ∀ n ∈ F, L.LeOver 𝕜 (L.only (Z n) s) ρ) : L.LeOver 𝕜 s ρ := fun R _ τ n k => spanned_of_fine n <| by
  filter_upwards [F.eventually_all.2 fun n k => fine_inter (m n k)] with Y e l
  obtain ⟨n, a, b⟩ := c _ (Y.subset Y.mem)
  have := h n a R _ τ Y.measurable (k.mono fun _ k g m => k g ⟨l m.1, m.2⟩)
  rwa [← coe_only, only_only Y.measurable (m n a), e n a, ite_eq_left b, coe_only] at this

theorem descend (h : L.LeOver 𝕜' s ρ) (w : IsWeight ρ) (k : ∀ R g, ∀ᶠ i in σ.𝒰, ∀ y, ∀ z ∈ region P R, Conjugate 𝕜 y z → ρ i g y ≤ ρ i g z) : L.LeOver 𝕜 s ρ :=
  of_fine fun R => (h.fine w R).mono fun _ h => h.descend (k R _)

protected theorem stair {b : ℕ → ℝ} (h : L.LeOver 𝕜' s (stair b)) : L.LeOver 𝕜 s (stair b) :=
  h.descend (isMetric_stair b).toIsWeight fun _ _ => .of_forall fun _ y z _ c => by
    rw [stair, stair, c.level_eq]

end LeOver

namespace Le

theorem eventually (h : L.Le s ρ) : ∀ᶠ 𝕜 in atTop, L.LeOver 𝕜 s ρ := let ⟨𝕜, h⟩ := h.out; (eventually_ge_atTop 𝕜).mono fun _ => h.enlarge

theorem mono (h : L.Le s ρ) (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, ρ i g z ≤ τ i g z) : L.Le s τ :=
  ⟨h.1, h.2.imp fun _ h => h.mono l⟩

theorem mono' (h : L.Le s ρ) (l : ∀ R, ∀ ε > 0, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, ρ i g z ≤ size ε i * τ i g z) : L.Le s τ :=
  ⟨h.1, h.2.imp fun _ h => .of_regions fun R ε p => ⟨ρ, h, l R ε p⟩⟩

theorem trans (h : L.Le s ρ) (l : ρ ≤ τ) : L.Le s τ := h.mono fun _ => .of_forall fun i g _ z _ => l i g z
theorem zero : L.Le 0 ρ := ⟨map_zero _, ⊥, .zero⟩

theorem add (h : L.Le s ρ) (k : L.Le s' ρ) : L.Le (s + s') ρ :=
  ⟨by rw [map_add, h.1, k.1], (h.eventually.and k.eventually).exists.imp fun _ h => h.1.add h.2⟩

theorem neg (h : L.Le s ρ) : L.Le (-s) ρ := ⟨by rw [map_neg, h.1], h.2.imp fun _ => .neg⟩
theorem sub (h : L.Le s ρ) (k : L.Le s' ρ) : L.Le (s - s') ρ := sub_eq_add_neg s s' ▸ h.add k.neg

theorem sum {F : Finset α} {s : α → L.Fun} (h : ∀ n ∈ F, L.Le (s n) ρ) : L.Le (∑ n ∈ F, s n) ρ :=
  Finset.sum_induction s (L.Le · ρ) (fun _ _ => add) zero h

theorem smul (h : L.Le s ρ) (l : ‖a‖ ≤ (ℓ : ℝ) ^ t) : L.Le (op a • s) fun i g z => size t i * ρ i g z :=
  ⟨by rw [map_smul, h.1], h.2.imp fun _ h => h.smul l⟩

theorem smul_int (h : L.Le s ρ) (l : ‖a‖ ≤ 1) : L.Le (op a • s) ρ := by simpa using h.smul (a := a) (t := 0) (by simpa)

theorem only (h : L.Le s ρ) (m : MeasurableSet Z) (l : ∀ R, ∀ᶠ i in σ.𝒰, ∀ g ∈ Z ∩ L.window, ∀ z ∈ region P R, ρ i g z ≤ τ i g z) :
    L.Le (L.only Z s) τ := ⟨by simp [only_only .univ m], h.2.imp fun _ h => h.only m l⟩

theorem bdd (h : L.Le s ρ) (l : ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ z ∈ region P R, ρ i g z ≤ size t i) : L.Bdd R t s := by
  obtain ⟨e, _, h⟩ := h
  rw [← e, coe_only]; exact (h R _ _ .univ (by simpa)).bdd

theorem eq_zero (h : L.Le s 0) : s = 0 := Fun.ext fun _ => apply_eq_zero_of_bdd (level_le.1 le_rfl) fun _ => h.bdd (by simp)

end Le

theorem le_dilate : L.Le (op (dilate K t) • s) (fun i g z => size t i * ρ i g z) ↔ L.Le s ρ :=
  ⟨fun h => by simpa [smul_smul, ← op_mul, ← dilate_add, size_neg] using h.smul (norm_dilate (-t)).le, fun h => h.smul (norm_dilate t).le⟩

theorem mem_span_le : s ∈ Submodule.span (Bop K)ᵐᵒᵖ {s | L.Le s ρ} ↔ ∃ t, L.Le s fun i g z => size t i * ρ i g z := by
  refine ⟨fun h => ?_, fun ⟨t, h⟩ => ?_⟩
  · induction h using Submodule.span_induction with
    | mem s h => exact ⟨0, by simpa⟩
    | zero => exact ⟨0, .zero⟩
    | add _ _ _ _ h k =>
      obtain ⟨⟨t, h⟩, u, k⟩ := And.intro h k
      exact ⟨t ⊔ u, .add (h.trans fun _ _ _ => by dsimp only; gcongr; simp) (k.trans fun _ _ _ => by dsimp only; gcongr; simp)⟩
    | smul a _ _ h =>
      obtain ⟨⟨t, h⟩, u, l⟩ := And.intro h (exists_norm_le_rpow a.unop)
      exact ⟨u + t, by simpa [size_add, mul_assoc] using h.smul l⟩
  · have : L.Le (op (dilate K (-t)) • s) ρ := by simpa [size_neg] using h.smul (norm_dilate (-t)).le
    simpa [smul_smul, ← op_mul, ← dilate_add] using (Submodule.span (Bop K)ᵐᵒᵖ {s | L.Le s ρ}).smul_mem (op (dilate K t)) (Submodule.subset_span this)

theorem eq_zero_of_le (w : IsWeight ρ) (h : ∀ t, L.Le s fun i g z => size t i * ρ i g z) : s = 0 := Fun.ext fun z =>
  let ⟨u, l⟩ := (w.eventually_le (level z) L.bounded).exists
  apply_eq_zero_of_bdd (level_le.1 le_rfl) fun t => (h (t - u)).bdd (l.mono fun i l g m z r => by grw [l g (subset_closure m) z r, ← size_add, sub_add_cancel])

variable [OpensMeasurableSpace H]

theorem Le.of_cover {F : Finset α} {Z : α → Set H} (e : L.only .univ s = s) (m : ∀ n ∈ F, MeasurableSet (Z n)) (c : ∀ g ∈ L.window, ∃ n ∈ F, g ∈ Z n)
    (h : ∀ n ∈ F, L.Le (L.only (Z n) s) ρ) : L.Le s ρ := ⟨e, (F.eventually_all.2 fun n m => (h n m).eventually).exists.imp fun _ => .of_cover m c⟩

theorem leOver_stair {b : ℕ → ℝ} (h : ∀ R, L.Bdd (R + 1) (b R) s) : L.LeOver 𝕜 s (stair b) := .of_fine fun R => .of_forall fun Z => by
  obtain ⟨_, p, k, l⟩ := s.exists_pairing
  rw [coe_only]; refine (k.isIn ?_).left (L.off_cut _) (L.norm_cut _)
  filter_upwards [(Set.finite_Iic R).eventually_all.2 fun R _ => l R _ (h R)] with x h
  exact ⟨(h R (by simp)).1.mono bot_le, fun z m => (h _ (level_le.2 m)).2 z (level_le.1 le_rfl)⟩

theorem exists_le (e : L.only .univ s = s) : ∃ b, L.Le s (stair b) := by
  choose b h using fun R => s.exists_bdd (R + 1)
  exact ⟨b, e, ⊥, leOver_stair h⟩

theorem Le.leOver (h : L.Le s fun i g z => size t i * ρ i g z) (w : IsWeight ρ) (n : ∀ R g, ∀ᶠ i in σ.𝒰, NefOn 𝕜 (region P R) (ρ i g)) :
    L.LeOver 𝕜 s fun i g z => size t i * ρ i g z :=
  let ⟨_, h⟩ := h.out; h.descend ((IsMetric.size t).toIsWeight.mul w) fun R g => (n R g).mono fun _ n _ _ m c => by rw [c.eq m n]

variable (L) in
theorem exists_field (h : IsNef ρ) : ∃ 𝕜, ∀ s t, L.Le s (fun i g z => size t i * ρ i g z) → L.LeOver 𝕜 s fun i g z => size t i * ρ i g z :=
  h.out.imp fun _ k _ _ l => l.leOver h.toIsWeight fun R g => let ⟨_, a, b⟩ := k R g; b.mono fun _ ⟨_, m, e⟩ => (NefOn.of_closure a m).congr e.symm

end Cuts

end SteinbergRankThree.Lam
