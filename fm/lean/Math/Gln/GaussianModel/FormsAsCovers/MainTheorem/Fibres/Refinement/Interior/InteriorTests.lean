import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Interior.QuotientRounding

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open CategoryTheory GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Filter Topology Products Products.Rough Finset
open Grand.Limit (Divisors IsConvex)
open Transport (Dom IsAmple cost cost_twist_constant_pos)
open Language.Thick (coh)
open Prime.Split (len_sq rank_sq)
open scoped NNReal

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {K : Type} [OpField K] [Algebra ℚ K]
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U : GradedSubmodules M} {o v : Deg H}

open Strong (thicks HasNorm)

omit [NeZero d] [Algebra ℚ K] in
theorem exists_twist_hom_isoError_eq (pos : 0 ≤ v.1) : ∃ f : (Prime.Split.sq ⊤ U).twist o ⟶ (Prime.Split.sq ⊤ U).twist (o + v), ∀ a, isoError (f.app a) = Prime.Split.loss U (a + o) (a + (o + v)) := by
  have mem (a) : Y.all.of v 1 ∈ Y.all.deg H (a + (o + v) - (a + o)) := by simpa using Tests.Filtration.of_mem (F := Y.all) v 1
  refine ⟨GrMod.homMk (fun a => (Prime.Split.sq ⊤ U).act (a + o) (a + (o + v)) (Y.all.of v 1)) fun a b s m => ?_, fun a => (isoError_eq _).trans ?_⟩
  · exact ((Prime.Split.sq ⊤ U).act_comp' (mem b) ..).trans ((congrArg _ (Subring.mem_center_iff.1 (Y.all.cen v 1).2 s).symm).trans ((Prime.Split.sq ⊤ U).act_comp (mem a) ..).symm)
  refine congrArg₂ (· - 2 * ·) (congrArg₂ _ len_sq len_sq) ((rank_sq (mem a)).trans ?_)
  rw [Prime.Split.bar, Prime.Split.equation, show a + (o + v) - (a + o) = v by abel]; exact congrArg (ex · _) (Submodule.map_top _)

def IsSmooth (U : GradedSubmodules M) (l : Deg H) (Γ : Set (Deg H)) (η : ℝ) : Prop :=
  ∃ 𝔸, Transport.Same (Y.all.axes H) 𝔸 ∧ 𝔸.h = l ∧ ∀ a ∈ Γ, Robustness.Ranks.koszulHomologyLength₃ 𝔸 (Prime.Split.sq ⊤ U) a ≤ η

structure Splits (U J N : GradedSubmodules M) (l w o v z : Deg H) (k : ℕ) (η : ℝ) : Prop where
  le : U ≤ J ∧ U ≤ N
  parted : ∀ n ∈ Icc 1 k, Prime.Split.row (J ⊔ N) (n • l + o) ≤ η ∧ ex ((J ⊓ N).1 (n • l + o)) (U.1 _) ≤ η
  steady : ∀ n ∈ Icc 1 k, Prime.Split.loss J (n • l + o) (n • l + (o + v)) ≤ η
  interior : IsSmooth J (l + w) {c | ∃ i j : ℕ, i + j ∈ Icc 1 k ∧ i • l + j • (l + w) + (o + v) = c} η
  rest : IsSmooth N l {c | ∃ n ∈ Icc 1 k, n • l + o = c} η
  kill : ∃ e g σ s y δ ρ x, (IsConvex e.1 ∧ IsConvex (l - 2 • e).1 ∧ σ ∈ Y.all.deg H e ∧ Y.all.of g s * Y.all.of z 1 = y * σ) ∧
    (∀ n ∈ Icc 1 k, RamanujanBound.rank ((Prime.Split.sq ⊤ N).act (n • l + o) (n • l + e + o) σ) ≤ η) ∧
    (0 ≤ δ ∧ δ ≤ 1 ∧ Dom (Y.all.rich H) (δ • l) g) ∧ Misses N l o k g s δ ρ x ∧ x + δ * ρ ≤ η

variable (X) in
set_option maxHeartbeats 1600000 in
theorem exists_parts : ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ {H : (convex P).Convex} {𝒯 D} {b z u : Deg H} {a r ν μ ε}, HasNorm X 𝒯 D ∅ b a → HasNorm X 𝒯 0 {z.1} b 0 → Strong.Grows 𝒯 → X.IsBig H.1 → 0 ≤ a →
    IsConvex b.1 → 0 ≤ b.1 → IsConvex z.1 → 0 ≤ z.1 → 0 ≤ u.1 → X.Negligible b u → (0 : ℝ) < r → Tendsto ν (𝓝[>] 0) (𝓝 0) → (∀ δ, δ ≤ ν δ) → 0 ≤ μ → 0 < ε → ∀ᶠ L : ℝ in atTop,
    ∀ {Y : X.Over} {K : Type} [OpField K] [Algebra ℚ K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {U J N : GradedSubmodules M} {l w o v : Deg H} {m η n},
      IsConvex (l - r • (Tests.Space.polar H + L • b)).1 → IsConvex (l.1 - D) → (∀ j ≤ k, IsConvex (l - j • (z - u)).1) → IsAmple (Y.all.rich H) l → IsConvex w.1 → 0 ≤ v.1 →
      (∀ c ∈ [o, o + v], IsConvex c.1 ∧ IsConvex (n • l - c).1) → 0 ≤ m → (∀ h ∈ [l, l + w], HasModulus h (μ * m) ν M (k + n)) → Splits U J N l w o v z k η →
      ∃ G E : (Y.all.axes H).Mod Kᵐᵒᵖ,
        (Summit.Generic.IsNear (thicks Y H) l (Summit.Generic.reach d) ((Prime.Split.sq ⊤ U).twist o) G (C * η) ∧ (thicks Y H).Under l (ν · * (C * (μ * m))) G) ∧
        (Summit.Generic.IsNear (thicks Y H) (l + w) (Summit.Generic.reach d) ((Prime.Split.sq ⊤ J).twist (o + v)) E (C * η) ∧ (thicks Y H).Under (l + w) (ν · * (C * (μ * m))) E) ∧
        ∀ τ ∈ 𝒯 l, |τ G.obj.chi - τ E.obj.chi| ≤ a * C * η + ε * m := by
  obtain ⟨A, sect⟩ := Strong.exists_section X
  obtain ⟨k, sect, long, k0⟩ := (sect.and ((eventually_ge_atTop (Summit.Generic.reach d)).and (eventually_gt_atTop 0))).exists
  obtain ⟨B, round, B0⟩ := ((eventually_rounding_loss_le d k).and (eventually_gt_atTop 0)).exists
  obtain ⟨C, C0, l₁, l₂, l₃⟩ := ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop (2 * B + 4 : ℝ)).and ((eventually_ge_atTop (2 * (smallUnitLossConstantCost d * B))).and (eventually_ge_atTop (A * B))))).exists
  have : 0 ≤ smallUnitLossConstantCost d := by have := cost_twist_constant_pos d d; have := cost_twist_constant_pos d 1; unfold smallUnitLossConstantCost; positivity
  refine ⟨k + B, C, C0, fun {H 𝒯 D b z u a r ν μ ε} norm zero grows big a0 cb b0 cz z0 u0 small r0 lim le μ0 pos => ?_⟩
  have mod (x : ℝ) : Tendsto (ν · * x) (𝓝[>] 0) (𝓝 0) := by simpa using lim.mul_const x
  filter_upwards [sect norm zero grows big a0 cb b0 cz z0 u0 small r0 (mod (smallUnitLossConstantCost d * (B * μ))) pos]
  rintro L sect Y K _ _ M _ U J N l w o v m η n deep above poles am cw v0 rows m0 thin
    ⟨⟨UJ, UN⟩, parted, steady, ⟨𝔸, _, h₁, f₁⟩, ⟨𝔹, _, h₂, f₂⟩, e, g, σ, s, y, δ, ρ, x, ⟨ce, half, mem, eq⟩, kill, ⟨δ0, δ1, dom⟩, miss, sum⟩
  have η0 := (ex_nonneg ..).trans (parted 1 (mem_Icc.2 (by omega))).2; have nef := am.nef; have nw : w ∈ (Y.all.rich H).nef := cw
  have less {h} (p : h ∈ (Y.all.rich H).nef) (o : h ∈ [l, l + w]) : HasModulus h (μ * m) ν M (B + n) := fun c lo hi =>
    thin h o c lo (Lat.conv (Divisors.add_mem hi (nsmul_mem p k)) (by ext; simp; ring))
  obtain ⟨⟨c₁, t₁⟩, c₂, t₂⟩ := And.intro (rows o (by simp)) (rows (o + v) (by simp))
  obtain ⟨E, rE, sE, -⟩ := round J 𝔸 (W := {c | ∃ i j : ℕ, i + j ∈ Icc 1 k ∧ i • l + j • (l + w) = c}) h₁ (am.add nw) c₂
    (Lat.conv (Divisors.add_mem t₂ (nsmul_mem nw n)) (by ext; simp; ring)) (less (add_mem nef nw) (by simp)) le
    (by rintro _ ⟨i, j, m, rfl⟩; exact ⟨add_mem (nsmul_mem nef i) (nsmul_mem (add_mem nef nw) j),
      Lat.conv (Divisors.add_mem (Robustness.Ranks.nef_sub (add_mem nef nw) (mem_Icc.1 m).2) (nsmul_mem nw i)) (by ext; simp; ring)⟩)
    (by rintro _ (rfl | ⟨i, j, m, rfl⟩) t le
        exacts [f₁ _ ⟨0, t + 1, mem_Icc.2 (by omega), by ext; simp; ring⟩, f₁ _ ⟨i, j + t, by rw [mem_Icc] at m ⊢; omega, by ext; simp; ring⟩])
  obtain ⟨F, rF, sF, loss⟩ := round N 𝔹 (W := {c | ∃ i ∈ Icc 1 k, i • l = c}) h₂ am c₁ t₁ (less nef (by simp)) le
    (by rintro _ ⟨i, m, rfl⟩; exact ⟨nsmul_mem nef i, Robustness.Ranks.nef_sub nef (mem_Icc.1 m).2⟩)
    (by rintro _ (rfl | ⟨i, m, rfl⟩) t le
        exacts [f₂ _ ⟨t + 1, mem_Icc.2 (by omega), by rw [succ_nsmul']⟩, f₂ _ ⟨i + t, by rw [mem_Icc] at m ⊢; omega, by rw [add_smul]⟩])
  have self {h : Deg H} : h - h ∈ (Y.all.rich H).nef := (sub_self h).symm ▸ zero_mem _
  have uE := sE.under le nef (by rwa [add_sub_cancel_left]); have uE' := sE.under le (add_mem nef nw) self; have uF := sF.under le nef self
  have short {n} (m : n ∈ Icc 1 (Summit.Generic.reach d)) := Icc_subset_Icc_right long m
  have more {n} (m : n ∈ Icc 1 k) := Icc_subset_Icc_right (k.le_add_right B) m
  have weak {h V x y} {Q : (Y.all.axes H).Mod Kᵐᵒᵖ} (n : Summit.Generic.IsNear (thicks Y H) h (Summit.Generic.reach d) V Q x) (l : x ≤ y) : Summit.Generic.IsNear (thicks Y H) h (Summit.Generic.reach d) V Q y :=
    ⟨n.1, n.2.mono l, (n.3 · · |>.trans l)⟩
  obtain ⟨f, err⟩ := exists_twist_hom_isoError_eq (U := J) (o := o) v0
  have first : Rounds {c | ∃ i ∈ Icc 1 k, i • l = c} ((Prime.Split.sq ⊤ J).twist o) E (η + B * η) :=
    ⟨(rE.1.mono (W' := {c | ∃ i ∈ Icc 1 k, i • l = c}) (by rintro _ ⟨i, m, e⟩; exact ⟨i, 0, m, by rw [e, zero_smul, add_zero]⟩) le_rfl).comp f fun _ ⟨i, m, e⟩ => (err _).trans_le (e ▸ steady i (more m)),
      fun _ ⟨i, m, e⟩ => le_add_of_nonneg_of_le η0 (rE.2 _ ⟨i, 0, m, by rw [e, zero_smul, add_zero]⟩)⟩
  refine ⟨E ⊞ F, E, ⟨weak (Strong.isNear_parts UJ UN (fun n m => parted n (more (short m))) (first.isNear (fun n m => ⟨n, short m, rfl⟩) uE (mod _))
    (weak (rF.isNear (fun n m => ⟨n, short m, rfl⟩) uF (mod _)) (le_add_of_nonneg_left η0))) (by grw [← l₁]; linarith only), fun θ o => ?_⟩,
      ⟨weak (rE.isNear (fun n m => ⟨0, n, by simpa using short m, by rw [zero_smul, zero_add]⟩) uE' (mod _)) (by grw [← l₁, ← sub_nonneg]; ring_nf; positivity), fun θ o => ?_⟩, fun τ o => ?_⟩
  · have := o.1.trans (le θ)
    exact (uE.of_le uF (fun _ s => s.1.le_add (.biprod E F)) θ o).trans (by dsimp only [Pi.add_apply]; grw [← l₂]; linarith only)
  · have := o.1.trans (le θ)
    exact (uE' θ o).trans (by dsimp only; grw [← l₂, ← sub_nonneg]; ring_nf; positivity)
  have one : η ≤ B * η := le_mul_of_one_le_left η0 (Nat.one_le_cast.2 B0)
  rw [show (E ⊞ F).obj.chi = E.obj.chi + F.obj.chi from funext fun g => (GenericFibreTheory.Test.additive_chi g).biprod E F, map_add, add_sub_cancel_left]
  grw [sect deep above (poles k (by omega)) ce half (one_smul ℝ l ▸ dom.of_le nef δ1) mem eq m0 (fun θ o => (uF θ ⟨o.1.le, o.2⟩).trans_eq (by ring))
    (rF.isNear (fun n m => ⟨n, m, rfl⟩) uF (mod _)) (fun n m => (kill n (more m)).trans one)
    ((loss δ0 δ1 dom fun n m => miss n (Icc_subset_Icc_right (by omega) m)).trans (by gcongr)) τ o, ← l₃]
  linarith only

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
