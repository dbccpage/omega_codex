import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.TwoHeights

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois Maass FormsAsCovers.Powers RankTwoForms.Slopes Filter Topology
open Grand (Arith)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {F : CoverField L} [IsCover F] {x c δ e η θ Λ : ℝ} {A B Y Z : Ω.Sub Unit} {R : Set Site}
  {k : SubField Ω}

theorem excess_sup_sup_of_indep (i : Indep Y A) (j : Indep Z A) : exc (Y ⊔ A) (Z ⊔ A) = exc Y Z * (1 - rk A) := by simpa only [pow_unit] using excess_sup_pow₂ i j

theorem exists_meet {T : Type} (B : T → Ω.Sub Unit) {p : ℕ → Ω.Sub Unit → Prop} (top : p 0 ⊤) (step : ∀ j N t, p j N → p (j + 1) (N ⊓ B t)) (pos : 0 < θ) :
    ∃ j N, p j N ∧ j * θ ≤ exc ⊤ N ∧ ∀ t, exc N (B t) ≤ θ := by
  by_contra! h
  have all (j : ℕ) : ∃ N, p j N ∧ j * θ ≤ exc ⊤ N := by
    induction j with
    | zero => exact ⟨⊤, top, by simp⟩
    | succ j ih =>
      obtain ⟨N, a, b⟩ := ih
      obtain ⟨t, l⟩ := h j N a b
      exact ⟨_, step j N t a, by rw [excess_top_unit] at b ⊢; rw [excess_eq_rank_sub_rank_inf₂] at l; push_cast; linarith⟩
  obtain ⟨j, l⟩ := exists_nat_gt (1 / θ)
  obtain ⟨N, -, b⟩ := all j
  rw [excess_top_unit] at b
  linarith [(div_lt_iff₀ pos).1 l, rk_nonneg N]

namespace Curve

variable (C : Curve Ω F)

theorem eventually_one_sub_mul_le_rawHull (x0 : 0 < x) (p : 0 < δ) : ∀ᶠ P in C.frames.pad x, (1 - δ) * (x * P.κ * P.r) ≤ rawHull C.k (x * P.κ) ⊤ P.A :=
  ((C.frames.tendstoCostBot₂ x0 le_rfl).eventually_const_le (sub_lt_self x (mul_pos p x0))).mono fun P h => by
    rw [Pad.cost, le_div_iff₀ (mul_pos P.κ_pos P.r_pos), pow_unit, bot_sup_eq] at h; linarith

theorem eventually_sections (x0 : 0 < x) (c0 : 0 ≤ c) (h : C.frames.tilt (c * x) x Y < δ * x) :
    ∀ᶠ P in C.frames.pad x, ∃ S, C.k S ∧ exc ⊤ S + (1 + c) * (x * P.κ) * exc S (Y ⊔ P.A) ≤ (1 - rk Y + δ) * (x * P.κ * P.r) :=
  ((C.frames.cost_tendsto_corank_add_tilt (mul_nonneg c0 x0.le) x0 Y).eventually_le_const (add_lt_add_right h _)).mono fun P h => by
    obtain ⟨S, s, e⟩ := P.exists_sections C.k (Λ := x + c * x) (by positivity) Y
    have := P.κ_pos; have := P.r_pos
    rw [pow_unit, ← sub_eq_iff_eq_add, eq_div_iff P.κ_pos.ne'] at e
    rw [Nat.card_unique, Nat.cast_one] at h
    exact ⟨S, s, by linear_combination P.κ * P.r * h + e.symm⟩

theorem rawHull_le (h : IsLeg k C.a) (l : k ≤ C.k) (s : (k ⊔ C.a.range) A) (z : 0 ≤ Λ) (H : ∀ t, exc A (C.flow t B) ≤ e) :
    rawHull k Λ ⊤ B ≤ exc ⊤ A + Λ * e := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt p (1 + Λ)
  obtain ⟨T, c, a, b⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  obtain ⟨n, P, Γ, -, o, const, d⟩ := h.exists_mix c s δ0
  have same t : h.flow t A = C.flow t A := (h.flow t).ext_sup ((C.flow t).toPartialFieldEmb _) (fun _ x => (h.flow_const t x).trans (C.flow_const t (l x)).symm)
    (fun _ x => by obtain ⟨A, rfl⟩ := C.a.range_apply.1 x; simp) s
  simp only [same] at d
  have off (i : Fin n) := o.off_compl ((C.flow (3 * i)).on a)
  have r := P.rk_mix_eq off fun _ => Emb.rk_eq ..
  have meet := (P.le_mean (c := rk A - e) (f := fun i => rk (C.flow (3 * i) A ⊓ B)) fun i _ => by
    have back : C.flow (-(3 * i)) (C.flow (3 * i) A) = A :=
      (C.isLeg.flow_flow _ _ (C.mem A)).trans (by rw [neg_add_cancel]; exact C.isLeg.flow_zero (C.mem A))
    rw [← (C.flow (-(3 * i))).rk_eq (_ ⊓ B), Hom.map_inf, back]
    linarith [H (-(3 * i)), excess_eq_rank_sub_rank_inf₂ A (C.flow (-(3 * i)) B)]).trans (P.rk_mix_inf off (o.off_compl b)).ge
  generalize (P.mix fun i => C.flow (3 * i) A) = M at d r meet
  have one := (abs_le.1 (abs_rk_sub_le Γ M)).1
  have two := (excess_triangle₄ Γ M B).trans (add_le_add (excess_le_dist₂ ..) (excess_eq_rank_sub_rank_inf₂ ..).le)
  refine (Maass.rawHull_le z const).trans ?_
  simp only [excess_top_unit]
  linear_combination one + r.symm + Λ * (two + r + meet) + (1 + Λ) * d.le + tiny

end Curve

structure Fits (k : SubField Ω) (K : Ω.Sub Unit) (n ε : ℝ) (Y : Ω.Sub Unit) : Prop where
  pos : 0 < n
  lt : rk K < 1
  indep : Indep Y K
  fair : (1 - ε) * (n * (1 - rk K)) ≤ rawHull k n ⊤ K
  few : rawHull k (2 * n) ⊤ (Y ⊔ K) ≤ (1 + ε) * (1 - rk Y) * (n * (1 - rk K))

theorem Surface.exists_fits (S : Surface Ω F) (x0 : 0 < x) (η0 : 0 < η) (η1 : η ≤ 1 / 16) (l : rk Y < 1)
    (small : ∀ b, (S.curve b).frames.tilt x x Y ≤ η ^ 2 * (1 - rk Y) * x) (c : R.Countable) :
    ∃ K n, On Rᶜ (S.σ K) ∧ (sys ⊤ K ∈ legProductSystems F ∧ Sized F (sys ⊤ K) (8 * x)) ∧ Fits S.k (S.σ K) n (16 * η) Y := by
  let C := S.curve true; let D := S.curve false
  obtain ⟨ρ, cork⟩ : ∃ ρ, 1 - rk Y = ρ := ⟨_, rfl⟩
  have ρ0 : 0 < ρ := by linarith
  have ρ1 : ρ ≤ 1 := by linarith [rk_nonneg Y]
  rw [cork] at small
  have h₁ : C.frames.tilt x x Y ≤ _ := small true; have h₂ : D.frames.tilt x x Y ≤ _ := small false
  obtain ⟨Z, le⟩ := D.frames.exists_le x0.le x0 Y
  have p := exc_nonneg Z Y; have q := exc_nonneg Y Z
  have near : exc Z Y + exc Y Z ≤ η ^ 2 * ρ := le_of_mul_le_mul_left (by linarith [le x0.le x0, (D.frames.gauge x0.le x0).nonneg Z]) x0
  have rank := (abs_le.1 ((abs_rk_sub_le Z Y).trans ((dist_eq_excess_add_excess ..).trans_le near))).1
  replace le : D.frames.HeightLe₂ Z (η ^ 2 * ρ * x) := fun _ _ a b => by linear_combination le a b + h₂ + x * (p + q)
  obtain ⟨T, t, sub, oY, oZ⟩ := Site.exists_large ((Site.eventually_subset c).and ((eventually_on Y).and (eventually_on Z)))
  obtain ⟨P, A, ⟨oP, fair, Γ, const, few⟩, eqP, sizeP, A', stockP, sysP⟩ := S.exists_pad true x0 <| (C.frames.off x t).and <|
    (C.eventually_one_sub_mul_le_rawHull (δ := η ^ 2 * ρ) x0 (by positivity)).and <| C.eventually_sections (Y := Z) (δ := 3 * (η ^ 2 * ρ)) x0 zero_le_one <| by
      have : 0 < η ^ 2 * ρ * x := by positivity
      rw [one_mul]; linear_combination (C.frames.gauge x0.le x0).le_add Y Z + h₁ + x * near + this
  have n0 := mul_pos x0 P.κ_pos; have r0 := P.r_pos
  generalize x * P.κ = n at n0 fair few
  have iP := On.indep_compl oZ oP
  have miss : exc Γ (Z ⊔ P.A) ≤ 4 * (η ^ 2 * ρ) * P.r := by
    have a := excess_sup_sup_of_indep iP (On.indep_compl (Class.bot _) oP)
    rw [bot_sup_eq, excess_eq_rank_sub_rank_inf₂ Z, inf_bot_eq, rk_bot, ← Pad.r] at a
    exact le_of_mul_le_mul_left (by linear_combination few + fair.trans (rawHull_le n0.le const) + n * (excess_triangle₄ Γ (Z ⊔ P.A) P.A + a)) n0
  have large : exc ⊤ Γ ≤ (1 + 4 * η ^ 2) * ρ * (n * P.r) := by
    linear_combination few + n * P.r * (rank + cork) + 2 * n * exc_nonneg Γ (Z ⊔ P.A)
  obtain ⟨U, u, more, oP'⟩ := Site.exists_large ((Site.eventually_subset t).and (eventually_on P.A))
  have oB t : On U (C.flow t (Z ⊔ P.A)) := (C.flow t).on (Class.sup _ (On.mono oZ more) oP')
  obtain ⟨j, N, ⟨oN, low, lost⟩, count, inside⟩ := exists_meet (C.flow · (Z ⊔ P.A)) (θ := η * ρ * P.r)
    (p := fun j N => On U N ∧ D.frames.HeightLe₂ N (j * (P.r * (η ^ 2 * ρ * x))) ∧ exc Γ N ≤ j * (4 * (η ^ 2 * ρ) * P.r))
    ⟨Class.top _, by simpa using D.frames.le_const D.k.top, by simp [excess_eq_rank_sub_rank_inf₂]⟩ (fun j N t ⟨o, a, b⟩ => ⟨Class.inf _ o (oB t), fun _ _ u0 v0 => by
      have g := D.frames.gauge u0 v0
      have flow := D.tilt_map_le D (C.flow t) (fun _ _ _ x => C.isLeg.flow_mem (S.le_curve true) t x)
        (fun A => C.flow_const t (SubField.sup_right (D.a.range_self A))) u0 v0 (Z ⊔ P.A)
      have pad := g.sup_const (Q := P.A) (SubField.sup_right ⟨A, trivial, eqP.symm⟩) iP
      rw [pow_unit, ← Pad.r] at pad
      push_cast
      linear_combination g.submod N (C.flow t (Z ⊔ P.A)) + g.nonneg (N ⊔ C.flow t (Z ⊔ P.A)) + a u0 v0 + flow + pad + P.r * le u0 v0, by
      have := (C.flow t).excess_hom_eq Γ (Z ⊔ P.A)
      rw [C.flow_const t const] at this
      push_cast
      linear_combination excess_inf_le₂ Γ N (C.flow t (Z ⊔ P.A)) + b + this + miss⟩) (by positivity)
  have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
  have sum := (excess_triangle₄ ⊤ Γ N).trans (add_le_add large lost)
  have sq : 4 * η ^ 2 ≤ 1 / 2 := by nlinarith
  replace count : j * (η * ρ * P.r) ≤ 2 * ρ * (n * P.r) := by
    linear_combination 4 / 3 * (count + sum + 4 * j * (η * ρ * P.r) * η1 + ρ * (n * P.r) * sq)
  obtain ⟨Q, B, ⟨oQ, obj77, Δ, const', few'⟩, eqQ, sizeQ, B', stockQ, sysQ⟩ := S.exists_pad false x0 <| (D.frames.off x u).and <|
    (D.eventually_one_sub_mul_le_rawHull (δ := η * (n * P.r)) x0 (by positivity)).and <|
      D.eventually_sections (Y := N) (c := 2 * n) (δ := 3 * η * ρ * (n * P.r)) x0 (by positivity) <| (low (by positivity) x0).trans_lt <| by
        have : 0 < η * ρ * (n * P.r) * x := by positivity
        linear_combination η * x * count + this
  have m0 := mul_pos x0 Q.κ_pos; have s0 := Q.r_pos
  generalize x * Q.κ = m at m0 obj77 few'
  have i := On.indep_compl oP' oQ
  have eq : S.σ (leg F true A ⊔ leg F false B) = P.A ⊔ Q.A := by rw [Hom.map_sup, eqP, eqQ]
  have r : 1 - rk (P.A ⊔ Q.A) = P.r * Q.r := by rw [i.rk_sup, sub_sub_cancel]; rfl
  have off : On Tᶜ (P.A ⊔ Q.A) := Class.sup _ oP (On.mono oQ (Set.compl_subset_compl.2 more))
  refine ⟨_, n * m, eq ▸ On.mono off (Set.compl_subset_compl.2 sub), ?_, ?_⟩
  · rw [← inf_idem ⊤, ← sys_mul (Class.top _) (S.σ.on_iff.1 (eqP ▸ oP')) (Class.top _) (S.σ.on_iff.1 (eqQ ▸ oQ))]
    exact ⟨Set.mem_iUnion.2 ⟨‹_›, A', stockP, B', stockQ, congrArg₂ _ sysP sysQ⟩, (sizeP.mul sizeQ).mono (by linarith)⟩
  rw [eq]
  refine ⟨by positivity, sub_pos.1 (by rw [r]; positivity), On.indep_compl oY off, le_rawHull fun K k => ?_, ?_⟩ <;> rw [r]
  · have a := (le_rawHull_right (k := C.k) n0.le i.symm).trans
      (rawHull_le (K := K ⊔ Q.A) n0.le (Class.sup _ (S.le_curve true k) (SubField.sup_right ⟨B, trivial, eqQ.symm⟩)))
    have e : exc ⊤ (K ⊔ Q.A) = Q.r - exc K Q.A := by rw [excess_top_unit, excess_eq_rank_sub_rank_inf₂, Pad.r]; linarith [rk_sup_add_inf K Q.A]
    rw [pow_unit, sup_comm Q.A, rankModulo_sup_sup_right, Nat.card_unique, Nat.cast_one, ← Pad.r, e] at a
    have : η ^ 2 * ρ ≤ 15 * η := by nlinarith
    linear_combination m * (a + Q.r * fair) + obj77.trans (rawHull_le m0.le (S.le_curve false k)) + n * m * P.r * Q.r * this
  have mean := C.rawHull_le (B := Z ⊔ (P.A ⊔ Q.A)) (Λ := 2 * (n * m)) (e := exc Δ (N ⊔ Q.A) + η * ρ * P.r * Q.r) (S.generic.isLeg true) (S.le_curve true)
    const' (by positivity) fun t => by
      rw [← sup_assoc, Hom.map_sup, C.flow_const t (X := Q.A) (SubField.sup_right ⟨B, trivial, eqQ.symm⟩)]
      grw [excess_triangle₄ Δ (N ⊔ Q.A), excess_sup_sup_of_indep (On.indep_compl oN oQ) (On.indep_compl (oB t) oQ), ← Pad.r, inside t]
  have move := unnormalisedHull_le_add_kernel (k := S.k) (Λ := 2 * (n * m)) (by positivity) ⊤ (Y ⊔ (P.A ⊔ Q.A)) (Z ⊔ (P.A ⊔ Q.A))
  rw [excess_sup_sup_of_indep (On.indep_compl oZ off) (On.indep_compl oY off), r] at move
  rw [← excess_top_unit] at few'
  have : 6 * η ^ 2 ≤ 3 * η := by nlinarith
  rw [cork]
  linear_combination move + mean + few' + m * exc_nonneg Δ (N ⊔ Q.A) + m * Q.r * (sum + 4 * η * count) +
    n * m * P.r * Q.r * (2 * (near + q) + ρ * this)

end FormsAsCovers.Summit.Closed
