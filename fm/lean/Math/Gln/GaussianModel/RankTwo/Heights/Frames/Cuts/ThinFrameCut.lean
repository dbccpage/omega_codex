import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.LowMultiplicities
import Gln.GaussianModel.RankTwo.Foundations.Cuts.RankDecay

noncomputable section
namespace RankTwoForms.Heights.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {X V C : Sys (Fun E)} {U T : Set Site} {N J : E.Sub Unit} {A B K : (Fun E).Sub Unit} {g : ℕ → Equiv.Perm Site} {n : ℕ} {δ ζ ε H D τ l : ℝ}

@[simp] theorem along_self (i a b) : along i a b i = a := by simp [along]
@[simp] theorem along_rev (i : Fin 2) (a b) : along i a b i.rev = b := by fin_cases i <;> rfl
@[simp] theorem along_mul (i a b) : along i a b 0 * along i a b 1 = a * b := by fin_cases i <;> simp [along, mul_comm]
@[simp] theorem single_rev (i : Fin 2) (a : ℝ) : (Pi.single i a : _ → ℝ) i.rev = 0 := by fin_cases i <;> rfl

theorem forall_along (i : Fin 2) {p : Fin 2 → Prop} : (∀ k, p k) ↔ p i ∧ p i.rev := by fin_cases i <;> simp [and_comm]

structure Blade (X V : Sys (Fun E)) (U T : Set Site) (N : E.Sub Unit) (A B : (Fun E).Sub Unit) (g : ℕ → Equiv.Perm Site) : Prop extends Spare U T g where
  source : On U N
  kernel : On U A
  blade : On T B
  left : sys (Fun.const E N) A = X
  right : sys ⊤ B = V

namespace Blade
variable (b : Blade X V U T N A B g)
include b

omit [Complete E] [IsRich E] in
theorem mul : sys (Fun.const E N) (A ⊔ B) = X * V := by
  rw [← b.left, ← b.right, sys_mul_of_disjoint b.disjoint ((Fun.const E).on b.source) b.kernel (Class.top _) b.blade, inf_top_eq]

theorem isCut (o : On (U ∪ T) J) (c : (surface S j).const K) (l : K ≤ Fun.const E (cut g J (.range n) N)) (e : n * exc (Fun.const E J) (A ⊔ B) ≤ δ * X.rank) :
    Sys.IsCut (surface S j).const V n δ (sys K A) X := by
  obtain ⟨h, s, a, b, rfl, rfl⟩ := b
  have d {l m : Fin n} (e : l ≠ m) := h.pairwise (Fin.val_injective.ne e)
  refine ⟨fun l => perm (g l) B, K, _, A, ⟨fun l => ?_, by simp [exc], fun l m e => ⟨_, On.image b _, On.compl (On.image b _) (d e)⟩⟩,
    ⟨c, l.trans ((Fun.const E).mono cut_le), fun l => ⟨_, (Fun.const E).on s, On.compl (On.image b _) (h.shared _)⟩, fun l => ⟨_, a, On.compl (On.image b _) (h.shared _)⟩,
      fun l => Fun.const E (perm (g l) J), fun _ => const_mem .., fun m => l.trans ((Fun.const E).mono (cut_le_act (Finset.mem_range.2 m.2))),
      fun l m e => ⟨_, (Fun.const E).on (On.image o (g l)), On.compl (On.image b _) ?_⟩, le_trans (le_of_eq ?_) (by simpa using e)⟩, rfl, rfl⟩
  · obtain ⟨M, B', Z, -, -, c, e, f⟩ := Cut.exists_fill (V := sys ⊤ B) (surface S j).rich (by simp)
    obtain rfl : M = ⊤ := let ⟨_, u, _⟩ := sys_eq_iff.1 e.symm; by simpa using u.symm
    rw [← f, eq_bot_of_top_isCompl c, top_inf_eq, sup_bot_eq, e]
    simpa using sys_perm (g l) ⊤ B
  · rw [image_union, EqOn.image_eq_self (h.fix l)]; exact (h.shared _).union_left (d e)
  · have (l : ℕ) : exc (Fun.const E (perm (g l) J)) (A ⊔ perm (g l) B) = exc (Fun.const E J) (A ⊔ B) := by
      rw [← (perm (g l)).excess_hom_eq (X := Fun.const E J), Hom.map_sup, (On.congr (h := 1) a (h.fix l)).trans (perm_one _), SitedFieldEmbedding.map_perm]
    simp only [this]; simp

end Blade

theorem isCut_zero (h : C.IsSub (surface S j).const X) (p : 0 ≤ δ) : Sys.IsCut (surface S j).const V 0 δ C X := by
  obtain ⟨C, N, A, c, l, e, f⟩ := h
  exact ⟨![], C, N, A, ⟨by simp, by simp, by simp⟩, ⟨c, l, by simp, by simp, ![], by simpa using mul_nonneg p (exc_nonneg ..)⟩, e, f⟩

theorem tangent_le {L : Lin} [Tensor L] {k : SubField L} {B A K : L.Sub Unit} {Λ Λ' c : ℝ} (h : IsMinimiser k Λ B A K) (s : exc K A ≤ c) (p : 0 ≤ Λ') : rawHull k Λ' B A ≤ rawHull k Λ B A + Λ' * c := by
  linarith [h.tangent p, mul_le_mul_of_nonneg_left s p, mul_nonneg h.nonneg (exc_nonneg K A)]

variable (S j)

theorem eventually_share_le (H) (p : 0 < D) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ c X κ Λ, Absorbs S j δ κ X → 0 < κ → (c 0 * c 1 + ε) * κ ≤ Λ →
    ∀ Y A K : (Fun E).Sub Unit, IsMinimiser (surface S j).const Λ Y A K → IsCutOf S j δ H D c (sys K A) X → exc K A ≤ ε * X.rank :=
  (eventually_rank_le S j H p e).mono fun δ h c X κ Λ a q l Y A K m k => by
    have ⟨_, _, _, _, _, _, _, _, z⟩ := k
    have := (z 0).2.1.1; have := (z 1).2.1.1
    simpa using h c _ X κ k a q (by simpa using m.unnormalisedHull_self (by positivity) l le_rfl)

def CutsFlat (ζ ε a τ D κ : ℝ) (X V : Sys (Fun E)) : Prop := ∀ ⦃U T N A B g⦄, Blade X V U T N A B g → ∀ Λ ∈ Icc (2 * D * τ * κ) (2 * (2 * D * τ * κ)), ∀ J,
  IsMinimiser (surface S j).const Λ (Fun.const E N) (A ⊔ B) (Fun.const E J) → On (U ∪ T) J → exc (Fun.const E J) (A ⊔ B) ≤ ε * (X.rank * V.rank) ∧
    ∀ n : ℕ, n * V.rank * D ≤ a → (a - n * V.rank * D - 13 * ζ * a) * τ * κ * X.rank ≤
      rawHull (surface S j).const ((a - n * V.rank * D + 4 * ζ * a) * τ * κ) (Fun.const E (cut g J (.range n) N)) A

theorem eventually_cutsFlat (z0 : 0 < ζ) (z1 : ζ ≤ 1 / 10) (t0 : 0 < τ) (l0 : 0 < l) (d0 : 0 < D) (e0 : 0 < ε) : ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ i, ∀ a ∈ Icc l (ζ * D), ∀ X V,
    Under S j z (fun k => (1 + ζ) * along i a τ k) X → (1 - ζ) * (a * τ) ≤ (surface S j).hull X (fun _ => y) (a * τ) → Plain z z (Pi.single i D) V →
    ∃ t, ∀ O κ, (surface S j).IsBaseAt t y z z O κ → CutsFlat S j ζ ε a τ D κ (O * X) (prod S j V) := by
  classical
  obtain ⟨e, ⟨e1, ez⟩, -, el⟩ := ((small z0).and (small (ε := ζ * l * τ))).exists
  obtain ⟨δ, cuts, p, -⟩ := ((eventually_share_le S j (2 * D + 2 * τ) d0 e1).and (small one_pos)).exists
  obtain ⟨e', ⟨e2, ee⟩, ⟨-, ed⟩, -, eε⟩ := ((small e1).and ((small p).and (small e0))).exists
  obtain ⟨δ', rel, p', dd⟩ := ((eventually_share_le S j (2 * D + 2 * τ) d0 e2).and (small p)).exists
  filter_upwards [small (ε := δ' / 19), small z0, small (ε := ζ * τ), small (ε := ζ * D / 2)] with z ⟨q, zd⟩ ⟨_, zz⟩ ⟨_, zt⟩ ⟨_, zD⟩ y y0 i a ⟨al, aD⟩ X V x full v
  have a0 := l0.trans_le al
  have ab {X c} (x : Degrees S j c X) {δ} (l : δ' ≤ δ) := (x.mono (b := fun _ => max (c 0) (c 1)) (by simp)).absorbs (ε := δ) y0 q (by linarith) (by linarith)
  obtain ⟨⟨t, ab₁⟩, t', ab₂⟩ := And.intro (ab x.degrees dd) (ab (x.degrees.mul v.degrees) le_rfl)
  refine ⟨t ∪ t', fun O κ h U T N A B g b Λ ⟨lo, hi⟩ J m o => ?_⟩
  replace ab₁ := ab₁ O κ (Sizes.isBaseAt_mono h (by simp))
  replace ab₂ := mul_assoc O .. ▸ ab₂ O κ (Sizes.isBaseAt_mono h (by simp))
  have k0 := h.pos
  replace full := full.trans (h.lower x.over (fun _ => ⟨y0, le_rfl⟩) (by positivity))
  replace x := (Under.of_degrees ⟨h.over, h.tilt⟩).mul x
  clear ab h
  generalize O * X = X at *
  have r0 := x.over.pos
  have v0 := (over_prod S j V).pos
  have zD' := mul_le_mul_of_nonneg_right z1 d0.le; have za := mul_le_mul_of_nonneg_right z1 a0.le; have zτ := mul_le_mul_of_nonneg_right z1 t0.le
  have := mul_pos z0 d0; have := mul_pos z0 a0; have := mul_pos z0 t0
  replace rel {Λ K} (l : (1 + 6 * ζ) * D * τ * κ ≤ Λ) (m : IsMinimiser (surface S j).const Λ (Fun.const E N) (A ⊔ B) K) :
      exc K (A ⊔ B) ≤ e' * (X.rank * (prod S j V).rank) := by
    refine Sys.rank_mul X _ ▸ rel (along i ((1 + 2 * ζ) * D) ((1 + 2 * ζ) * τ)) _ κ Λ ab₂ k0 (le_trans ?_ l) _ _ _ m
      ⟨_, i, V, 0, (x.mul (.of_plain v q.le)).mono (by linarith) fun _ => le_rfl, v.mono (by linarith) (by linarith), by simp,
        isCut_zero (b.mul ▸ Sys.isSub_sys m.mem m.le _) p'.le, ?_⟩
    · grw [along_mul, ee, el, al, aD]
      linear_combination 5 * ζ * D * τ * κ * z1 + 3 / 2 * D * τ * κ * z0.le
    · simp only [forall_along i, along_self, along_rev, single_rev, Pi.single_eq_same, Pi.zero_apply, mem_Icc, Nat.cast_zero]
      and_intros <;> linarith
  have share := rel (le_trans (by gcongr; linarith) lo) m
  refine ⟨by grw [share, eε], fun n w => ?_⟩
  have k := isMinimiser (Λ := (1 + 6 * ζ) * D * τ * κ) m.source (by positivity) (A ⊔ B)
  have corank : exc N J ≤ (1 + 10 * ζ) * D * τ * κ * (X.rank * (prod S j V).rank) := by
    have := m.corank_le_unnormalisedHull.trans (tangent_le k (rel le_rfl k) m.nonneg)
    have u := Sys.raw_le_mul_rank (x.over.mul (over_prod S j V)).source k.nonneg
    rw [Sys.rank_mul, ← b.mul, Sys.raw_sys_eq_unnormalisedHull] at u
    grw [u, hi, ee, ez, Emb.excess_hom_eq] at this
    linarith only [this]
  have w0 : 0 ≤ n * (prod S j V).rank * D := by positivity
  have time : n * (prod S j V).rank ≤ 1 := le_of_mul_le_mul_right (by linarith) d0
  have := sub_nonneg.2 w
  have k := isMinimiser (Λ := (a - n * (prod S j V).rank * D + 4 * ζ * a) * τ * κ) (const_mem S j (cut g J (.range n) N)) (by positivity) A
  replace cuts := cuts (along i ((1 + ζ) * a - n * (prod S j V).rank * D) ((1 + ζ) * τ)) X κ _ ab₁ k0
    (by grw [along_mul, el, al]; linear_combination ζ * a * τ * κ * z1 + 9 / 10 * a * τ * κ * z0.le + ζ * τ * κ * w0) _ _ _ k
    ⟨_, i, V, n, x.mono (by linarith) fun _ => le_rfl, v.mono (by linarith) (by linarith), time,
      b.isCut o k.mem k.le (by grw [share, ed]; linear_combination δ * X.rank * time), by
        simp only [forall_along i, along_self, along_rev, single_rev, Pi.single_eq_same, Pi.zero_apply, mem_Icc]
        and_intros <;> linarith⟩
  have up := tangent_le (Λ' := a * τ * κ) k cuts (by positivity)
  grw [ez] at up
  have lose := b.toSpare.le_excess_cut (M := ⊤) (R := ⊥) (Class.top _) o b.source (Class.bot _) le_top (by simp) (.range n)
  have sub := (b.left ▸ Sys.isSub_sys k.source ((Fun.const E).mono cut_le) A).unnormalizedHull_le_add (Λ := a * τ * κ) (by positivity)
  rw [← sub_le_iff_le_add, le_div_iff₀ k0] at full
  rw [x.over.raw_eq_rank_mul_hull, Sys.raw_sys_eq_unnormalisedHull, show X.size = rk N by simp [← b.left]] at sub
  simp [-SitedFieldEmbedding.map_cut] at lose sub
  linear_combination up + lose + sub + X.rank * full + (n : ℝ) * corank + τ * κ * X.rank * (a * zz + 10 * ζ * w)

end RankTwoForms.Heights.Cuts
