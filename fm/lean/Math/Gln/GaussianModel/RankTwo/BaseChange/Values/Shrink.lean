import Gln.GaussianModel.RankTwo.BaseChange.Values.FlatSystems
import Gln.GaussianModel.MaassForms.Variety.Hull.Minimiser
import Gln.GaussianModel.MaassForms.RichFields.HallStatement

namespace RankTwoForms.Fun
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {k : Lin} [Tensor k] [Complete k] {ι : Type} [Finite ι] {R P : Set Site} {ε δ μ η : ℝ} {N A : (Fun k).Sub Unit} {C : k.Sub ι} {Y : (Fun k).Sub ι}

theorem _root_.RankTwoForms.Values.exc_down_le {J N A : k.Sub Unit} {Y Z : k.Sub ι} (d : Cancel P J N) (z : On d.newᶜ Z) (a : On d.newᶜ A) (y : On (P ∪ d.new)ᶜ Y) (i : Indep Y A) :
    exc (d.down Z) ((d.down A).pow ι ⊔ Y) ≤ exc Z (A.pow ι ⊔ Y) / (rk N - rk J) := by
  have o := d.on_top
  have o' := d.off_new o
  have := d.pos
  have pw : d.down ((N ⊓ A).pow ι) = (d.down A).pow ι := by
    rw [pow_inf, inf_comm, d.down_inf_source]
    ext; simp only [d.mem_down, ← pow_sup, mem_pow, pow_unit]; exact forall_comm
  rw [← pw, ← d.down_sup_off (by sites) y (pow_mono inf_le_left), ← d.down_inf_source Z]
  refine (d.excess_down_le (by sites) (by sites)).trans ?_
  rw [← Values.pow_inf_sup (by sites) i, Hulls.excess_inf_right_of_le₂ (le_sup_of_le_left inf_le_right)]
  gcongr; exact inf_le_left

theorem exists_flat [IsRich k] (c : R.Countable) (e0 : 0 < η) (e1 : η ≤ 1 / 6) (m : 0 < μ) (n : (const k).range N) (pos : 0 < exc N A) (oN : On Rᶜ N) (oA : On Rᶜ A)
    (lo : (1 - η) * μ * exc N A ≤ rawHull (const k).range μ N A) (hi : rawHull (const k).range (2 * μ) N A ≤ (1 + η) * μ * exc N A) :
    ∃ B, (∀ F, (const k).range ≤ F → F A → F B) ∧ On Rᶜ B ∧ Flat (8 * η) B ∧ 2 / 3 ≤ μ * (1 - rk B) ∧ ∀ {ι : Type} [Finite ι] {Y : (Fun k).Sub ι}, On R Y →
      rawHull (const k).range (2 * μ) (N.pow ι) (A.pow ι ⊔ Y) ≤ (Nat.card ι - rk Y + η) * μ * exc N A → ∃ C, Presents (42 * (Nat.card ι + 1) * η) B C Y := by
  have m2 : 0 ≤ 2 * μ := by positivity
  obtain ⟨S, l, cS, oN, oA⟩ : ∃ S ⊆ Rᶜ, S.Countable ∧ On S N ∧ On S A := by
    obtain ⟨S, s, n, a⟩ := Sys.exists_sites N A
    exact ⟨S ∩ Rᶜ, Set.inter_subset_right, s.mono Set.inter_subset_left, On.inter n oN, On.inter a oA⟩
  have j := isMinimiser n m2 A
  have oJ := on_minimiser (k := (const k).range) m2 oN oA
  generalize minimiser _ _ N A = J at j oJ
  have h₁ := j.eq.symm.trans_le hi
  have h₂ := lo.trans (rawHull_le m.le j.mem)
  have s0 := mul_nonneg m.le (exc_nonneg J A)
  have mr := mul_pos m pos
  rw [excess_of_ge₂ j.le] at h₁ h₂
  have n0 : 0 < rk N - rk J := by nlinarith
  obtain ⟨d, i, new⟩ := (const k).rich_range.exists_cancel (Nullstellensatz.Constants.le_baseConstantPart j.mem) n (j.le.lt_of_ne fun e => by simp [e] at n0) cS oJ oN c
  have dis := d.disjoint
  have top : d.down N = ⊤ := by simpa using d.down_source (κ := Unit)
  have ρ := d.excess_down (X := N) (Y := A ⊔ J) (by sites) (by sites)
  simp only [top, pow_unit, inf_idem, sup_right_idem, Hulls.exc_sup_eq_sub_of_le j.le, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one] at ρ
  have hull := Maass.Ladder.Compact.rawHull_down (A := A ⊔ J) (const k).rich_range i j.mem m.le n le_rfl le_sup_right (by sites) (by sites)
  have h₃ := lo.trans (unnormalisedHull_le_quot_add m.le N A J)
  obtain ⟨θ, hθ⟩ : ∃ θ, μ * exc N A = θ * (rk N - rk J) := ⟨_, (div_mul_cancel₀ _ n0.ne').symm⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, μ * exc J A = σ * (rk N - rk J) := ⟨_, (div_mul_cancel₀ _ n0.ne').symm⟩
  rw [mul_assoc _ μ (exc N A), hθ] at h₁ h₂ h₃
  have σ0 : 0 ≤ σ := nonneg_of_mul_nonneg_left (hσ ▸ s0) n0
  have θ0 : 0 < θ := pos_of_mul_pos_left (hθ ▸ mr) n0.le
  replace h₁ : 1 + 2 * σ ≤ (1 + η) * θ := le_of_mul_le_mul_right (by linarith) n0
  replace h₂ : (1 - η) * θ ≤ 1 + σ := le_of_mul_le_mul_right (by linarith) n0
  have θ2 : η * θ ≤ η * 2 := by gcongr; nlinarith only [h₁, h₂, θ0, e1]
  rw [top, eq_div_iff n0.ne'] at hull
  replace h₃ : (1 - η) * θ - σ ≤ rawHull (const k).range μ ⊤ (d.down (A ⊔ J)) := le_of_mul_le_mul_right (by linarith) n0
  replace ρ : μ * (1 - rk (d.down (A ⊔ J))) = θ - σ := by rw [ρ, ← mul_div_assoc, div_eq_iff n0.ne']; linarith
  have ν : 2 / 3 ≤ θ - σ := by linarith
  have ρ0 : 0 < 1 - rk (d.down (A ⊔ J)) := pos_of_mul_pos_right (by linarith) m.le
  have flat : Flat (8 * η) (d.down (A ⊔ J)) := ⟨sub_pos.1 ρ0, fun K => le_of_mul_le_mul_left (by
    have := h₃.trans (rawHull_le m.le ((const k).range_self K))
    simp only [excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, Emb.rk_eq] at this
    rw [← mul_assoc, ρ]
    linarith [mul_nonneg (show 0 ≤ θ - σ - 1 + 2 * η by linarith) (sub_nonneg.2 (rk_le_one K)), mul_nonneg e0.le (rk_nonneg K), mul_le_mul_of_nonneg_left ν e0.le]) m⟩
  have oB : On Rᶜ (d.down (A ⊔ J)) := On.mono (d.on_down (T := S) (by sites)) (by sites)
  refine ⟨_, fun F l a => Cancel.In.down (i.mono (P' := F.toClass) l) (l j.mem) (Class.sup _ a (l j.mem)), oB, flat, ρ ▸ ν, fun {ι} _ Y oY h => ?_⟩
  have z := isMinimiser ((const k).range.toClass.pow (κ := ι) n) m2 (A.pow ι ⊔ Y)
  have oZ := on_minimiser (k := (const k).range) (S := S ∪ R) (N := N.pow ι) (A := A.pow ι ⊔ Y) m2 (by sites) (by sites)
  generalize minimiser _ _ (N.pow ι) _ = Z at z oZ
  obtain ⟨C, -, e⟩ := i.down j.mem z.mem
  have r := d.excess_down_le (X := N.pow ι) (Y := Z) (by sites) (by sites)
  have x := Values.exc_down_le (Z := Z) (A := A) (Y := Y) d (by sites) (by sites) (by sites) (by sites)
  rw [d.down_source, excess_of_ge₂ le_top, rk_top, ← e, Emb.rk_eq, le_div_iff₀ n0] at r
  rw [← d.down_sup_kernel A, pow_unit, ← e, le_div_iff₀ n0] at x
  obtain ⟨δ, hδ⟩ : ∃ δ, exc (const k C) ((d.down (A ⊔ J)).pow ι ⊔ Y) = (1 - rk (d.down (A ⊔ J))) * δ := ⟨_, (mul_div_cancel₀ _ ρ0.ne').symm⟩
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_right (hδ ▸ exc_nonneg ..) ρ0
  rw [z.eq, mul_assoc _ μ (exc N A), hθ] at h
  rw [hδ] at x
  have cost : Nat.card ι - rk C + 2 * (θ - σ) * δ ≤ (Nat.card ι - rk Y + η) * θ :=
    le_of_mul_le_mul_right (by rw [← ρ]; linarith [mul_le_mul_of_nonneg_left x m2]) n0
  have le := flat.rk_le (On.indep_compl oY oB) hδ.le
  have := mul_le_mul_of_nonneg_left (show θ ≤ 1 + 6 * η by linarith) (sub_nonneg.2 (rk_le_card Y))
  have := mul_nonneg e0.le (rk_nonneg Y)
  have := mul_nonneg e0.le (Nat.card ι).cast_nonneg
  have := mul_le_mul_of_nonneg_left ν δ0
  exact ⟨C, hδ.trans_le (mul_le_mul_of_nonneg_left (by linarith) ρ0.le), by linarith⟩

theorem Presents.exists_on (h : Presents ε A C Y) (a : Flat ε A) (i : Indep Y A) :
    ∃ C, Presents ((Nat.card ι + 3) * ε) A C Y ∧ ∀ U, On U A → On U Y → On U C := by
  have p := sub_pos.2 a.pos
  have l : 0 ≤ 2 / (1 - rk A) := by positivity
  have z := isMinimiser (k := (const k).range) (Class.top _) l (A.pow ι ⊔ Y)
  obtain ⟨D, -, e⟩ := z.mem
  refine ⟨D, ?_, fun U a y => (const k).on_iff.1 (by rw [e]; exact on_minimiser l (by simp) (by sites))⟩
  have c := z.cost_minimiser_excess_add_le ((const k).range_self C)
  obtain ⟨δ, hδ⟩ : ∃ δ, exc (const k D) (A.pow ι ⊔ Y) = (1 - rk A) * δ := ⟨_, (mul_div_cancel₀ _ p.ne').symm⟩
  have δ0 : 0 ≤ δ := nonneg_of_mul_nonneg_right (hδ ▸ exc_nonneg ..) p
  grw [← e, hδ, h.1] at c
  simp only [excess_of_ge₂ le_top, Emb.rk_eq, ← mul_assoc, div_mul_cancel₀ _ p.ne'] at c
  have := a.rk_le i hδ.le
  have := h.2
  have := mul_nonneg a.nonneg (Nat.card ι).cast_nonneg
  exact ⟨hδ.trans_le (mul_le_mul_of_nonneg_left (by linarith) p.le), by linarith⟩

theorem Presents.dist_le (h : Presents ε A C Y) (a : Flat ε A) (i : Indep Y A) :
    dist (const k C ⊔ A.pow ι) (Y ⊔ A.pow ι) ≤ (1 - rk A) * ((Nat.card ι + 3) * ε) := by
  have p := a.le_pow C
  have q := exc_pow_eq_rk_mul_one_sub i
  have r := excess_sup_le₂ (const k C) (A.pow ι) (A.pow ι ⊔ Y)
  rw [excess_eq_zero₂.2 (le_sup_left (b := Y))] at r
  rw [exc] at p q
  rw [dist_eq_two_mul_excess, sup_comm Y] at *
  linarith [h.1, mul_le_mul_of_nonneg_left h.2 (sub_pos.2 a.pos).le]

theorem Presents.exists_mem (h : Presents ε A C Y) (a : Flat ε A) (i : Indep Y A) {F : SubField (Fun k)} (m : F A) (c : F (const k C)) :
    ∃ X, F X ∧ dist Y X ≤ 2 * (Nat.card ι + 3) * ε := by
  obtain ⟨P, oA, oY⟩ := i.symm
  have p := sub_pos.2 a.pos
  have d := h.dist_le a i
  have z : F (const k C ⊔ A.pow ι) := Class.sup _ c (Class.pow _ m)
  generalize const k C ⊔ A.pow ι = Z at d z
  have le := hallRank_le (S := P) (N := ⊤) (r := (1 - rk A) / 2) (X := ⊤) (J := Z) (by simp) (by simp) (by simp; linarith [rk_nonneg A]) oY le_top
  have j := On.indep_compl oA (hallSub_off (N := ⊤) (r := (1 - rk A) / 2) (X := ⊤) (J := Z) (by simp))
  refine ⟨hallSub P ⊤ ((1 - rk A) / 2) ⊤ Z, hallSub_mem F.top F.top z, le_of_mul_le_mul_left ?_ p⟩
  simp only [hallRank, pow_top, inf_top_eq] at le
  generalize hallSub P ⊤ _ ⊤ Z = X at le j
  have := excess_mono₃ (le_sup_left (a := Y) (b := A.pow ι)) (le_refl Z)
  have e := excess_sup_pow₂ j.symm i
  have r := excess_sup_le₂ X (A.pow ι) (Y ⊔ A.pow ι)
  rw [excess_eq_zero₂.2 (le_sup_right (a := Y))] at r
  rw [dist_eq_excess_add_excess] at d
  rw [dist_comm, dist_eq_two_mul_excess]
  linarith [excess_triangle₄ X Z (Y ⊔ A.pow ι)]

end RankTwoForms.Fun
