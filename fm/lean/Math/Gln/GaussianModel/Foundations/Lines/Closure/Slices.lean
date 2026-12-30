import Gln.GaussianModel.Foundations.Lines.Closure.UltralimitSpace
import Gln.GaussianModel.Foundations.Lines.Closure.FiniteParts

noncomputable section
namespace GaussianFoundations.NewPoints
open Galois Lin.Sub Filter Topology
open Lines (Ind Space)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {E G : Space Ω} {ι : Type} [Finite ι] {X : E.Sub} {𝔞 : G.Sub} {Y : (E.tens G).Sub}

theorem exists_slow {b : ℝ → ℝ} (m : Monotone b) {k s ε : ℝ} (l : ∀ t ≥ 0, b t ≤ k * t) (p : 0 < b s) (e : 0 < ε) (n : ℕ) :
    ∃ t, 0 < b t ∧ b (n + t) ≤ (1 + ε) * b t := by
  by_contra! h
  have grow (i : ℕ) : (1 + ε) ^ i * b s ≤ b (i * n + |s|) := by
    induction i with
    | zero => simpa using m (le_abs_self s)
    | succ i ih =>
      rw [pow_succ', mul_assoc]; grw [ih]
      convert (h _ (lt_of_lt_of_le (by positivity) ih)).le using 2; push_cast; ring
  have t (d) := tendsto_pow_const_div_const_pow_of_one_lt d (lt_add_of_pos_right 1 e)
  have := ge_of_tendsto' (b := b s) (((t 1).const_mul (k * n)).add ((t 0).const_mul (k * |s|))) fun i => by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ (by positivity)]; linarith [grow i, l (i * n + |s|) (by positivity)]
  linarith

structure Slices (𝔞 : G.Sub) where
  V : ℕ → G.Sub
  F : ℕ → Finset G.I
  covers (n) : Covers (V n) (incl (F n))
  not_le (n) : ¬V n ≤ 𝔞

namespace Slices
variable (S : Slices 𝔞) (f : ι ↪ E.I)

def factor (n) : Factor Ω (S.F n) := ⟨⟨snd (part 𝔞 (incl _)), snd (part (S.V n ⊔ 𝔞) (incl _)), lt_of_le_not_ge (snd.mono (part_mono le_sup_right _))
  fun h => S.not_le n ((S.covers n).le_iff.2 ((part_mono le_sup_left _).trans (snd.le_iff.1 h)))⟩, on_snd _, on_snd _⟩

theorem size_eq (n) : .ofReal (S.factor n).size = (S.V n).excess 𝔞 := by
  simp only [factor, Subquot.size, Emb.rk_eq, (S.covers n).part_sup, (S.covers n).excess_eq, exc]

def mean : Mean S.factor := Classical.arbitrary _

def lim (Y : (E.tens G).Sub) (f : ι ↪ E.I) : S.mean.N.Sub ι := S.mean.lim fun _ => part₂ Y f (incl _)

theorem le_lim (h : X.tens ⊤ ≤ Y) : S.mean.i (part X f) ≤ S.lim Y f :=
  (S.mean.old _).trans_le (S.mean.mono fun _ => (le_part₂ ..).trans (part₂_mono ((Space.Sub.tens_mono le_rfl le_top).trans h) ..))

theorem lim_le (Y : (E.tens G).Sub) : S.lim Y f ≤ S.mean.i (part ⊤ f) :=
  (S.mean.mono fun _ => inf_le_left.trans ((part₂_le ..).trans inf_le_left)).trans (S.mean.old _).ge

theorem lim_into {Y' : (E.tens G).Sub} (h : Y ≤ Y') {F F' : Finset E.I} (l : F ⊆ F') : S.lim Y (incl F) ≤ (S.lim Y' (incl F')).comap (into l) := by
  classical
  refine S.mean.le_comap fun n => (part₂_mono h ..).trans_eq ?_
  have : (into l).left (S.F n) = .push fun p => (⟨p.1, l p.1.2⟩, p.2) := by
    ext x ⟨i, k⟩; simp only [into, Mat.left_app, Mat.push_app, Finset.sum_filter, Fintype.sum_prod_type, Prod.mk.injEq, ite_and]
    exact Finset.sum_congr rfl fun _ _ => by split <;> simp
  rw [this]; exact Ind.part_comp (I := E.I × G.I) Y'.1 (Prod.map (incl F') (incl (S.F n))) fun p : F × S.F n => (⟨p.1, l p.1.2⟩, p.2)

theorem lim_inf (l : .tens ⊤ 𝔞 ≤ Y) (h : Y ⊓ X.tens ⊤ ≤ .tens ⊤ 𝔞) : S.lim Y f ⊓ S.mean.i (part X f) ≤ S.mean.i (part ⊥ f) := by
  rw [S.mean.old, S.mean.old]
  refine S.mean.inf_le fun n x ⟨⟨m, c⟩, t⟩ => ?_
  obtain ⟨y, p, a⟩ := mem_sup_iff_sub.1 m
  have := add_mem p (part₂_mono l _ _ <| le_part₂ ⊤ 𝔞 f _
    ⟨fun_sub_mem (left_mono (fst.mono (part_mono le_top f)) c) (part₂_le Y f _ p).1, a⟩)
  have m : x ∈ part₂ Y f (incl _) := by simpa [Pi.add_def] using this
  exact ((part₂_box ⊥ 𝔞 f _).le (part₂_mono (h.trans le_sup_right) _ _ ((part_inf ..).ge ⟨m, part₂_mono (Space.Sub.tens_mono le_rfl le_top) _ _
    (le_part₂ X _ f _ ⟨c, t⟩)⟩))).1

theorem excess_mean_lim_le {r : ℕ → ℝ} {c} (t : Tendsto r atTop (𝓝 c)) (p : ∀ n, 0 ≤ r n)
    (h : ∀ᶠ n in atTop, (X.tens (S.V n ⊔ 𝔞)).excess Y ≤ .ofReal (r n) * (S.V n).excess 𝔞) : exc (S.mean.i (part X f)) (S.lim Y f) ≤ c := by
  rw [S.mean.old]
  refine le_of_tendsto_of_tendsto (S.mean.tendsto_excess₂ ..) (t.mono_left Nat.hyperfilter_le_atTop) (Nat.hyperfilter_le_atTop (h.mono fun n h => ?_))
  rw [← size_eq, ← ENNReal.ofReal_mul (p n)] at h
  exact (div_le_iff₀ (Subquot.size_pos _)).2 ((excess_mono₃ (le_part₂ ..) le_sup_left).trans
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (p n) (Subquot.size_pos _).le)).1 ((Ind.ofReal_excess_part_le_excess ..).trans h)))

theorem splits (l : .tens ⊤ 𝔞 ≤ Y) (h : Y ⊓ X.tens ⊤ ≤ .tens ⊤ 𝔞) (e : exc (S.mean.i (part ⊤ f)) (S.lim Y f) ≤ exc (part X f) (part ⊥ f)) :
    Splits (S.mean.i (part ⊥ f)) (S.mean.i (part X f)) (S.mean.i (part ⊤ f)) (S.lim Y f) := by
  have q := (S.lim_inf f l h).antisymm (le_inf (S.le_lim f (by simp)) (Lax.mono _ (part_mono bot_le f)))
  refine ⟨q, eq_of_le_of_rk_le (sup_le (S.lim_le f Y) (Lax.mono _ (part_mono le_top f))) ?_⟩
  have := rk_sup_add_inf (S.lim Y f) (S.mean.i (part X f))
  rw [excess_of_ge₂ (S.lim_le f Y), excess_of_ge₂ (part_mono bot_le f)] at e
  rw [q, Emb.rk_eq, Emb.rk_eq] at this; linarith

end Slices
end GaussianFoundations.NewPoints
