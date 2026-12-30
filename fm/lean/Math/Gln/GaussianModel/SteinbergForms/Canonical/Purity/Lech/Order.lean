import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.GeneralGroundField
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Lech.UniformBounds
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Limit

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open Sheets.HasProportionalRate (flowed)

theorem Folding.eq_exp {H : ℝ → ℝ → Prop} {t c a b : ℝ} (pc : 0 < c) (pa : 0 < a) (pb : 0 < b) (step : ∀ s, ∀ θ > 0, H (s + t) θ ↔ H s (θ * c)) (start : H 0 b)
    (low : ∀ s, ∀ θ > 0, H s θ → a * Real.exp s ≤ θ) : Real.exp t * c = 1 := by
  have all (k : ℤ) : H (k * t) (b / c ^ k) := by
    induction k using Int.induction_on with
    | zero => simpa
    | succ k h => rw [Int.cast_add, Int.cast_one, add_one_mul, step _ _ (by positivity)]; convert h using 1; rw [zpow_add_one₀ pc.ne']; field_simp
    | pred k h =>
      have := (step ((-k - 1 : ℤ) * t) (b / c ^ (-k : ℤ)) (by positivity)).1 (by convert h using 1; push_cast; ring)
      convert this using 1; rw [zpow_sub_one₀ pc.ne']; field_simp
  have le (k : ℤ) : (Real.exp t * c) ^ k ≤ b / a := by
    have := (le_div_iff₀ (by positivity)).1 (low _ _ (by positivity) (all k))
    rwa [le_div_iff₀' pa, mul_zpow, ← mul_assoc, ← Real.rpow_intCast (Real.exp t), ← Real.exp_mul, mul_comm t]
  have one {x : ℝ} (h : ∀ k : ℕ, x ^ k ≤ b / a) : x ≤ 1 := not_lt.1 fun l => let ⟨k, l⟩ := pow_unbounded_of_one_lt (b / a) l; (h k).not_gt l
  exact (one fun k => by simpa using le k).antisymm ((inv_le_one₀ (by positivity)).1 (one fun k => by simpa only [zpow_neg, zpow_natCast, inv_pow] using le (-k)))

theorem Folding.continuous_excMod {K : Lin} [Tensor K] [ValuedField K] {a b : ℝ → K.Sub Unit} {θ} (p : 0 < θ) (h : Continuous a) (k : Continuous b) :
    Continuous fun s => excMod θ (a s) (b s) := by simp only [excMod_eq_excess _ _ p]; fun_prop

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn Ω : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] [Tensor Ω] [ValuedField Ω] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed}
  {T : Legs.Tower C.N} {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} {ι κ : Type} [Finite ι] [Finite κ] {t θ : ℝ} {g : SitedFieldEmbedding T.K T.K}

variable (T) in
structure IsFlow (t : ℝ) (g : SitedFieldEmbedding T.K T.K) : Prop where
  const : g.comp T.second.const = T.second.const.comp (T.first.act (C.Z.real t))
  old {ι : Type} [Finite ι] {A : O.L.Sub ι} : C.N.field A → g (T.second.old A) = T.second.old (C.N.act (C.Z.real t) A)

theorem Base.proj_Fr (X : Base 𝓜₀ 𝓜 T) (s) : X.L.proj (𝓕.Fr s) = 𝔰.Fr s := by rw [X.ext.Fr_eq, X.L.proj_Fr]; rfl

theorem Base.exists_flow (X : Base 𝓜₀ 𝓜 T) (t) : ∃ g, IsFlow T t g ∧ ∀ {ι : Type} [Finite ι] (B : E'.Sub ι), X.u (𝓕.base (𝓕.Fr fun _ => t) B) = g (X.u B) := by
  obtain ⟨g, e, c, o⟩ := X.base (𝓕.Fr fun _ => t)
  rw [X.proj_Fr] at c o
  exact ⟨g, ⟨c, o⟩, fun B => by rw [X.ext.base_eq]; exact congr($e B)⟩

variable [SteinbergRankThree.Datum] (A : Approach X 𝒱)

namespace Approach

theorem excMod_le {Y : O.L.Sub Unit} (m : O.codes.Θ.field Y) {ε} (p : 0 < θ) (h : ∀ᶠ M in atTop, ∀ (P : Sheets.Power A.𝔊.K (hyperfilter ℕ)) (F : Sheets.Fibre P),
    F.OnCircle M → excMod (θ * M) (P.diag (A.𝔊.leg A.q.N Y)) (A.G.sheet.leg F Y) ≤ ε) :
    excMod θ (A.emb (T.second.const (T.first.old Y))) (A.emb (T.second.old Y)) ≤ ε := by
  have fix : A.q.N.act (A.q.f A.γ) Y = Y := (A.q.N.apply_eq A.q.N.toAbove (u' := 1) (by simpa using A.mem.1) m).trans (A.q.N.act.one_apply (A.q.N.le m))
  rw [emb_eq, emb_eq]
  refine le_of_tendsto (A.field.tendsto_excMod_lim (.of_forall A.M_pos) _ _ p) ((A.big.eventually h).mono fun i h => ?_)
  have a := (A.fibre i).b.const (T.first.old Y)
  have b := (A.fibre i).b.old (A.q.N.le m)
  have c := (A.G.below A.γ).first (A.q.N.le m)
  refine le_of_eq_of_le (congrArg₂ (excMod _) (a.trans (congrArg _ (c.symm.trans ?_))) (b.trans ?_)) (h _ _ (A.circle i))
  exacts [congrArg (A.𝔊.leg A.q.N ·) fix, congrArg (A.G.sheet.leg _ ·) fix]

theorem test_flow (swift : A.𝔊.HasProportionalRate) {x : SitedFieldEmbedding T.K Ω} (d : Sheets.IsDiagonal T.second T.first.old x) (h : IsFlow T t g) (p : 0 < θ) (f : GaussianFoundations.Mat ι κ) (B) :
    test (θ * Real.exp t) f (x (g B)) = test θ f (x B) := by
  obtain ⟨c, pc, e⟩ := A.isDiagonal.proportional (A.isDiagonal.both h.const fun m => ⟨h.old m, T.first.act_original _ m⟩)
  suffices one : Real.exp t * c = 1 by
    obtain ⟨b, pb, k⟩ := A.isDiagonal.proportional d
    rw [k (by positivity), k p]; refine (e (by positivity) f B).trans ?_; congr 1; linear_combination θ * b * one
  obtain ⟨Y, u, m, moves, swift⟩ := swift
  have mem (s) : O.codes.Θ.field (flowed s Y) := O.codes.Θ.cover.act.mem _ m
  have act (s) : C.N.act (C.Z.real s) Y = flowed s Y := C.N.apply_eq O.codes.Θ.cover.toAbove (by simp) m
  let a (s : ℝ) := T.second.const (T.first.act (C.Z.real s) (T.first.old Y))
  let b (s : ℝ) := T.second.act (C.Z.real s) (T.second.old Y)
  have ea (s) : a s = T.second.const (T.first.old (flowed s Y)) := by simp only [a, T.first.act_original _ (C.N.le m), act]
  have eb (s) : b s = T.second.old (flowed s Y) := by simp only [b, T.second.act_original _ (C.N.le m), act]
  have pos : 0 < exc (A.emb (a 0)) (A.emb (b 0)) := by
    rw [Emb.excess_hom_eq]
    refine (exc_nonneg ..).lt_of_ne' fun z => moves ?_
    have : a 0 = b 0 := eq_of_le_of_rk_le (excess_eq_zero₂.1 z) (by rw [ea, eb, Emb.rk_eq, T.first.old.rk_eq (C.N.le (mem _)), T.second.old.rk_eq (C.N.le (mem _))])
    have zero : b 0 = T.second.old Y := by simp [b, Action.one_apply]
    rw [← dist_eq_zero, ← T.second.old.dist_eq (C.N.le (mem _)) (C.N.le m), dist_eq_zero, ← eb]
    change T.second.act _ _ = _
    rw [← zero, ← this]; exact T.second.act_const ..
  obtain ⟨θ₁, p₁, start⟩ := ((eventually_gt_atTop 0).and ((tendsto_excMod_atTop (A.emb (a 0)) (A.emb (b 0))).eventually_const_lt (half_lt_self pos))).exists
  obtain ⟨r, pr, swift⟩ := swift _ (half_pos pos)
  generalize exc (A.emb (a 0)) (A.emb (b 0)) / 2 = ε at start swift
  refine Folding.eq_exp (H := fun s θ => ε < excMod θ (A.emb (a s)) (A.emb (b s))) pc pr p₁ (fun s θ p => ?_) start fun s θ p l => not_lt.1 fun lt => ?_
  · have x : a (s + t) = g (a s) := .trans (by simp only [a, C.Z.real_add, Action.mul_apply]; rfl) congr($h.const _).symm
    have y : b (s + t) = g (b s) := by rw [eb s, h.old (C.N.le (mem _)), ← T.second.act_original _ (C.N.le (mem _)), ← eb]; simp only [b, C.Z.real_add, Action.mul_apply]
    rw [x, y]; exact iff_of_eq (congrArg _ (Folding.excMod_of_test (x := A.emb.comp g) p (mul_pos p pc) (e p) ..))
  have c₁ : Continuous fun s => A.emb (a s) := A.emb.continuous.comp (T.second.const.continuous.comp ((T.first.act.continuous _).comp (by fun_prop)))
  have c₂ : Continuous fun s => A.emb (b s) := A.emb.continuous.comp ((T.second.act.continuous _).comp (by fun_prop))
  obtain ⟨q, l, lt⟩ := Rat.denseRange_cast.exists_mem_open ((isOpen_lt (f := fun _ => ε) continuous_const (Folding.continuous_excMod p c₁ c₂)).and
    (isOpen_lt (f := fun _ => θ) (g := fun s => r * Real.exp s) continuous_const (by fun_prop))) ⟨s, l, lt⟩
  refine l.not_ge ((excMod_mono _ _ lt.le p).trans ?_)
  rw [ea, eb]; exact A.excMod_le (mem _) (by positivity) (swift q _ A.G.splits.pos A.G.lines)

end SteinbergForms.Canonical.Approach
