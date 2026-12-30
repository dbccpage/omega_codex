import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.DisjointDivisors
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.StagesAndLimit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.SectionAlgebra

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Rules Filter Topology Stage
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [Finite ι] {W : Stages c U I} {𝒰 : Ultrafilter I} {X : W.Family ι}

theorem Stages.Best.le_of_le {x} (h : W.Best 𝒰 X x) {f g d e : I → ℝ} {u v b : ℝ} (hf : Tendsto f 𝒰 (𝓝 u)) (hg : Tendsto g 𝒰 (𝓝 v))
    {z} (hd : Tendsto d 𝒰 (𝓝 z)) (zero : z = 0) (he : ∀ η > 0, ∀ᶠ n in 𝒰, e n ≤ η)
    (l : ∀ᶠ n in 𝒰, ∀ t, f n ≤ g n + (W n).price x (X n) t + (|t| + |b|) * (d n + e n)) : u ≤ v := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨t, k⟩ := h _ (half_pos p)
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos p) (|t| + |b|)
  have := le_of_tendsto_of_tendsto hf ((hg.add_const (ε / 2)).add ((hd.add_const η).const_mul (|t| + |b|))) <| by
    filter_upwards [l, k, he η q] with n l k m
    grw [l t, k, m]
  rw [zero, zero_add] at this; linarith

namespace Master.Realises
variable [c.spectrum.Growth] [FiniteDimensional ℝ U] {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N] {k : Type} [Field k] [Module k L.M] [Scalars k L]
  [c.C.toClass.HasScalars k] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {F : FlatSheaf k U K} {M : Master W} {Λ : W.Limit 𝒰 k K} {A a a' b m : ℝ}
  {G : F.Untwisted M.x N A} {Y Y' : K.Sub ι} {v : U} {φ : N}

private theorem free (a i j) : (M.spot i j).Free (M.first A i j) a := fun k m => by
  obtain ⟨l, -, e⟩ := Finset.mem_image.1 m; omega

variable (G) in
include G in
private theorem safe (s : F.Safe M.x A a m Y) (l : a' ∈ Set.Icc (a - m) (a + m)) :
    a' ≤ A ∧ F.h0 M.x Y ⊤ (a' - A) = 0 ∧ F.h0 M.x ⊥ Y a' = a' * rk Y - F.ht M.x Y :=
  have le := l.2.trans s.le'
  ⟨le, F.h0_eq_zero (F.isBundleQuotientAlong_top s.fin) s.h0 (by linarith [l.2]), (G.rk_Ψ s.fin le).symm.trans (G.rk_Ψ_eq s.fin le (F.h1_eq_zero (F.isBundleQuotientAlong_bot s.fin) s.h1 l.1))⟩

variable (g : Λ.Gives F) (d : M.HasDegree (M.first A) A)
include g d

variable (G) in
include G in
private theorem exists_best (s : F.Safe M.x A a m Y) (q : Corners U N) (l : ∀ a' ∈ [q.a₀, q.a₁, q.a₂, q.a₃], a' ∈ Set.Icc (a - m) (a + m)) :
    ∃ X, Λ.To X Y ∧ W.Fin X ∧ W.Best 𝒰 X M.x ∧
      ∀ η > 0, ∀ᶠ i in M.ultra 𝒰, (M.stages N (M.first A) i).sum (fun j => (M.spot i j).slack (M.first A i j) (X i.1 j) q) ≤ η := by
  obtain ⟨X, t, f, b⟩ := g.exists_best_at s.fin
  refine ⟨X, t, f, b, fun _ => d.eventually_le_of_below G.pos (d.below_slack q f) ?_⟩
  have h := g.tendsto_h0 Λ.to_bot t W.fin_bot f g.neutral.best_bot b fun n j => (f.has n j).bot_le
  simp only [sum_add, sum_sub]
  refine (((h q.a₀).sub (h q.a₁)).sub (h q.a₂) |>.add (h q.a₃)).trans_eq (congrArg _ ?_)
  have e a' m := (safe G s (l a' m)).2.2
  rw [e q.a₀ (by simp), e q.a₁ (by simp), e q.a₂ (by simp), e q.a₃ (by simp)]
  linear_combination rk Y * (q.width₃ - q.width₁ - q.width₂)

theorem h1_twist (R : M.Realises Λ G.toValues A) (room : Room φ.1 m) (s : F.Safe M.x A a m Y) (fin : F.Fin v Y)
    (h : ∀ a' ∈ Set.Icc (a - m) (a + m), G.sheaf.h1 (v, 0) ⊥ (G.Ψ a' Y) b = 0) : G.sheaf.h1 (v, φ) ⊥ (G.Ψ a Y) (b + m) = 0 := by
  obtain ⟨u, dis, u'⟩ := room.2
  obtain ⟨⟨d₁, c₁, μ₁, ν₁⟩, d₂, c₂, μ₂, ν₂⟩ := Bool.forall_bool.1 u'
  have p₁ := d₁.profile.mass_nonneg; have p₂ := d₂.profile.mass_nonneg
  let q : Corners U N := ⟨_, _, a, a - mass (u false), a - mass (u true), a - (mass (u false) + mass (u true)), v, φ, 0, -φ, d₁, d₂, dis,
    by ring, by ring, by ring, by simp [c₁], by simp [c₂], by simp [c₁, c₂]⟩
  have l : ∀ a' ∈ [q.a₀, q.a₁, q.a₂, q.a₃], a' ∈ Set.Icc (a - m) (a + m) := by simp only [q]; grind
  obtain ⟨X, t, f, best, slack⟩ := exists_best G g d s q l
  have sub a' (m : a' ∈ [q.a₀, q.a₁, q.a₂, q.a₃]) φ : G.sheaf.IsBundleQuotientAlong (v, φ) ⊥ (G.Ψ a' Y) :=
    G.sheaf.isBundleQuotientAlong_bot (G.fin_Ψ φ s.fin fin (safe G s (l a' m)).1 (safe G s (l a' m)).2.1)
  have rep a' m φ := (R.gives_exact a').exists_best_at (sub a' m φ).2
  have near a' m := R.exact_Ψ t f best (safe G s (l a' m)).1
  have lim {a' p E} {Y : G.lin.Sub ι} (t : (R.exact a').To E Y) f b := (R.gives_exact a').tendsto_h1 (x := p) (R.exact a').to_bot t (Stages.fin_bot _) f
    (R.gives_exact a').neutral.best_bot b fun n j => (t.has.has n j).bot_le
  obtain ⟨E, t₀, f₀, b₀⟩ := rep q.a₀ (by simp) φ
  obtain ⟨E₁, t₁, f₁, b₁⟩ := rep q.a₁ (by simp) 0
  obtain ⟨E₂, t₂, f₂, b₂⟩ := rep q.a₂ (by simp) 0
  have := b₀.le_of_le (b := b + m) (lim t₀ f₀ b₀ (b + m)) ((lim t₁ f₁ b₁ (b + m - comass q.ξ₁)).add (lim t₂ f₂ b₂ (b + m - comass q.ξ₂)))
    (((t₀.dist_zero (near _ (by simp))).add (t₁.dist_zero (near _ (by simp)))).add (t₂.dist_zero (near _ (by simp)))) (by simp) slack <|
    (d.fits q free).mono fun i n t => by
      have := (M.stages N (M.first A) i).sum_le fun j => (n j).h1_le ((M.round i.1 j).kappaMap M.x) (M.has_spot f.1 i j) (f.fin ..)
        (f₀.piece i j) (f₁.piece i j) (f₂.piece i j) t (b + m)
      simp only [sum_add, sum_const_mul] at this
      exact this
  rw [G.sheaf.h1_eq_zero (sub q.a₁ (by simp) 0) (h _ (l _ (by simp))) (by simp only [q]; linarith),
    G.sheaf.h1_eq_zero (sub q.a₂ (by simp) 0) (h _ (l _ (by simp))) (by simp only [q]; linarith), add_zero] at this
  exact this.antisymm (G.sheaf.h1_nonneg (sub q.a₀ (by simp) φ) _)

theorem h0_twist (R : M.Realises Λ G.toValues A) (room : Room φ.1 m) (s' : F.Safe M.x A a m Y') (s : F.Safe M.x A a m Y) (le : Y' ≤ Y)
    (fin' : F.Fin v Y') (fin : F.Fin v Y) (h : ∀ a' ∈ Set.Icc (a - m) (a + m), G.sheaf.h0 (v, 0) (G.Φ Y' ⊔ G.Ψ a' Y) ⊤ b = 0) :
    G.sheaf.h0 (v, φ) (G.Φ Y' ⊔ G.Ψ a Y) ⊤ (b - m) = 0 := by
  obtain ⟨u, dis, u'⟩ := room.1
  obtain ⟨⟨d₁, c₁, μ₁, ν₁⟩, d₂, c₂, μ₂, ν₂⟩ := Bool.forall_bool.1 u'
  have p₁ := d₁.profile.mass_nonneg; have p₂ := d₂.profile.mass_nonneg
  let q : Corners U N := ⟨_, _, a + (mass (u false) + mass (u true)), a + mass (u true), a + mass (u false), a, v, -φ, 0, φ, d₁, d₂, dis,
    by ring, by ring, by ring, by simp [c₁], by simp [c₂], by simp [c₁, c₂]⟩
  have l : ∀ a' ∈ [q.a₀, q.a₁, q.a₂, q.a₃], a' ∈ Set.Icc (a - m) (a + m) := by simp only [q]; grind
  obtain ⟨X, t, f, best, slack⟩ := exists_best G g d s q l
  obtain ⟨X', t'⟩ := Λ.exists_to Y'
  have sub a' (m : a' ∈ [q.a₀, q.a₁, q.a₂, q.a₃]) φ : G.sheaf.IsBundleQuotientAlong (v, φ) (G.Φ Y' ⊔ G.Ψ a' Y) ⊤ :=
    G.sheaf.isBundleQuotientAlong_top (Class.sup _ (G.fin_Φ φ fin') (G.fin_Ψ φ s.fin fin (safe G s (l a' m)).1 (safe G s (l a' m)).2.1))
  have rep a' m φ := (R.gives_exact a').exists_best_at (sub a' m φ).1
  have sec a' m := R.exact_Ψ t f best (safe G s (l a' m)).1
  have near a' m := (R.exact_Φ a' t').sup (sec a' m)
  have r a' m := (sec a' m).tendsto_excess₂ (R.exact_Φ a' t')
  have affine a' (m : a' ∈ [q.a₀, q.a₁, q.a₂, q.a₃]) : A * exc (G.Ψ a' Y) (G.Φ Y') = a' * rk Y - F.ht M.x Y - (a' * rk Y' - F.ht M.x Y') := by
    obtain ⟨u, z, e'⟩ := safe G s' (l a' m)
    rw [← e', ← (safe G s (l a' m)).2.2, ← G.rk_Ψ s.fin u, ← G.rk_Ψ s'.fin u, ← mul_sub, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
    congr 3
    have := G.Ψ_inf (a := a') Y Y'
    rw [inf_eq_right.2 le] at this
    rw [this, G.Ψ_eq s'.fin u z, inf_left_comm, inf_eq_left.2 (show G.Ψ a' Y ≤ (G.T a').pow ι from inf_le_right), inf_comm]
  have lim {a' p E} {Y : G.lin.Sub ι} (t : (R.exact a').To E Y) f b := (R.gives_exact a').tendsto_h0 (x := p) t (R.exact a').to_top f (Stages.fin_top _) b
    (R.gives_exact a').neutral.best_top fun n j => (t.has.has n j).le_top
  obtain ⟨E, t₃, f₃, b₃⟩ := rep q.a₃ (by simp) φ
  obtain ⟨E₁, t₁, f₁, b₁⟩ := rep q.a₁ (by simp) 0
  obtain ⟨E₂, t₂, f₂, b₂⟩ := rep q.a₂ (by simp) 0
  have := b₃.le_of_le (b := b - m) (lim t₃ f₃ b₃ (b - m)) ((lim t₁ f₁ b₁ (b - m + comass q.ξ₂)).add (lim t₂ f₂ b₂ (b - m + comass q.ξ₁)))
    ((((t₃.dist_zero (near _ (by simp))).add (t₁.dist_zero (near _ (by simp)))).add (t₂.dist_zero (near _ (by simp)))).add
      ((((r q.a₁ (by simp)).add (r q.a₂ (by simp))).sub (r q.a₃ (by simp))).sub (r q.a₀ (by simp))))
    (mul_left_cancel₀ G.pos.ne' (by linear_combination affine q.a₁ (by simp) + affine q.a₂ (by simp) - affine q.a₃ (by simp) - affine q.a₀ (by simp) +
      (rk Y - rk Y') * (q.width₁ + q.width₂ - q.width₃))) slack <|
    (d.fits q free).mono fun i n t => by
      have := (M.stages N (M.first A) i).sum_le fun j => (n j).h0_le ((M.round i.1 j).kappaMap M.x) (M.has_spot f.1 i j) (f.fin ..) (M.has_spot t'.has i j)
        (f₃.piece i j) (f₁.piece i j) (f₂.piece i j) t (b - m)
      simp only [sum_add, sum_sub, sum_const_mul] at this
      exact this
  rw [G.sheaf.h0_eq_zero (sub q.a₁ (by simp) 0) (h _ (l _ (by simp))) (by simp only [q]; linarith),
    G.sheaf.h0_eq_zero (sub q.a₂ (by simp) 0) (h _ (l _ (by simp))) (by simp only [q]; linarith), add_zero] at this
  exact this.antisymm (G.sheaf.h0_nonneg (sub q.a₃ (by simp) φ) _)

end Master.Realises
end GaussianFoundations.Points.Construction.Flat
