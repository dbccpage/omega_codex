import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.ConstantDegree

noncomputable section

namespace SteinbergRankThree.Hodge.Untwist
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Filter Topology Family Riemann Variety
open RankTwoForms.Slopes (small exists_small exists_away)
open Pads (Step)

variable {Ω : Lin} [Tensor Ω]

def knife (E : Sys Ω) : Ω.Sub Unit := E.source ⊓ E.kernel

theorem rk_knife (E : Sys Ω) : rk (knife E) = E.size - E.rank := by rw [Sys.rank, excess_eq_rank_sub_rank_inf₂, Sys.size, sub_sub_cancel, knife]

variable [Complete Ω] {V : Variety Ω} {ξ ζ : V.Cl} {δ e ε θ κ σ v w x y Λ : ℝ}

theorem exists_inverse_of_step {E P S X : Sys Ω} (h : Step V.const E δ X S) (n : Nef ξ) (x : V.Finite X) (f : V.Finite E) (p : V.Finite P) (near : δ ≤ θ * X.rank)
    (spans : (E.size - E.rank - θ) * X.rank + δ ≤ S.rank) (low : ∀ T : Sys Ω, T.IsSub V.const (X * E) → T.rank ≤ δ → ξ ⬝ V.chern T ≤ e * X.rank) :
    ∃ N B B' T T', sys N B = P * X ∧ V.Completes ξ N B B' ∧ Indep (knife E) B' ∧ Inverse ξ B' (knife E) T T' (θ * (1 - rk B')) (e * (1 - rk B')) := by
  obtain ⟨M, A, R, q, i, -, -, m, a, rfl⟩ := X.exists_apart₄ E.source E.kernel ⊥ ⊥
  rw [← compl_compl R] at q i
  obtain ⟨C, c, l, s, rfl⟩ := h.realise m a q i rfl E.sys_source.symm
  have eq := sys_mul m a q i; have k : On Rᶜᶜ (knife E) := Class.inf _ q i
  rw [E.sys_source] at eq
  replace low := low _ (eq ▸ Sys.isSub_sys c l _) (by rwa [Sys.rank_sys])
  have trim : C ⊓ (A ⊔ knife E) = _ := Pads.inf_sup_trim a q i (l.trans inf_le_right)
  rw [chern_subsystem (eq ▸ x.mul f) c l, ← trim] at low
  rw [← excess_self_inf₃, ← trim, excess_self_inf₃] at s
  simp only [Sys.rank_sys, ← rk_knife] at near spans low
  replace l := l.trans inf_le_left
  refine exists_inverse n x p (.of_finite (by rwa [E.sys_source])) m a k c l (s.trans near) ?_ low
  have le : exc C (A ⊔ M ⊓ knife E) ≤ δ := by
    have := kernel_inf_sup m a (On _).top k
    grw [← s, ← excess_inf_right_of_le₂ l (A ⊔ knife E)]; clear * - this; exact excess_mono₃ le_rfl (by order)
  have swap := excess_sup_eq_add₅ C A (M ⊓ knife E)
  rw [sup_comm, excess_sup_eq_add₅, excess_inf_eq_mul_rk₂ m a k, sup_comm] at swap
  linarith

theorem _root_.SteinbergRankThree.Hodge.Variety.Inverse.tilted {A K S S' : Ω.Sub Unit} (h : Inverse ξ A K S S' (θ * (1 - rk A)) (e * (1 - rk A))) (n : Nef ξ) (a : V.Sheaf A)
    (i : Indep K A) (r : 0 < 1 - rk A) (l : ξ ⬝ V.poles A ≤ (1 - rk A) * v) (w0 : 0 ≤ w) (t : Tilted ξ w w x K) (le : y + ξ ⬝ V.poles K + e + 2 * w * θ ≤ 2 * x) :
    Tilted ξ w v y K := fun X s => by
  have key {X} (s : V.Sheaf X) (le : X ≤ K) (j : Indep X A) : x - e - 2 * w * θ ≤ ξ ⬝ V.poles X + v * exc K X := by
    have p := t.le_poles n w0 w0 h.knife a i.symm ((s.sup a).sup h.sheaf) (by order) (by have := h.inside; order)
    have q := poles_submod n (s.sup a) h.sheaf
    have := sub_nonneg.2 (rk_mono le)
    rw [poles_sup s a j, dot_add, dot_smul, dot_smul] at q
    rw [excess_of_ge₂ le, ← mul_le_mul_iff_right₀ r]
    linear_combination p + q + w * h.excess_sup_le_add_self (le_sup_right (a := X)) + h.height + poles_nonneg n ((X ⊔ A) ⊓ S') + (rk K - rk X) * l
  obtain ⟨g, fix, j⟩ := exists_away i (X ⊓ K)
  have lo := key ((s.inf h.knife).perm g) (((perm g).mono inf_le_right).trans fix.le) j
  have hi := t _ (s.sup h.knife)
  rw [show exc K (perm g (X ⊓ K)) = exc K X by rw [← excess_inf_self₂ K X, ← (perm g).excess_hom_eq K (X ⊓ K), fix], poles_perm] at lo
  rw [excess_sup_left_of_le le_rfl, excess_eq_zero₂.2 le_sup_right] at hi
  linarith [poles_submod n s h.knife]

variable (𝓕 : Family V) (u : ℕ → ℕ) {E G X Y : ℕ → Sys Ω}

def Inside (ξ : V.Cl) (X : ℕ → Sys Ω) : Prop := ∃ Y ζ σ, 0 < σ ∧ Exact 𝓕 u ξ Y ζ ∧ 𝓕.HasShare X Y σ

variable {𝓕 u}

theorem Exact.inside (h : Exact 𝓕 u ξ X ζ) : Inside 𝓕 u ξ X := ⟨_, _, _, one_pos, h, .refl h.rational.over⟩

theorem Inside.rational : Inside 𝓕 u ξ X → 𝓕.Rational X | ⟨_, _, _, p, h, s⟩ => s.rational h.rational p

theorem Inside.mul : Inside 𝓕 u ξ X → Inside 𝓕 u ξ Y → Inside 𝓕 u ξ (X * Y)
  | ⟨_, _, _, p, h, s⟩, ⟨_, _, _, q, k, t⟩ => ⟨_, _, _, mul_pos p q, h.mul k, s.mul t h.rational.over⟩

theorem Inside.pow (h : Inside 𝓕 u ξ X) : ∀ j : ℕ, Inside 𝓕 u ξ (X ^ j)
  | 0 => let ⟨_, _, _, _, h, _⟩ := h; by simpa [Pi.one_def] using (Exact.pow (ξ := ξ) h.unit .one).inside
  | j + 1 => pow_succ X j ▸ (h.pow j).mul h

theorem Inside.finite (h : Inside 𝓕 u ξ X) : ∀ᶠ n in 𝓕.𝒰, V.Finite (X n) := by
  obtain ⟨_, _, _, p, h, s⟩ := h
  filter_upwards [h.finite, s.sub, s.over h.rational.over p] with n f s o using f.of_isSub s o.pos

namespace Exact
variable (h : Exact 𝓕 u ξ E ζ) (s : Steady ξ) (nef : Nef ξ) (ratio : ∀ᶠ n in 𝓕.𝒰, (E n).rank = (1 - κ) * (E n).size)
include h s nef ratio

theorem eventually_inverse (x : Inside 𝓕 u ξ X) (g : Generates 𝓕 E X σ) (θ0 : 0 < θ) (lt : κ - σ < θ) (e : 0 < ε) : ∀ᶠ n in 𝓕.𝒰, ∀ P, V.Finite P →
    ∃ N B B' T T', sys N B = P * X n ∧ V.Completes ξ N B B' ∧ Indep (knife (E n)) B' ∧
      Inverse ξ B' (knife (E n)) T T' (θ * (E n).size * (1 - rk B')) (ε * 𝓕.unit n * (E n).size * (1 - rk B')) := by
  have ⟨Y, _, ρ, p, y, sub⟩ := x
  obtain ⟨w, firm⟩ := (y.mul h).exists_eventually_isNearlyMinimalKernel s nef (ε := ε * ρ / 4) (by positivity)
  obtain ⟨δ, d, d₁, d₂, d₃⟩ := exists_small ((small (·) θ0).and ((small (ε := θ) (κ - σ + 2 * ·) (by simpa)).and (small (w * ·) (ε := ε / 2))))
  filter_upwards [g δ d, firm, ratio, x.finite, y.finite, h.finite, sub.sub, sub.share.eventually_const_le (half_lt_self p)]
    with n ⟨S, c, l⟩ firm ratio x y f sub share P q
  have := x.over.pos; have := y.over.pos; have := size_pos f.over; have := 𝓕.unit_pos n
  rw [le_div_iff₀ y.over.pos] at share
  refine exists_inverse_of_step c nef x f q (by linear_combination (X n).rank * (E n).size * d₁)
    (by linear_combination l + (X n).rank * ((E n).size * d₂ - ratio)) fun T t le => ?_
  grw [firm.chern_le nef (y.mul f) (t.trans (sub.mul_right f.over.source)), le, Pi.mul_apply, Sys.rank_mul, (E n).rank_le_size]
  linear_combination 𝓕.unit n * (E n).size * (ε / 2 * share + (X n).rank * d₃)

variable (g : Inside 𝓕 u ξ G) (serre : Generates 𝓕 E G κ) (degree : ∀ᶠ n in 𝓕.𝒰, ξ ⬝ V.cls (G n) ≤ v * 𝓕.unit n)
include g serre degree

theorem eventually_tilted (lt : κ * y < (1 - κ) * (ξ ⬝ ζ)) : ∀ᶠ n in 𝓕.𝒰, ∃ w ≥ 0, Tilted ξ w (v * 𝓕.unit n) (rk (knife (E n)) * (y * 𝓕.unit n)) (knife (E n)) := by
  obtain ⟨ε, e, le⟩ := exists_small (small (ε := (1 - κ) * (ξ ⬝ ζ)) (fun ε => κ * y + (5 - 3 * κ) * ε) (by simpa))
  obtain ⟨w, firm⟩ := h.exists_eventually_isNearlyMinimalKernel s nef e
  obtain ⟨θ, θ0, θ1⟩ := exists_small (small (ε := ε) (2 * w * ·))
  filter_upwards [h.eventually_inverse s nef ratio g serre θ0 (by simpa) e, firm, h.le_dot s e, degree, ratio, g.finite, h.finite]
    with n inv firm low degree ratio g f
  obtain ⟨N, B, B', T, T', eq, c, i, inv⟩ := inv 1 .one
  have r : 1 - rk B' = (G n).rank := by rw [c.rank, ← Sys.rank_sys, eq, one_mul]
  have := g.over.pos; have := f.over.pos; have := size_pos f.over; have := 𝓕.unit_pos n
  refine ⟨w * 𝓕.unit n, by positivity, inv.tilted nef c.sheaf i (r ▸ g.over.pos) (by grw [c.height, eq, one_mul, chern, dot_smul, degree, r]) (by positivity)
    (firm _ _ (E n).sys_source) ?_⟩
  rw [rk_knife, knife, ← chern_eq_poles_of_finite (by rwa [Sys.sys_source]), Sys.sys_source, chern, dot_smul]
  linear_combination (norm := (rw [ratio]; apply le_of_eq; ring)) (E n).rank * low + 𝓕.unit n * (E n).size * (le + θ1)

theorem eventually_raisesSlopes_quotient (x : Inside 𝓕 u ξ X) (cut : Generates 𝓕 E X ((1 - δ) * κ)) (κ0 : 0 < κ) (v0 : 0 ≤ v) (d : 0 < δ) (e : 0 < ε)
    (lt : κ * (y - ε) < (1 - κ) * (ξ ⬝ ζ)) (le : (4 * v + 8 * Λ) * δ ≤ ε) : ∀ᶠ n in 𝓕.𝒰, ∀ P, V.Finite P →
      ∃ M A A', sys M A = P * X n ∧ V.Completes ξ M A A' ∧ RaisesSlopes ξ A' (y * 𝓕.unit n) (Λ * 𝓕.unit n) (3 * (ε * 𝓕.unit n)) := by
  filter_upwards [h.eventually_inverse s nef ratio x cut (θ := 2 * δ * κ) (by positivity) (by linarith [mul_pos d κ0]) (mul_pos e κ0),
    h.eventually_tilted s nef ratio g serre degree lt, ratio, h.rational.over] with n inv ⟨w, w0, t⟩ ratio o P p
  obtain ⟨N, B, B', T, T', eq, c, i, inv⟩ := inv P p
  have r : rk (knife (E n)) = κ * (E n).size := by rw [rk_knife]; linarith
  have := size_pos o; have := 𝓕.unit_pos n; have := c.rank ▸ exc_nonneg N B
  refine ⟨N, B, B', eq, c, inv.raisesSlopes_quotient nef c.sheaf.field i (by rw [r]; positivity) w0 (by positivity) (sub_mul y ε _ ▸ t) (by positivity) ?_⟩
  rw [r]
  linear_combination κ * 𝓕.unit n * (E n).size * (1 - rk B') * le

end Exact
end SteinbergRankThree.Hodge.Untwist
