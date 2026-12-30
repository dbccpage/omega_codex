import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Degrees.Twist

namespace SteinbergRankThree.Descent.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology RankTwoForms.Slopes
variable {L : Lin} [Tensor L] {k : SubField L} {κ : Type} [Finite κ] {Φ : L.Sub (κ ⊕ Unit)} {Z : L.Sub κ} {r v m : ℝ}

noncomputable def spread (Φ : L.Sub (κ ⊕ Unit)) (G : L.Sub Unit) : L.Sub κ := pack (packAlong κ Φ) ((unpack Φ G).left κ)

section
variable (p : IsPacking Φ) (X Y : L.Sub Unit)
include p

theorem rk_spread : rk (spread Φ X) = Nat.card κ * rk X := by
  rw [spread, ← (p.along κ).rk_unpack, (p.along κ).unpack_pack, inf_eq_left.2, rk_left, p.packs.rk_unpack]
  exact fun x m => Lin.Sub.mem_pow.2 fun i => Lin.Sub.mem_pow.1 (p.packs.unpack_le X (mem_left.1 m i.2)) i.1

omit [Tensor L] in
theorem spread_inf : spread Φ (X ⊓ Y) = spread Φ X ⊓ spread Φ Y := by simp only [spread, p.packs.unpack_inf, left_inf, (p.along κ).pack_inf]

theorem excess_spread₂ : exc (spread Φ X) (spread Φ Y) = Nat.card κ * exc X Y := by simp only [excess_eq_rank_sub_rank_inf₂, ← spread_inf p, rk_spread p, mul_sub]

theorem spread_sup : spread Φ (X ⊔ Y) = spread Φ X ⊔ spread Φ Y := by
  have l : spread Φ X ⊔ spread Φ Y ≤ spread Φ (X ⊔ Y) := (Monotone.of_map_inf (spread_inf p)).le_map_sup X Y
  refine le_antisymm (excess_eq_zero₂.1 ?_) l
  have := rk_sup_add_inf (spread Φ X) (spread Φ Y)
  simp only [excess_of_ge₂ l, ← spread_inf p, rk_spread p] at this ⊢
  linear_combination (Nat.card κ : ℝ) * rk_sup_add_inf X Y - this

theorem spread_pack (i : Indep Z Φ) : spread Φ (pack Φ Z) = Z := by
  rw [spread, p.packs.unpack_pack, left_inf, show ((packBase Φ).pow κ).left κ = (packBase Φ).pow _ by ext; simpa using forall_comm,
    (p.along κ).pack_inf_base, p.pack_left i]

end

theorem exists_skew [Degrees L] (z : Bdl Z) (g : SlopesGe 0 ⊥ Z (-v)) (l : m < ht Z) : ∃ u > 0, ∀ X, Bdl X → m ≤ ht X + u * exc X Z + v * exc Z X :=
  (exists_steep Z l).imp fun u => And.imp_right fun h X x => by
    have := h _ (Class.sup _ z x)
    rw [dist_comm, dist_of_le le_sup_left] at this
    rw [excess_eq_rank_sub_rank_inf₂ Z, exc, sup_comm]
    linear_combination this + ht_sup_add_inf z x + slopesGe_zero.1 g _ (Class.inf _ z x) bot_le inf_le_left

namespace Preheight
variable (P : Preheight k)

structure IsDilation (σ : SitedFieldEmbedding L L) (r : ℝ) : Prop where
  fin {X : L.Sub Unit} : P.fin X → P.fin (σ X)
  onto {Y : L.Sub Unit} : P.fin Y → ∃ X, P.fin X ∧ σ X = Y
  c_eq {X} : P.fin X → P.c (σ X) = r * P.c X

namespace Computes
variable {P} [Complete L] [Degrees L] (H : P.Computes)
include H

theorem tilted_iff {σ u} (h : P.IsDilation σ r) (p : 0 < r) (Y : L.Sub Unit) :
    (∀ X, Bdl X → r * m ≤ ht X + r * u * exc X (σ Y) + r * v * exc (σ Y) X) ↔ ∀ X, Bdl X → m ≤ ht X + u * exc X Y + v * exc Y X := by
  have key (m u v) (Y : L.Sub Unit) : (∀ X, Bdl X → m ≤ ht X + u * exc X Y + v * exc Y X) ↔ ∀ X, P.fin X → m ≤ P.c X + (u * exc X Y + v * exc Y X) := by
    simp only [add_assoc]; exact ⟨fun h X x => H.ht_eq x ▸ h X (H.bundle_of_finite x), fun h X => H.le_add (by fun_prop) h⟩
  have e {X} (x : P.fin X) : r * m ≤ P.c (σ X) + (r * u * exc (σ X) (σ Y) + r * v * exc (σ Y) (σ X)) ↔ m ≤ P.c X + (u * exc X Y + v * exc Y X) := by
    simp [h.c_eq x, mul_assoc, ← mul_add, p]
  rw [key, key]
  exact ⟨fun t X x => (e x).1 (t _ (h.fin x)), fun t Z z => by obtain ⟨X, x, rfl⟩ := h.onto z; exact (e x).2 (t X x)⟩

theorem fine (h : P.HasPads) (flow : ∀ r > 0, ∃ σ, P.IsDilation σ r) : Fine {X | P.fin X} where
  bdl := H.bundle_of_finite
  perm g := P.fin_perm g
  sup := Class.sup _
  ht_sup x y i := by rw [H.ht_eq x, H.ht_eq y, H.ht_eq (Class.sup _ x y), P.sup x y i]
  small {s ε} p e := by
    obtain ⟨A, -, a, r, -, -, -, t, -⟩ := h (Class.bot _) two_pos one_pos one_pos
    have := t (Y := ⊥) (u := 0) (v := 0) (m := 0) (by simp) (by simp) (by simp) (by simp [P.cost.nonneg]) a le_rfl
    have z : 0 < P.c A := by linarith
    obtain ⟨u, u0, l⟩ := exists_steep (m := (1 - ε) * P.c A) A (by rw [H.ht_eq a]; nlinarith)
    obtain ⟨σ, d⟩ := flow (s / u) (by positivity)
    refine ⟨σ A, d.fin a, ?_⟩
    rw [H.ht_eq (d.fin a), d.c_eq a, mul_left_comm]
    refine ⟨by positivity, fun X le x => ?_⟩
    simpa [excess_eq_zero₂.2 le, u0.ne'] using (H.tilted_iff (m := (1 - ε) * P.c A) (u := u) (v := u) d (by positivity) A).2
      (fun X x => by linear_combination l X x + u * dist_eq_excess_add_excess X A) X x

theorem padded [Plenty k] (h : P.HasPads) (flow : ∀ r > 0, ∃ σ, P.IsDilation σ r) (div : ∀ D : L.Div, D = 0) : Padded k where
  div := div
  invariant := ⟨fun g _ b => (H.copy g _ b).1, fun g _ b => (H.copy g _ b).2, fun g D X => by simp [funext fun i => div (D i)]⟩
  neutral := H.neutral
  ht_sup_le := H.ht_sup_le
  fine := ⟨_, H.fine h flow⟩
  generates ι _ κ _ Z v y Λ ε R z g v0 l Λ0 e c := by
    obtain ⟨η, n, n₁, n₂, n₃⟩ := exists_small ((small (ε := ε) id e).and
      ((small (ε := ε) (Nat.card ι * ·) (by simpa)).and (small (ε := ε) (Nat.card κ * ·) (by simpa))))
    cases isEmpty_or_nonempty κ
    · have w (X : L.Sub κ) : X = ⊥ := le_bot_iff.1 fun _ _ => Lin.Sub.mem_bot.2 (Subsingleton.elim ..)
      obtain ⟨A, -, a, o, -⟩ := h.exists_off (Class.bot _) (v0.trans l) Λ0 n c
      exact ⟨A, ⊥, H.isTwist a Λ0.le n₁ n₂, o, by simp [w Z], k.bot, by simp [w Z, e, a.rk_lt.le]⟩
    obtain ⟨Φ, p, q, i⟩ := RankTwoForms.Hybrid.Narrow.exists_indep_packing P.cost.rich κ Z
    obtain ⟨T, t, oZ, oΦ⟩ := Site.exists_large ((eventually_on Z).and (eventually_on Φ))
    have pos : (0 : ℝ) < Nat.card κ := mod_cast Nat.card_pos
    have ⟨b, le⟩ := H.ht_pack_le z p q i
    obtain ⟨A, S, a, o, s, d⟩ := H.generates h b (fun m lt => by
      obtain ⟨u, u0, w⟩ := exists_skew z g ((lt_div_iff₀ pos).1 (lt.trans_le le))
      exact ⟨u, u0.le, by simpa only [mul_div_cancel_right₀ _ pos.ne'] using H.le_pack w u0.le v0.le p q i⟩)
      v0 l Λ0 n (c.union t) (On.inr (Class.pack _ oΦ oZ))
    refine ⟨A, spread Φ S, H.isTwist a Λ0.le n₁ n₂, On.compl o (disjoint_compl_right.mono_left Set.subset_union_left), On.indep_compl (On.inr oZ) o,
      Class.pack _ (Class.packAlong _ q) (Class.left _ (Class.unpack _ q s)), ?_⟩
    have j := On.indep_compl (On.inr oΦ) o
    have w := spread_pack p ((Apart Φ).pow j.symm : Indep (A.pow κ) Φ)
    rw [show pack Φ (A.pow κ) = A by simpa using p.packs.pack_pow j] at w
    rw [← w, ← spread_pack p i, ← spread_sup p, ← spread_sup p, dist_eq_excess_add_excess, excess_spread₂ p, excess_spread₂ p, ← mul_add, ← dist_eq_excess_add_excess]
    have := (sub_pos.2 a.rk_lt).le
    grw [d, ← n₃, mul_assoc]

end Computes
end Preheight
end SteinbergRankThree.Descent.Heights
