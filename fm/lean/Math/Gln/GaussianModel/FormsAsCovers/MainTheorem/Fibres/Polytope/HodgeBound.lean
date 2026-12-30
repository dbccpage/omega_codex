import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Polytope.Poles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open Filter Topology FormsAsCovers.Summit.Transport
open FormsAsCovers.Summit.Robustness.Hodge (reach)
open FormsAsCovers.Summit.Robustness.Polytopes (IsShtukas Thetas legs legs_nonneg)
open Grand.Limit (Divisors IsConvex)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {Z Z' A A' U U' Q Q' V W : P → ℝ} {c : ℝ}

variable (X Z U Q) in
structure IsWithin (W V : P → ℝ) : Prop where
  convex : IsConvex W ∧ IsConvex V
  inside : IsConvex (Q - W)
  le : W ⊔ 0 ≤ V
  poles : X.AtMost Z V W
  dom : ∃ K ≥ (0 : ℝ), IsConvex (K • U - V)

variable (X Z A U Q) in
def Exceeds : Prop := ∃ W V : ℕ → P → ℝ, X.ExcessTendstoZero Z atTop (fun _ => A) W ∧ ∀ k, IsWithin X Z U Q (W k) (V k)

namespace Exceeds

theorem convex : Exceeds X Z A U Q → IsConvex Q := fun ⟨_, _, _, h⟩ => ((h 0).inside.add (h 0).convex.1).congr (by simp)

theorem add : Exceeds X Z A U Q → Exceeds X Z A' U Q' → Exceeds X Z (A + A') U (Q + Q')
  | ⟨W, V, l, h⟩, ⟨W', V', l', k⟩ => ⟨W + W', V + V', l.add l', fun i => ⟨⟨(h i).1.1.add (k i).1.1, (h i).1.2.add (k i).1.2⟩,
    ((h i).2.add (k i).2).congr fun _ => by dsimp; ring, sup_le (add_le_add (le_sup_left.trans (h i).le) (le_sup_left.trans (k i).le))
      (add_nonneg (le_sup_right.trans (h i).le) (le_sup_right.trans (k i).le)), (h i).poles.add (k i).poles,
    let ⟨_, p, a⟩ := (h i).dom; let ⟨_, q, b⟩ := (k i).dom; ⟨_, add_nonneg p q, (a.add b).congr fun _ => by dsimp; ring⟩⟩⟩

theorem smul (z : 0 ≤ c) : Exceeds X Z A U Q → Exceeds X Z (c • A) U (c • Q)
  | ⟨W, V, l, h⟩ => ⟨c • W, c • V, l.smul z, fun i => ⟨⟨(h i).1.1.const_mul z, (h i).1.2.const_mul z⟩, ((h i).2.const_mul z).congr fun _ => by dsimp; ring,
    sup_le (smul_le_smul_of_nonneg_left (le_sup_left.trans (h i).le) z) (smul_nonneg z (le_sup_right.trans (h i).le)), (h i).poles.smul z,
    let ⟨_, p, a⟩ := (h i).dom; ⟨_, mul_nonneg z p, (a.const_mul z).congr fun _ => by dsimp; ring⟩⟩⟩

theorem mono (le : X.AtMost Z A' A) : Exceeds X Z A U Q → Exceeds X Z A' U Q := fun ⟨W, V, l, h⟩ => ⟨W, V, (le.late _).trans l, h⟩

theorem base (k : X.Negligible Z' Z) (z : 0 ≤ Z) (z' : 0 ≤ Z') : Exceeds X Z A U Q → Exceeds X Z' A U Q
  | ⟨W, V, l, h⟩ => ⟨W, V, l.base k z z', fun i => { h i with poles := (h i).poles.base k z z' }⟩

theorem pull {σ : P' → P} (h : Exceeds X Z A U Q) (f : X.Hom X' (· ∘ σ)) : Exceeds X' (Z ∘ σ) (A ∘ σ) (U ∘ σ) (Q ∘ σ) := by
  obtain ⟨W, V, l, h⟩ := h
  have up {u : P → ℝ} (c : IsConvex u) : IsConvex (u ∘ σ) := f.isPull.convex c
  refine ⟨fun i => W i ∘ σ, fun i => V i ∘ σ, (l.pull f :), fun i => ?_⟩
  obtain ⟨⟨a, b⟩, inside, le, poles, K, z, dom⟩ := h i
  exact ⟨⟨up a, up b⟩, (up inside :), fun p => le (σ p), (poles.pull f :), K, z, (up dom :)⟩

theorem more (z : 0 ≤ c) (dom : IsConvex (c • U' - U)) : Exceeds X Z A U Q → Exceeds X Z A U' Q
  | ⟨W, V, l, h⟩ => ⟨W, V, l, fun i =>
    { h i with dom := let ⟨_, p, a⟩ := (h i).dom; ⟨_, mul_nonneg p z, (a.add (dom.const_mul p)).congr fun _ => by dsimp; ring⟩ }⟩

theorem exceeds_smul_of_tendstoZero {W : ℕ → P → ℝ} (z : 0 ≤ Z) (p : 0 < c) (late : X.ExcessTendstoZero Z atTop (fun _ => A) fun k => c • W k)
    (h : ∀ k, IsConvex (W k) ∧ IsConvex (Q - W k) ∧ X.AtMost Z 0 (W k) ∧ ∃ K ≥ (0 : ℝ), IsConvex (K • U - (W k ⊔ 0))) : Exceeds X Z A U (c • Q) := by
  rw [← smul_inv_smul₀ p.ne' A]
  exact .smul p.le ⟨W, (W · ⊔ 0), (late.smul (inv_pos.2 p).le).mono (.of_forall fun k x => le_max_of_le_left (by simp only [Pi.smul_apply, inv_smul_smul₀ p.ne', le_rfl])),
    fun k => ⟨⟨(h k).1, Divisors.sup_mem (h k).1 (Summit.convex P).Convex.zero_mem⟩, (h k).2.1, le_rfl, (Model.AtMost.of_le z le_rfl).sup (h k).2.2.1, (h k).2.2.2⟩⟩

end Exceeds

theorem exists_exceeds {P : Type} {n d : ℕ} [Grand.HasField n] [NeZero n] [Graph.Meets d P] {X : Summit.Model P (d + 1)} {χ : P → Grand.Chain n} (h : IsShtukas X χ) (Θ : Thetas n)
    {A} (cA : IsConvex A) : ∃ r > (0 : ℝ), ∀ᶠ j in atTop, ∀ U, (∀ k, ∃ K ≥ (0 : ℝ), IsConvex (K • U - (Θ.div χ j k ⊔ 0))) → Exceeds X (legs χ) A U (r • Θ.Q χ j) := by
  obtain ⟨⟨C, z, le⟩, M, y, weak⟩ := And.intro (h.le_div Θ) cA.isDivisor.le_weak
  have p := mul_pos y z
  refine ⟨_, p, ?_⟩
  filter_upwards [le, h.div_nonneg Θ] with j le eff U dom
  refine .exceeds_smul_of_tendstoZero (W := Θ.div χ j) (legs_nonneg χ) p (le M y A cA.isDivisor (le_of_abs_le <| weak ·)) fun k => ⟨(Θ.isHull h.units j).convex, ?_, eff k, dom k⟩
  refine (IsConvex.of_unit (neg_mem (h.units.unit (Θ.γ k - Θ.γ 0)))).congr fun x => ?_
  rw [Θ.div_eq χ j k]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring

theorem exists_uniform (d : ℕ) [NeZero d] {b : ℝ} (b0 : 0 < b) : ∃ C ≥ 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Z U Q}, Exceeds X Z U U Q → X.IsBig U → IsConvex Z →
    ∀ c > (0 : ℝ), ∀ B, ∀ κ > 0, ∀ ε > 0, ∀ δ > (0 : ℝ), ∃ W ≥ 0, Grand.Limit.Dominates (δ • U) W ∧ ∃ η > 0, ∃ N : ℝ,
      ∀ {H} {q Ω : Deg H} {t}, X.IsBig H → IsAmple (X.self.all.rich H) q → Ω.1 = U →
      IsConvex (q.1 - (b • Q + c • U + N • Z)) → Tamed X t ∅ (q + Ω) κ B η → Tamed X t {W} (q + Ω) κ 0 η → Tamed X t ∅ q κ (C * B) ε := by
  obtain ⟨C, C0, main⟩ := exists_poles d (K := reach d / b) (by positivity)
  refine ⟨C, C0, ?_⟩
  intro P _ X Z U Q hodge big cZ c c0 B κ κ0 ε ε0 δ δ0
  obtain ⟨W, V, late, within⟩ := hodge.smul (reach d).cast_nonneg
  obtain ⟨θ, main, (θ0 : 0 < θ)⟩ := ((main c⁻¹ (by positivity) B κ κ0 ε ε0).and eventually_mem_nhdsWithin).exists
  obtain ⟨k, first⟩ := (late (big.smul (mul_pos θ0 c0))).exists
  obtain ⟨⟨cW, cV⟩, inside, le, poles, K, K0, dom⟩ := within k
  obtain ⟨J, many⟩ := exists_nat_gt (K / δ)
  have J0 := (div_nonneg K0 δ0.le).trans_lt many
  rw [div_lt_iff₀ δ0] at many
  obtain ⟨η, main, (η0 : 0 < η)⟩ := ((main (K / c) (by positivity) J (mod_cast J0)).and eventually_mem_nhdsWithin).exists
  obtain ⟨_, second⟩ := ((poles.smul (c := smallRankExponent d + 1) (by positivity)).late (atTop : Filter ℕ) (big.smul (mul_pos η0 c0))).exists
  obtain ⟨N, N0, first, second⟩ := ((eventually_ge_atTop 0).and (((tendsto_id.const_mul_atTop θ0).eventually first).and ((tendsto_id.const_mul_atTop η0).eventually second))).exists
  refine ⟨(J : ℝ)⁻¹ • V k, smul_nonneg (by positivity) (le_sup_right.trans le), ⟨(big.convex.const_mul δ0.le).add (cV.const_mul (by positivity)),
    ((dom.add (big.convex.const_mul (sub_nonneg.2 many.le))).const_mul (inv_pos.2 J0).le).congr fun _ => by dsimp; field_simp; ring⟩, η, η0, N, ?_⟩
  rintro H q Ω t bigH am rfl rest inner edge
  have part {x : ℝ} (z : 0 ≤ x) := (rest.add (hodge.convex.const_mul b0.le)).const_mul z
  have dΩ : IsConvex (c⁻¹ • q.1 - Ω.1) := ((part (inv_pos.2 c0).le).add (cZ.const_mul (c := c⁻¹ * N) (by positivity))).congr fun _ => by dsimp; field_simp; ring
  have dW : IsConvex ((reach d / b) • q.1 - W k) := ((((rest.add (big.convex.const_mul c0.le)).add (cZ.const_mul N0)).const_mul (c := reach d / b) (by positivity)).add inside).congr
    fun _ => by dsimp; field_simp; ring
  have dV : IsConvex ((K / c) • q.1 - V k) := ((dΩ.const_mul K0).add dom).congr fun _ => by dsimp; ring
  have mem (q : Deg H) {D} (c : IsConvex D) (l : IsConvex (q.1 - D)) : D ∈ Deg H := Model.mem_deg_of_dominates q.2 ⟨((l.add c).add c).congr (by simp), l⟩
  refine main (W := ⟨W k, mem ((reach d / b) • q) cW dW⟩) (W' := ⟨V k, mem ((K / c) • q) cV dV⟩) bigH am big.convex big.nonneg dΩ cW dW cV dV le
    ((first.add (.of_convex (part θ0.le))).mono fun x => ?_) ((second.add (.of_convex (part η0.le))).mono fun x => ?_) inner edge
  · have : (reach d * Ω.1 x - V k x)⁺ ≤ (reach d * Ω.1 x - W k x)⁺ := posPart_mono (sub_le_sub_left (le_sup_left.trans (le x)) _)
    dsimp; linarith only [this]
  dsimp; linarith only [le_posPart ((smallRankExponent d + 1) * V k x - (smallRankExponent d + 1) * W k x)]

end FormsAsCovers.Summit.Fibres.Polytope
