import Gln.GaussianModel.Foundations.Moduli.Invariant.Defs
import Gln.GaussianModel.Foundations.Moduli.Invariant.TypeDeterminesLine

noncomputable section
namespace GaussianFoundations.Moduli
open Lin.Sub Filter Topology Galois Set Tripod Rules GaussianFoundations.Flow Sheaf
open Nullstellensatz (Supermodular)
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {ι κ : Type} [Finite ι] [Finite κ] {B : L.Sub ι} {ε : ℝ}

namespace Invariants

theorem supermodular_le_add_excess {γ : Type*} [Lattice γ] [BoundedOrder γ] [RankLattice γ] {d : γ → ℝ} (h : Supermodular d 0 1) (X Y) : d X ≤ d Y + exc X Y := by
  linear_combination h.le (inf_le_left : X ⊓ Y ≤ X) + h.ge (inf_le_right : X ⊓ Y ≤ Y) - excess_eq_rank_sub_rank_inf₂ X Y

include c in
theorem exists_thin {δ : ℝ} (d : 0 < δ) (ξ : ℝ) : ∃ (α : line → ℝ) (m : ℕ), Rules.Thin δ (line.real ξ) α ∧ m * mass α = 1 := by
  obtain ⟨χ, t, e, l, s⟩ := c.exists_tame_peak ξ d
  have p := mass_pos (z := line.real ξ) t.profile (continuous_onLine.2 t.continuous) (by simp [e])
  obtain ⟨m, h⟩ := exists_nat_gt (δ * mass (onLine χ))⁻¹
  have q : (0 : ℝ) < m := h.trans' (by positivity)
  refine ⟨(m * mass (onLine χ))⁻¹ • onLine χ, m, ⟨t.profile.smul (by positivity), fun z => ?_, fun n => ?_⟩, by rw [mass_smul]; field_simp⟩
  · refine (mul_le_of_le_one_right (by positivity) (l _)).trans ?_
    field_simp at h ⊢; linarith
  · simpa [line.dist_eq] using (s _ (right_ne_zero_of_mul n)).le

variable [Tripod.Theory] [Converges] (p : Pattern ι)

local notation "τ" => SmoothCurve.tangentType c (SmoothCurve.self c)

theorem layer {X X' : L.Sub κ} (l : X ≤ X') (x : On c.σ.sites X) (x' : On c.σ.sites X') (o : On c.σ.sitesᶜ B) :
    τ (p.right κ) (X.left ι ⊔ X'.tens B) = rk X * τ p ⊤ + (rk X' - rk X) * τ p B :=
  have s := Moved.cauchy (x := c.self) (.embed _)
  tendsto_nhds_unique_of_eventuallyEq (s.tendsto_type _ _) (((s.tendsto_type p ⊤).const_mul _).add ((s.tendsto_type p B).const_mul _))
    ((s.approx p one_pos).mono fun _ a => a.type_layer l (On.indep_compl x o) (On.indep_compl x' o))

variable [Regularity c] (fixed : ∀ (ι : Type) [Finite ι] (X : L.Sub ι) (ξ), c.moduli X → c.flow ξ X = X)

section
variable (a : c.Alg B) (b : Bdl B) (o : On c.σ.sitesᶜ B) (e : 0 < ε)
include a b o e

theorem upper (ξ : ℝ) (k : ℕ) : τ (p.right _) (c.σ.Γ k (sheaf B)) ≤ k * (τ p (c.flow ξ B) + ε) := by
  obtain ⟨δ, d, thin⟩ := c.thin_layer a b o e
  obtain ⟨α, m, t, u⟩ := exists_thin c d ξ
  have s := c.type_in.supermodular (p.right (Fin k))
  have f (n : ℕ) := t.profile.smul n.cast_nonneg
  have r (n : ℕ) (l : n * mass α ≤ k) : rk (c.K k ((n : ℝ) • α)) = k - n * mass α := by
    rw [c.rk_K (f n), ← mass, mass_smul, max_eq_left (by linarith)]
  have (n : ℕ) (l : n * mass α ≤ k) : τ (p.right _) (c.σ.Γ k (sheaf B)) ≤
      τ (p.right _) (c.σ.Γ k (sheaf B) ⊓ (c.K k ((n : ℝ) • α)).left ι) + n * mass α * (τ p (c.flow ξ B) + ε) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have l' : n * mass α ≤ k := by push_cast at l; linarith [mass_nonneg t.profile]
      have v := thin k t (f n); have x := r _ l; have y := r _ l'; specialize ih l'
      have z := c.K_anti (f n) ((f n).add t.profile) (le_add_of_nonneg_right t.profile.nonneg) k
      have w := layer c p z (c.on_K ..) (c.on_K ..) (c.on_tr (line.real ξ) o)
      have w' := layer c p le_rfl (c.on_K k ((n : ℝ) • α + α)) (c.on_K ..) o
      simp only [Nat.cast_succ, add_smul, one_smul] at x ⊢
      generalize c.K k ((n : ℝ) • α + α) = X, c.K k ((n : ℝ) • α) = Y, c.σ.Γ k (sheaf B) = G at *
      have i := s.add_le (G ⊓ Y.left ι) (X.left ι)
      have z : X.left ι ≤ Y.left ι := by gcongr
      have j : exc (G ⊓ Y.left ι ⊔ X.left ι) (X.left ι ⊔ Y.tens (c.flow ξ B)) ≤ ε * mass α := by
        grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left : X.left ι ≤ _), tens, inf_comm (Y.left ι), ← sup_inf_assoc_of_le _ z, excess_inf_le₂, v,
          excess_eq_zero₂.2 inf_le_right]; simp
      rw [inf_assoc, inf_eq_right.2 z] at i; rw [x, y] at w; rw [tens, sup_inf_self, x] at w'
      linear_combination ih + i + supermodular_le_add_excess s (G ⊓ Y.left ι ⊔ X.left ι) (X.left ι ⊔ Y.tens (c.flow ξ B)) + j + w - w'
  have w : (k * m : ℕ) * mass α = k := by simp [mul_assoc, u]
  specialize this _ w.le
  rw [rk_eq_zero.1 ((r _ w.le).trans (by rw [w, sub_self])), w] at this
  simpa [s.bot] using this

include fixed in
theorem lower [Nonempty ι] {k : ℕ} (pos : 1 ≤ k) : k * (τ p B - ε) - height (sheaf B) ≤ τ (p.right _) (c.σ.Γ k (sheaf B)) := by
  obtain ⟨δ, d, thin⟩ := c.thin_layer a b o e
  obtain ⟨α, m, t, u⟩ := exists_thin c d 0
  replace thin : exc (c.σ.Γ k (sheaf B)) ((c.K k α).left ι ⊔ tens ⊤ B) ≤ ε * mass α := by simpa [tens] using thin k t .zero
  have size := c.σ.le_rk_Γ (k := k) (c.σ.dom_sheaf (c.reg_of_alg a) o)
  have const := c.σ.const_Γ k (sheaf B)
  generalize c.σ.Γ k (sheaf B) = G at *
  let r : InvariantExpression L (Fin k) := ⟨p.right (Fin k), G.comap (.snd - .fst), c.σ.sites, c.σ.countable⟩
  have f ξ s := fixed _ _ ξ (TripodRankType.shadow_mem (k := c.consts) r (Class.comap _ const) s)
  have s := r.isShadow c.type_in
  have alg s : c.Alg _ := c.moduli_le (TripodRankType.shadow_mem (k := c.consts) r (Class.comap _ const) s)
  generalize r.shadow τ = E at f s alg
  have sm := Nullstellensatz.supermodular_meanOn (s.lawSupportedIn_of_supermodular (Flag.isLat_class _) (r.supermodular (c.type_in.supermodular _)))
  have many (n : ℕ) : ∃ φ, IsProfile φ ∧ mass φ = n * mass α ∧ E.mean - E.meanOn (c.K k φ) ≤ n * (E.mean - r.meet τ (c.K k α)) := by
    induction n with
    | zero => exact ⟨0, .zero, by simp⟩
    | succ n ih =>
      obtain ⟨φ, q, v, l⟩ := ih
      obtain ⟨R, bound⟩ := q.compact.bddAbove_image line.continuous_pos.continuousOn
      have q' := t.profile.shift (line.real (R + δ + 1))
      have z : φ ⊓ line.shift (line.real (R + δ + 1)) α = 0 := funext fun z => (le_inf (q.nonneg z) (q'.nonneg z)).antisymm' <| by
        by_contra! h; rw [lt_inf_iff] at h
        have x := bound ⟨z, subset_tsupport _ h.1.ne', rfl⟩; have y := t.near h.2.ne'
        simp [line.dist_eq, abs_le] at y; linarith
      have same ξ : E.meanOn (c.flow ξ (c.K k α)) = E.meanOn (c.K k α) := by
        have (s : ℝ) : rk (E s ⊓ c.flow ξ (c.K k α)) = rk (E s ⊓ c.K k α) := by
          rw [← c.rk_tr (line.real ξ) (E s ⊓ c.K k α), PHom.map_inf _ (alg s) (c.alg_K k α), f]
        simp only [Flag.meanOn, this, c.rk_tr]
      refine ⟨_, q.sup q', by simpa [z, v, add_mul] using mass_sup_add_inf q q', ?_⟩
      rw [c.K_sup q q', c.K_shift t.profile]; push_cast
      linear_combination l + sm.add_le (c.K k φ) (c.flow (R + δ + 1) (c.K k α)) + sm.ge (le_top (a := c.K k φ ⊔ c.flow (R + δ + 1) (c.K k α))) +
        E.meanOn_top - same (R + δ + 1) + s.le (c.on_K k α)
  obtain ⟨φ, q, v, l⟩ := many (k * m)
  have meet Z : r.meet τ Z = (τ (p.right _) (G ⊔ Z.left ι) - τ (p.right _) G + rk (G ⊓ Z.left ι)) / Nat.card ι := by
    have x : r.rel.relPreimage (Z.left ι) = G ⊔ Z.left ι := by
      ext x; rw [mem_relPreimage, sup_comm, Lin.Sub.mem_sup]
      exact exists_congr fun y => and_congr_right' (by simp [r, Lin.Sub.Rel, ← eq_sub_iff_add_eq', sub_mem_comm_iff (a := x)])
    rw [r.meet_eq, x, show r.rel.comap .inl = G by ext; simp [r, ← Pi.zero_def], show r.rel.comap .inr = G by ext; simp [r, ← Pi.zero_def]]
  rw [show c.K k φ = ⊥ by rw [← rk_eq_zero, c.rk_K q, ← mass, v]; simp [mul_assoc, u], s.mean, meet, meet, E.meanOn_bot, sub_zero, ← sub_div,
    ← mul_div_assoc, div_le_div_iff_of_pos_right (Nat.cast_pos.2 Nat.card_pos)] at l
  have x : rk (c.K k α) = k - mass α := (c.rk_K t.profile k).trans <| max_eq_left <| sub_nonneg.2 <|
    (le_mul_of_one_le_left (mass_nonneg t.profile) (Nat.one_le_cast_iff_ne_zero.2 (by rintro rfl; simp at u))).trans (u.trans_le (Nat.one_le_cast.2 pos))
  have y := layer c p le_top (c.on_K k α) (Class.top _) o
  have z := rk_left_sup_right (On.indep_compl (c.on_K k α) o)
  rw [show B.right (Fin k) = tens ⊤ B by simp [tens]] at z
  generalize c.K k α = X at *
  have w := c.type_in.supermodular (p.right (Fin k))
  have top : τ (p.right (Fin k)) ⊤ = k * τ p ⊤ := by simpa using layer c p (X := (⊤ : L.Sub (Fin k))) le_top (Class.top _) (Class.top _) o
  have one : τ (p.right (Fin k)) ⊤ + rk G - τ (p.right _) (G ⊔ X.left ι) - rk (G ⊓ X.left ι) ≤ mass α * (τ p ⊤ + rk B - τ p B + ε) := by
    have i := rk_sup_add_inf G (X.left ι)
    simp only [rk_left, x, rk_top, Nat.card_fin, exc] at i y z thin
    linear_combination w.le (show G ⊔ X.left ι ≤ G ⊔ (X.left ι ⊔ tens ⊤ B) by order) + w.ge (le_sup_right : X.left ι ⊔ tens ⊤ B ≤ G ⊔ _) + thin - y + z - i + top
  simp only [left_top, sup_top_eq, inf_top_eq, Nat.cast_mul, sat_sheaf b] at l size
  linear_combination l + (k * m) * one + size - top + k * (τ p ⊤ + rk B - τ p B + ε) * u

end

include fixed in
theorem type_flow (a : c.Alg B) (ξ) : τ p (c.flow ξ B) = τ p B := by
  suffices ∀ B ξ, c.Alg B → τ p B ≤ τ p (c.flow ξ B) from (this B ξ a).antisymm' (by simpa [← line.real_add] using this _ (-ξ) (c.alg_tr (line.real ξ) a))
  intro B ξ a
  cases isEmpty_or_nonempty ι
  · exact (congrArg _ (by ext x; simp [Subsingleton.elim x 0])).le
  obtain ⟨Y, y, t⟩ := Class.closure_iff_seq.1 a
  have s := (c.type_in.supermodular p).continuous
  refine le_of_tendsto_of_tendsto' ((s.tendsto _).comp t) ((s.tendsto _).comp (((c.flow ξ).tendsto_iff (.of_forall fun n => c.alg_of_expr (y n)) a).2 t)) fun n => ?_
  obtain ⟨g, o⟩ := exists_on_compl c.σ.countable (Y n)
  have a := (c.alg_perm (g := g)).2 (c.alg_of_expr (y n)); have b := Invariant.bdl_perm g (c.isBundle_of_expr (y n))
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨k, l⟩ := exists_nat_gt (height (sheaf (perm g (Y n))) / (ε / 3))
  replace e : 0 < ε / 3 := by positivity
  have := (lower c p fixed a b o e (k := k + 1) (by simp)).trans (upper c p a b o e ξ _)
  simp only [c.tr_perm, c.type_in.perm_eq, Nat.cast_succ] at this; rw [div_lt_iff₀ e] at l
  exact le_of_mul_le_mul_left (by simp only [Function.comp]; linarith) k.cast_add_one_pos

end Invariants

theorem SmoothCurve.flowing_moduli [Tripod.Theory] [Converges] [Regularity c] : c.Flowing c.moduli := by
  refine ⟨c.consts_le_moduli, c.moduli_le, fun ξ _ => c.moduli_flow ξ, ?_⟩
  by_contra! fixed
  have m : Moved c c.self := .embed _
  have (ξ : ℝ) : c.SameTangent c (Real.exp (-ξ)) c.self c.self :=
    Invariants.same_of_type c.packings_field m.cauchy (m.cauchy.rescale (Real.exp_pos _)) c.alg_tripod c.countable_twoSites (c.on_tripod · _)
      (fun s => (c.on_tripod s _).rescale _) fun p K k => by
        have k' := c.alg_tr (line.real (-ξ)) k
        rw [TripodRankType.lim_rescale (Real.exp_pos _)]
        simpa [← line.real_add, tangentType] using ((c.takes_flow ξ).apply_eq p k').trans (Invariants.type_flow c p fixed k _)
  obtain ⟨p, n, -, e, -⟩ := m.period (this (-Real.log (3 / 2))) (by norm_num [Real.exp_log])
  rw [neg_neg, Real.exp_log (by norm_num), div_eq_iff two_ne_zero] at e
  norm_cast at e; omega

end GaussianFoundations.Moduli
