import Gln.GaussianModel.Foundations.Moduli.Subcurve.Swaps
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Integers.Pascal.Tangent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli Lin.Sub
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] [Tensor Ω] {ι α : Type} [Finite ι] [Finite α] {ε : ℝ}

private def exchange (ι : Type) [Finite ι] (Θ : Ω.Sub (Unit ⊕ Unit)) : Ω.Sub (ι × ι ⊕ ι × ι) :=
  inter fun q : ι × ι => Θ.comap (.pull (Sum.elim (fun _ => .inr q.swap) fun _ => .inl q))

private def next (Θ : Ω.Sub (Unit ⊕ Unit)) (Φ : Ω.Sub ((ι ⊕ ι) ⊕ Unit)) (C : Ω.Sub ι) : Ω.Sub ι :=
  pack (packAlong ι Φ) ((shear (exchange ι Θ) (C.left ι)).reindex (Equiv.prodSumDistrib ι ι ι).symm)

private theorem rk_next [Nonempty ι] {Θ Φ S} {C : Ω.Sub ι} (h : IsPacking Θ) (p : IsPacking Φ) (oΘ : On S Θ) (oC : On S C) (oΦ : On Sᶜ Φ) :
    rk (next Θ Φ C) = rk C ∧ ∀ {X Y : Ω.Sub ι}, On S X → Indep (X ⊓ C) Y →
      2 * Nat.card ι * rk (X ⊓ next Θ Φ C) ≤ rk (X ⊓ C) * (rk Y + Nat.card ι) + Nat.card ι * dist (turn Θ (X ⊔ C)) Y := by
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  let T := exchange ι Θ
  have rel x z : T.Rel x z ↔ ∀ a b, Sum.elim (fun _ => z (b, a)) (fun _ => x (a, b)) ∈ Θ := by
    simp only [T, exchange, Lin.Sub.Rel, Lin.Sub.mem_inter, Lin.Sub.mem_comap, Mat.pull_app, Prod.forall]
    congr! 3 with a b; ext (_ | _) <;> rfl
  have zero z : T.Rel 0 z ↔ z = 0 :=
    ⟨fun t => funext fun q => congrFun ((h.auto.zero_iff ((rel ..).1 t q.2 q.1)).2 rfl) (), fun t => by simp [t]⟩
  have total : T.relPreimage ⊤ = ⊤ := top_unique fun x _ => by
    choose z t using fun q => h.auto.target fun _ => x q
    exact mem_relPreimage.2 ⟨fun q => z q.swap (), trivial, (rel ..).2 fun a b => t (a, b)⟩
  have pre (Y : Ω.Sub ι) : T.relPreimage (Y.left ι) ≤ (turn Θ Y).right ι := fun x t => by
    obtain ⟨z, y, t⟩ := mem_relPreimage.1 t
    exact mem_right.2 fun a => mem_turn.2 ⟨_, mem_left.1 y a, (rel ..).1 t a⟩
  have H (Y) (o : On S Y) :
      2 * Nat.card ι * rk (Y ⊓ next Θ Φ C) = rk ((Y ⊓ C).left ι ⊓ T.relPreimage ((Y ⊔ C).left ι)) + Nat.card ι * rk (Y ⊓ C) := by
    nth_rw 1 [← p.pack_left (On.indep_compl o oΦ)]
    rw [next, ← (p.along ι).pack_inf, p.rk_packAlong (On.indep_compl (by unfold shear exchange; in_class) oΦ),
      show Y.left (ι ⊕ ι) = ((Y.left ι).prod (Y.left ι)).reindex (Equiv.prodSumDistrib ι ι ι).symm by ext; simp, ← reindex_inf, rk_reindex,
      rk_inf_shear zero, ← left_inf, ← left_sup, rk_left, Nat.card_sum]
    push_cast; field_simp; ring
  refine ⟨?_, fun {X Y} o i => ?_⟩
  · have := H ⊤ (by simp)
    simp [total] at this; nlinarith
  have a := (abs_le.1 (abs_rk_sub_le ((X ⊓ C).tens (turn Θ (X ⊔ C))) ((X ⊓ C).tens Y))).2
  grw [dist_tens_le_card, dist_self, rk_tens i] at a
  grw [H X o, pre, ← tens]; linarith

variable (c : SmoothCurve L) {X : α → L.Sub ι} {C : L.Sub ι}

def Avoids (ε : ℝ) (X C : L.Sub ι) : Prop := ∀ ⦃Ω : Lin⦄ [Tensor Ω] (x : c.Valued Ω), rk (x X ⊓ x C) ≤ ε

private theorem value_next (x : c.Valued Ω) {Θ Φ} (a : c.consts Θ) (b : c.consts Φ) (k : c.consts C) :
    c.consts (next Θ Φ C) ∧ x (next Θ Φ C) = next (x Θ) (x Φ) (x C) := by
  have e {Ω : Lin} (j : Hom c.consts.lin Ω) (Θ Φ) (C : c.consts.lin.Sub ι) : j (next Θ Φ C) = next (j Θ) (j Φ) (j C) := by simp [next, shear, exchange]
  rw [← c.consts.range_incl] at a b k
  obtain ⟨⟨Θ, rfl⟩, ⟨Φ, rfl⟩, C, rfl⟩ := And.intro ((SitedFieldEmbedding.range_apply _).1 a) (And.intro ((SitedFieldEmbedding.range_apply _).1 b) ((SitedFieldEmbedding.range_apply _).1 k))
  rw [← e c.consts.incl.toHom]
  exact ⟨c.consts.incl_mem _, e (x.const.compEmb c.consts.incl.toEmb fun _ _ => c.consts.incl_mem).toHom ..⟩

variable (alg : ∀ a, c.Alg (X a))
include alg

private theorem improve [Nonempty ι] (k : c.C C) (e : 0 < ε) : ∃ D, c.C D ∧ rk D = rk C ∧ ∀ a {Ω : Lin} [Tensor Ω] (x : c.Valued Ω),
    2 * Nat.card ι * rk (x (X a) ⊓ x D) ≤ rk (x (X a) ⊓ x C) * (rk (x (X a) ⊔ x C) + Nat.card ι) + Nat.card ι * (ε + ε) := by
  have K := c.alg_of_const k
  obtain ⟨S, s, oX, oC⟩ := Site.exists_large ((Filter.eventually_all.2 fun a => eventually_on (X a)).and (eventually_on C))
  obtain ⟨g, d⟩ := Site.exists_disjoint s s
  obtain ⟨Θ, t, -, h, near⟩ := c.exists_swap (g := g) Set.countable_empty (by simp) (X := fun a : Option α => a.elim C X) (Option.forall.2 ⟨K, alg⟩) e
  obtain ⟨T, s', oΘ⟩ := exists_on Θ
  obtain ⟨Φ, p, m, oΦ⟩ := c.C.ample.exists_packing (ι ⊕ ι) (s.union s')
  refine ⟨_, (value_next c c.self t m k).1, (rk_next h p (On.inr oΘ) (On.inl oC) oΦ).1, fun a _ _ x => ?_⟩
  replace oX := x.on (alg a) (oX a); replace oC := x.on K oC; replace h := c.isPacking_value x t h
  grw [(value_next c x t m k).2, (rk_next h (c.isPacking_value x m p) (On.inr (x.on (x.le t) oΘ)) (On.inl oC) (x.on (x.le m) oΦ)).2 (On.inl oX)
    (On.indep ((On S).inf oX oC) (On.image ((On S).sup oX oC) g) d), Emb.rk_eq, ← Subcurve.turnHom_apply h, Hom.map_sup, Hom.map_sup, dist_sup_sup]
  gcongr; exacts [near x (some a), near x none]

theorem exists_avoids [Nonempty ι] (k : c.C C) (r : ∀ a, rk (X a) + rk C ≤ Nat.card ι) (e : 0 < ε) :
    ∃ D, c.C D ∧ rk D = rk C ∧ ∀ a, Avoids c (2 * ε) (X a) D := by
  have n : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨δ, d, l, q⟩ : ∃ δ > 0, δ ≤ ε ∧ δ * (4 * Nat.card ι) ≤ ε ^ 2 :=
    ⟨min ε (ε ^ 2 / (4 * Nat.card ι)), by positivity, min_le_left .., (le_div_iff₀ (by positivity)).1 (min_le_right ..)⟩
  have (m : ℕ) : ∃ D, c.C D ∧ rk D = rk C ∧ ∀ a, Avoids c (max (2 * ε) (Nat.card ι - m * δ)) (X a) D := by
    induction m with
    | zero => exact ⟨C, k, rfl, fun _ _ _ _ => le_max_of_le_right ((rk_le_card _).trans (by simp))⟩
    | succ m ih =>
      obtain ⟨D, k, same, h⟩ := ih
      obtain ⟨D', k', same', h'⟩ := improve c alg k d
      refine ⟨D', k', same'.trans same, fun a _ _ x => ?_⟩
      specialize h a x; specialize h' a x
      have z := rk_nonneg (x (X a) ⊓ x D)
      grw [show rk (x (X a) ⊔ x D) ≤ Nat.card ι - rk (x (X a) ⊓ x D) by
        linarith [rk_sup_add_inf (x (X a)) (x D), r a, x.rk_eq (alg a), x.rk_const k]] at h'
      generalize rk (x (X a) ⊓ x D) = t at *
      obtain s | s := le_total t ε
      · exact le_max_of_le_left (le_of_mul_le_mul_left (by nlinarith) n)
      have : rk (x (X a) ⊓ x D') + δ ≤ t := le_of_mul_le_mul_left (by nlinarith) n
      exact le_max_iff.2 ((le_max_iff.1 h).imp (by intro; linarith) (by intro; push_cast; linarith))
  obtain ⟨m, h⟩ := exists_nat_gt (Nat.card ι / δ)
  exact max_eq_left (a := 2 * ε) (b := Nat.card ι - m * δ) (by linarith [(div_lt_iff₀ d).1 h]) ▸ this m

theorem exists_compl [Nonempty ι] [Nonempty α] {t : ℝ} (r : ∀ a, rk (X a) = t) (e : 0 < ε) :
    ∃ C, c.Alg C ∧ ∀ a, IsCompl (X a) C ∧ Avoids c ε (X a) C := by
  have := Fintype.ofFinite α; obtain ⟨a⟩ := id ‹Nonempty α›
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt e (2 + 4 * Fintype.card α)
  obtain ⟨B, k, -, b, -⟩ := (c.rich le_rfl c.consts_le).exists_general (Y := Empty.elim) (N := (⊤ : L.Sub ι)) (t := Nat.card ι - t) (by simp) (Class.top _)
    (sub_nonneg.2 (r a ▸ rk_le_card _)) (by simp [← r a])
  obtain ⟨D, k, same, h⟩ := exists_avoids c alg k (by simp [r, b]) d
  replace k := c.alg_of_const k
  obtain ⟨C, m, compl, near⟩ := (c.rich c.consts_le le_rfl).exists_common_compl_near (fun a => Nullstellensatz.Constants.le_baseConstantPart (alg a)) r k
  refine ⟨C, m, fun a => ⟨compl a, fun _ _ x => ?_⟩⟩
  grw [Finset.sum_le_card_nsmul _ (fun a => rk (X a ⊓ D)) _ fun a _ => h a c.self, nsmul_eq_mul, Finset.card_univ] at near
  grw [rk_le_rk_add_excess _ (x (X a) ⊓ x D), excess_inf_inf, excess_self₃, x.exc_point_le₂ m k, excess_le_dist₂, h a x]; linarith

end RankTwoForms.Integers.Pascal.Tangent
