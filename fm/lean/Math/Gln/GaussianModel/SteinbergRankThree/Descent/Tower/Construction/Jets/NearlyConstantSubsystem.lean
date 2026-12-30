import Gln.GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import Gln.GaussianModel.RankTwo.Multipliers.Jets.ConstantRelations
import Gln.GaussianModel.RankTwo.Multipliers.Jets.TrivialTwist
import Gln.GaussianModel.RankTwo.Multipliers.SharedClass.Containment
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointGeneric
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.ConstantRelations

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Hulls Jets

variable {K : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {T : MovingFatPoint O B u} {X Y P U : ℕ → Sys (Fun K.k)} {δ : ℝ}

theorem Origin₃.Small.variation_sub_lt (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (p : (K.scaled u).Rational P) (o : (K.scaled u).Over U) (d : 0 < δ)
    (v : O.variation B u P ≤ δ) (s : ∀ᶠ n in hyperfilter ℕ, (U n).IsSub K.S.V.const (P n) ∧ (P n).rank ≤ 2 * (U n).rank) : O.variation B u U < 3 * δ := by
  refine (O.variation_le_of_fibreImageRankLeak_le (ε := 5 / 2 * δ) B o ?_).trans_lt (by linarith)
  filter_upwards [s, p.over, O.eventually_fibreImageRankLeak_inf_le (u := u) (ε := 9 / 8 * δ) B p.over (by linarith), h.eventually_sub_le_fibreImageRankLeak (ε := δ / 8) t p (by linarith)]
    with n ⟨⟨C, N, A, c, l, e, e'⟩, r⟩ p v g
  obtain ⟨k, a, -⟩ := Sys.over_sys.1 (e' ▸ p)
  have f := K.S.V.field.inf (K.S.V.le c) a
  rw [← e, ← e', Sys.rank_sys, Sys.rank_sys] at r
  refine ⟨C, A, e, ?_⟩
  linear_combination (O.fibreImageRankLeak_le_and_le_add_sub B (u n) ⟨f, c, a, inf_le_left⟩ k l).2 + v N A e' + g C N A e' c l + 5 / 4 * δ * r +
    O.fibreImageRankLeak_mono B (u n) f ⟨K.S.V.field.inf (K.S.V.le k) a, k, a, inf_le_left⟩ (inf_le_inf_right _ l)

theorem MovingFatPoint.Serves.inside (x : T.Serves X) (y : T.Serves Y) (p : (K.scaled u).Rational P) (d : 0 < δ) (v : O.variation B u P ≤ δ)
    (h : ∀ᶠ n in hyperfilter ℕ, (U n).IsSub K.S.V.const (P n) ∧ (P n).rank ≤ 2 * (U n).rank ∧ (U n).size ≤ 3 * (U n).rank ∧ Sys.Inside K.S.V.const δ (X n) (U n) (Y n)) :
    ∀ᶠ n in hyperfilter ℕ, Sys.Inside K.S.V.const (100 * δ) (T.jets X n) (U n) (T.jets Y n) := by
  have r : (K.scaled u).Rational U := (p.of_share one_half_pos (h.mono fun _ h => ⟨h.1, by linarith [h.2.1]⟩)).1
  replace v := T.small.variation_sub_lt T.top p r.over d v (h.mono fun _ h => ⟨h.1, h.2.1⟩)
  have r₀ := rational_source r.over
  have v₀ := (O.variation_le_of_fibreImageRankLeak_le (u := u) (ε := 0) B r₀.over <| r.over.mono fun n o =>
    ⟨_, _, rfl, by simpa [rk_bot] using O.fibreImageRankLeak_le_exc_of_const B (u n) (.of_const (Class.bot _) o.source (Class.bot _) bot_le) (Class.bot _)⟩).trans_lt d
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt d (2 * (1 + δ))
  filter_upwards [h, x.rational.over, y.rational.over, r.over, x.eventually_excess_value₂ e, y.eventually_excess_value₂ e, y.fibreImageRankLeak_value e, x.eventually_excess_value_mul r₀ v₀, x.eventually_excess_value_mul r v,
    x.fibreImageRankLeak_value_mul r.over v, T.small.schwarz_piece T.top T.frame (x.rational.mul r) d,
    T.small.eventually_sub_le_fibreImageRankLeak T.top ((T.frame.line.mul (O.line_power T.top B.members)).rational.mul y.rational) e]
    with n ⟨_, _, size, S, N, A, M, D, N', A', C, E, ⟨n₁, a₁, m₁, d₁⟩, ⟨eX, eU, eY⟩, ⟨kc, ke, l, l'⟩, gen, near, rank⟩ x y r exX exY leakY ex₀ exU leakU schwarz generic
  have eq := T.eq n
  have mass : T.mass n = _ := rfl.trans (MovingFatPoint.mass.eq_1 ..)
  unfold MovingFatPoint.jets
  generalize T.probe n = p at *
  wlog off : [N, A, M, D, N', A', C, E].Forall (On p.sitesᶜ ·) generalizing S N A M D N' A' C E
  · obtain ⟨g, off⟩ := exists_off_list p.countable [N, A, M, D, N', A', C, E]
    specialize this (g '' S) (perm g N) (perm g A) (perm g M) (perm g D) (perm g N') (perm g A') (perm g C) (perm g E)
    simp only [← g.image_compl, on_image_perm, sys_perm, ← (perm g).map_inf, ← (perm g).map_sup, (perm g).excess_hom_eq, (perm g).dist_eq, (perm g).le_iff] at this
    apply this <;> first | assumption | exact K.S.V.const.perm_mem g ‹_›
  obtain ⟨n₀, a₀, m₀, d₀, n', a', c₀, e₀⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ On p.sitesᶜ E := off
  have out {Z : (Fun K.k).Sub Unit} (a : On Sᶜ Z) (b : On p.sitesᶜ Z) : On (p.sites ∪ S ∩ p.sitesᶜ)ᶜ Z := On.mono (On.inter a b) fun _ => by simp +contextual
  have dis : Disjoint p.sites (S ∩ p.sitesᶜ) := disjoint_compl_right.mono_right Set.inter_subset_right
  obtain ⟨kn, fa, pX⟩ := Sys.over_sys.1 (eX ▸ x)
  obtain ⟨kn', fa', pY⟩ := Sys.over_sys.1 (eY ▸ y)
  obtain ⟨km, fd, pU⟩ := Sys.over_sys.1 (eU ▸ r)
  have k {Z} (z : K.S.V.const Z) := K.S.V.const.inf p.part_mem z
  have sup {Z W} (z : On p.sitesᶜ Z) (w : On p.sitesᶜ W) := (On.indep_compl p.on_part z).inf_sup (On.indep_compl p.on_part w)
  have mul {Z W} (z : On p.sitesᶜ Z) (w : On p.sitesᶜ W) := excess_inf_sup_of_on_compl₂ p.on_part p.on_kernel z w
  have L := inf_le_inf_left p.part l
  have L' := (inf_le_inf_left p.part l').trans (sup n' e₀).le
  have kC := K.S.V.const.inf (Class.sup _ kc ke) kn'
  have kN := K.S.V.const.inf kn km
  have fA := Class.sup _ p.kernel_mem (Class.sup _ fa fd)
  replace ex₀ := fun C => ex₀ _ N A M ⊥ C eX (eU ▸ sys_source_bot M D).symm dis (On.inter n₁ n₀) (On.inter a₁ a₀) (out m₁ m₀) (Class.bot _)
  specialize exU _ N A M D C eX eU dis (On.inter n₁ n₀) (On.inter a₁ a₀) (out m₁ m₀) (out d₁ d₀) c₀ kc l
  specialize leakU _ N A M D eX eU dis (On.inter n₁ n₀) (On.inter a₁ a₀) (out m₁ m₀) (out d₁ d₀)
  replace exX := (abs_le.1 (exX N A N eX n₀ a₀ n₀ kn le_rfl)).1
  replace exY := fun C o k l => abs_le.1 (exY N' A' C eY n' a' o k l)
  rw [← eX, ← eY, ← eU, p.jets_sys kn n₀ a₀, p.jets_sys kn' n' a']
  simp only [← eX, ← eY, ← eU, Sys.rank_sys, Sys.size_sys, sup_bot_eq, excess_bot₂, exc_sup_eq_sub_of_le l] at size gen near rank ex₀
  have m := T.mass_pos n
  obtain ⟨e₁, e₂⟩ : ε ≤ 1 / 2 ∧ ε ≤ 3 / 2 * δ := by constructor <;> nlinarith only [small, e, d]
  have z : 0 < δ * (T.mass n * (exc N A * exc M D)) := by positivity
  have tiny : ε * exc N' A' ≤ δ / 2 * (exc N A * exc M D) := by linear_combination ε * rank + exc N A * exc M D / 2 * small.le
  have half : δ * (T.mass n * (exc N A * exc M D)) ≤ 2 * δ * (exc (p.part ⊓ N) (p.value N A) * exc M D) := by
    linear_combination 2 * δ * exc M D * (exX + T.mass n * exc N A * e₁)
  refine ⟨_, p.part ⊓ N, p.value N A, M, D, _, _, p.part ⊓ C, p.part ⊓ E, ⟨Class.inf _ (On.inl p.on_part) (On.inr (On.inter n₁ n₀)),
    p.on_value (On.inter n₁ n₀) (On.inter a₁ a₀), out m₁ m₀, out d₁ d₀⟩, ⟨rfl, rfl, rfl⟩, ⟨k kc, k ke, by rwa [inf_assoc], L'⟩, ?_, ?_, ?_⟩ <;>
    simp only [Sys.rank_sys]
  · rw [inf_assoc, exc_sup_eq_sub_of_le L]
    linear_combination (abs_le.1 (ex₀ C c₀ kc l)).1 + (abs_le.1 (ex₀ _ (Class.inf _ n₀ m₀) kN le_rfl)).2 + T.mass n * (gen + 6 * δ * exc N A * size) +
      50 * half + 31 * z.le
  swap
  · linear_combination (exY N' n' kn' le_rfl).2 + T.mass n * (tiny + rank) + 50 * half + 47 * z.le +
      exc M D * (exX + T.mass n * exc N A * e₂)
  have x' : K.Moving _ _ _ := ⟨p.value_mem kn' A', k kn', Class.sup _ p.kernel_mem fa', p.value_le kn' A'⟩
  have f₂ := K.S.V.field.inf (K.S.V.le (k kc)) (Class.sup _ x'.part (K.S.V.le (k ke)))
  have x₁ : K.Moving _ _ _ := ⟨K.S.V.field.inf (K.S.V.le (k kN)) (Class.sup _ (p.value_mem kn A) fd), k kN, fA, inf_le_left⟩
  have x₂ : K.Moving _ _ _ := ⟨f₂, k kN, fA, inf_le_left.trans L⟩
  have x₃ : K.Moving _ _ _ := ⟨f₂, k kc, fA, inf_le_left⟩
  have fY := Class.sup _ p.kernel_mem (Class.sup _ (K.S.V.field.inf (K.S.V.le kn') fa') (K.S.V.le ke))
  have piece := (O.fibreImageRankLeak_le_of_inf_le B (u n) { x₃ with kernel := fY } (Class.sup _ (K.S.V.field.inf (K.S.V.le (k kn')) x'.kernel) (K.S.V.le (k ke))) <| by
    rw [kernel_inf_sup p.on_part p.on_kernel n' a', ← sup_assoc]
    exact inf_le_right.trans (sup_le_sup (sup_le_sup (inf_le_left.trans inf_le_right) inf_le_right) inf_le_right)).trans (O.fibreImageRankLeak_inf_sup_le_add B _ x' (k kc) (k ke) L')
  have move := (O.fibreImageRankLeak_le_and_le_add_sub B (u n) x₃ (k kN) L).1.trans (O.fibreImageRankLeak_le_add_exc_inf B _ x₃ fY)
  rw [excess_kernel_left p.on_part p.on_kernel c₀ (Class.sup _ (Class.inf _ n' a') e₀) (Class.sup _ a₀ d₀)] at move
  specialize generic _ _ (p.kernel ⊔ A') (by rw [← sys_mul p.on_part p.on_kernel n' a', eq, eY]; rfl) (K.S.V.const.inf (Class.sup _ (k kc) (k ke)) (k kn')) inf_le_right
  specialize schwarz _ _ _ (N ⊓ M) (A ⊔ D) C ⊥ _ eq (by rw [← sys_mul n₁ a₁ m₁ d₁, eX, eU]; rfl) p.on_part p.on_kernel (Class.inf _ n₀ m₀) (Class.sup _ a₀ d₀) c₀
    (Class.bot _) kc (Class.bot _) (x₁.sup x₂).part l (x₁.sup x₂).le
  rw [sup_bot_eq, sup_bot_eq, inf_comm (A ⊔ D), excess_inf_right_of_le₂ l, excess_inf_sup_of_on_compl₂ n₁ a₁ m₁ d₁] at schwarz
  rw [mul n' a'] at generic
  have ex₂ := exc_inf_sup_eq_sub_of_le_sup L' (p.value N' A')
  rw [← sup c₀ e₀, ← inf_inf_distrib_left, ← inf_inf_distrib_left] at ex₂
  rw [inf_eq_right.2 x'.le] at ex₂ ⊢
  rw [dist_inf_eq] at near
  have w := mul_pos T.small.weight_pos (T.frame.isPad.unit_pos n)
  generalize O.weight B * T.frame.κ n = κ at w schwarz mass
  have dist := dist_inf_le L (p.value N A ⊔ D) (p.value N' A' ⊔ p.part ⊓ E)
  have := p.pos
  have c₁ := (exY _ (Class.inf _ (Class.sup _ c₀ e₀) n') kC inf_le_right).2
  have c₂ := (exY _ (Class.inf _ e₀ n') (K.S.V.const.inf ke kn') inf_le_right).1
  rw [mass] at c₁ c₂ exU half z
  linear_combination dist + (abs_le.1 exU).2 + ex₂ + c₁ + c₂ + 2 * schwarz + 50 * half + 7 * z.le +
    6 * κ * (O.fibreImageRankLeak_sup_le B (u n) x₁ x₂ + leakU + move + piece + generic + leakY N' A' eY n' a') + κ * exc p.part p.kernel *
      (14 * tiny - exc_inf_sup_eq_sub_of_le_sup l' A' + excess_le_add_inf₂ C (N' ⊓ A' ⊔ E) (A ⊔ D) + 7 * near + 6 * exc_nonneg (C ⊓ (A ⊔ D)) (N' ⊓ A' ⊔ E) + exc_nonneg (C ⊓ (N' ⊓ A' ⊔ E)) (A ⊔ D))

end RankTwoForms
