import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.SectionTerm
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.KernelGenerators
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.TriangleInequality

namespace RankTwoForms.Taylor
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Equiv Finset

variable {K : Ground} {O : Origin K} {s : Multiset Member} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} (J : Taylor (O.prod s) u X) {E F : Sys (Fun K.k)} {β δ : ℝ}

theorem Seed.exists_copies {X m H N A R Λ} (h : Seed E F δ) (t : IsTaylor E X m H N A) (e : E.Over K.S.V.const K.S.V.field) (x : X.Over K.S.V.const K.S.V.field)
    (i : IsMinimiser K.S.V.const Λ N A R) : ∃ (g : ℕ → Perm Site) (S T V : Set Site) (Y D C Z B : _), Binomial.Sections g S T V m Y D C N B R Λ (δ / 4) ∧
      sys ⊤ Y = E ∧ sys ⊤ D = F ∧ A = (range m).sup (fun i => perm (g i) Y) ⊔ B ∧ H = (fun r => atLeast (range m) (fun i => perm (g i) Y) r ⊓ N) ∧
      K.S.V.field Z ∧ On T Z ∧ Y ≤ C ⊔ D ⊔ Z ∧ rk Z ≤ δ / 4 * (exc ⊤ D * exc ⊤ Y) := by
  have p := h.pos
  obtain ⟨o, Y, D, C, ind, rfl, rfl, k, near⟩ := h
  obtain ⟨-, fy, py⟩ := Sys.over_sys.1 e
  obtain ⟨-, fd, pd⟩ := Sys.over_sys.1 o
  obtain ⟨G, kg, compl⟩ := K.S.V.rich.exists_isCompl (le_baseConstants_of_swaps K.S.V.swaps (Class.inf _ fy (Class.sup _ (K.S.V.le k) fd)))
  have sum : Y ⊓ (C ⊔ D) ⊔ G ⊓ Y = Y := by rw [← sup_inf_assoc_of_le _ inf_le_left, compl.sup_eq_top, top_inf_eq]
  obtain ⟨U, cu, oc, od, oz⟩ := SubsystemClass.exists_sites C D (G ⊓ Y)
  obtain ⟨g, S, T, V, B, c, sub, oy, rfl, rfl, r, new, f⟩ := t.extend e x i cu ind od
  simp only [Sys.rank_sys] at near
  refine ⟨g, S, T, V, Y, D, C, G ⊓ Y, B, ⟨f, c, ⟨oy, On.mono od sub, On.mono oc sub⟩, new, r, fd, k, by positivity, by positivity, le_trans ?_ near.le⟩,
    rfl, rfl, rfl, rfl, Class.inf _ (K.S.V.le kg) fy, On.mono oz sub, by order, le_trans ?_ near.le⟩
  · exact (excess_mono₃ le_sup_left (sup_comm ..).le).trans (excess_le_dist₂ ..)
  · have := rk_sup_add_inf (Y ⊓ (C ⊔ D)) (G ⊓ Y)
    rw [sum, ← inf_assoc _ G, compl.inf_eq_bot] at this
    simp at this
    rw [dist_comm]
    exact le_trans (by rw [excess_eq_rank_sub_rank_inf₂]; linarith) ((excess_mono₃ (le_sup_left (a := Y)) le_rfl).trans (excess_le_dist₂ ..))

structure Sections (F : Sys (Fun K.k)) (β δ : ℝ) (M D R : ℕ → (Fun K.k).Sub Unit) : Prop where
  term : ∀ᶠ n in hyperfilter ℕ, sys (M n) (D n) = F ^ u n ∧ K.S.V.const (R n) ∧ R n ≤ M n ⊓ J.source n ∧
    ∃ S : Set Site, S.Countable ∧ (On S (J.source n) ∧ On S (J.kernel n) ∧ On S (J.rel n) ∧ ∀ r, On S (J.ham n r)) ∧ On Sᶜ (M n) ∧ On Sᶜ (D n)
  le : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, exc (R n) (D n ⊔ J.ker (β + δ) n) ≤ ε * (F.rank ^ u n * J.unit n)
  ge : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, exc (M n ⊓ J.ker (β + 2 * δ) n) (D n ⊔ (R n ⊔ J.rel n)) ≤ ε * (F.rank ^ u n * J.unit n)
  source : M = ⊤
  frozen {B : Ball} : O.Small B → s ≤ B.members → B.radius ≤ δ → ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∀ G, K.S.V.const G → G ⊓ J.ker β n = ⊥ → Indep G (D n) →
    O.centreImageRankLeak B (u n) (G ⊓ (R n ⊔ J.ker β n)) G (D n) ≤ ε * (F.rank ^ u n * J.unit n)

open Binomial (ceil_add_le sys_copies atLeast_perm_eq_hamming) in
theorem exists_sections (h : Seed (O.prod s) F δ) (p : 0 ≤ β) : ∃ M D R, J.Sections F β δ M D R := by
  have d := h.pos
  let e (n) := Real.exp (-2 * (δ / 4) ^ 2 * u n)
  let μ (n) := F.rank ^ u n * J.unit n
  have : ∀ᶠ n in hyperfilter ℕ, ∃ D R, (sys ⊤ D = F ^ u n ∧ K.S.V.const R ∧ R ≤ ⊤ ⊓ J.source n ∧
      ∃ S : Set Site, S.Countable ∧ (On S (J.source n) ∧ On S (J.kernel n) ∧ On S (J.rel n) ∧ ∀ r, On S (J.ham n r)) ∧ On Sᶜ (⊤ : (Fun K.k).Sub Unit) ∧ On Sᶜ D) ∧
      exc R (D ⊔ J.ker (β + δ) n) ≤ e n * μ n ∧ exc (⊤ ⊓ J.ker (β + 2 * δ) n) (D ⊔ (R ⊔ J.rel n)) ≤ e n * μ n ∧
      ∀ B : Ball, B.radius ≤ δ → ∀ G, K.S.V.const G → G ⊓ J.ker β n = ⊥ → Indep G D →
        O.centreImageRankLeak B (u n) (G ⊓ (R ⊔ J.ker β n)) G D ≤ (e n + (O.spot K.centre B (u n)).share (O.ham K.centre ⟨s, B.radius, B.pos⟩ (u n))) * μ n := by
    filter_upwards [J.isTaylor, J.over, J.isMinimiser] with n t x i
    obtain ⟨g, S, T, V, Y, D, C, Z, A, k, ey, rfl, ker, ham, fz, oz, le, small⟩ := h.exists_copies t (over_prod O s) x i
    have b : (δ / 4 + δ / 4) * u n ≤ ⌈δ / 2 * u n⌉₊ := le_trans (by linarith) (Nat.le_ceil _)
    have l := ceil_add_le (a := β + δ) (b := δ / 2) (c := β + 3 * δ / 2) (by positivity) (by positivity) (by linarith) (u n)
    have on := On.mono k.on_source k.subset
    have mem (r) : (K.S.V.field.toClass ⊓ On V) (atLeast (range (u n)) (fun i => perm (g i) Y) r ⊓ J.source n) :=
      Class.inf _ (Class.atLeast _ fun i _ => ⟨(k.factor i).1, k.on_factor i⟩) ⟨K.S.V.le i.source, on⟩
    have off := Class.finsetSup (s := range (u n)) (On Vᶜ) fun i _ => k.new i
    have c := K.S.V.const.inf (Class.atLeast (s := range (u n)) (k := ⌈(β + 3 * δ / 2) * u n⌉₊) _ fun i _ => K.S.V.const.perm_mem (g i) k.const) i.source
    simp only [μ, Taylor.ker, Taylor.unit, ker, ham, k.rank_eq, Sys.rank_sys]
    refine ⟨_, _, ⟨sys_copies k.copies k.sites.2.1 _, c, by simp, V, k.countable', ⟨on, Class.sup _ (Class.finsetSup _ fun i _ => k.on_factor i) (On.mono k.on_kernel k.subset),
      k.on_rel, fun r => (mem r).2⟩, Class.top _, off⟩, (excess_mono₃ le_rfl (sup_comm ..).le).trans (k.exc_sections_le_exp_mul l b), ?_, fun B r G kg z ind => ?_⟩
    · refine le_trans ?_ (k.exc_words_le_exp_mul fz oz le small (ceil_add_le (a := β + 3 * δ / 2) (b := δ / 2) (c := β + 2 * δ) (by positivity) (by positivity) (by linarith) (u n)) b)
      exact (excess_mono₃ inf_le_right (by order)).trans (excess_sup_right_le ..)
    · rw [O.centreImageRankLeak_def]
      refine Binomial.leak_share_freeze_complement_le (k.countable'.union (Set.countable_iUnion k.countable)) kg c (Class.sup _ (mem _).1 (K.S.V.le i.mem)) (Class.finsetSup _ (by simp [k.field])) z ind
        (On.indep_compl (Class.sup _ (mem _).2 k.on_rel) off) _ fun ψ o same => ?_
      simp only [Set.disjoint_union_right, Set.disjoint_iUnion_right] at o
      have := k.excess_sections_near_centre_le K.centre ψ o.2 o.1 l (ceil_add_le p B.pos.le (by linarith) _) b
      rwa [atLeast_perm_eq_hamming (B := ⟨s, B.radius, B.pos⟩) _ k.copies k.sites.1 ey, same _ (O.fixed_hamming ..).isOver] at this
  obtain ⟨D, this⟩ := this.choice
  obtain ⟨R, this⟩ := this.choice
  have small {ε} (p : 0 < ε) : ∀ᶠ n in hyperfilter ℕ, e n < ε ∧ 0 ≤ μ n := (((tendsto_hoeffding (by positivity)).comp J.top).eventually_lt_const p).and
    (J.unit_nonneg.mono fun _ => mul_nonneg (pow_nonneg F.rank_nonneg _))
  refine ⟨⊤, D, R, this.mono fun _ h => h.1, fun ε p => ?_, fun ε p => ?_, rfl, fun b m r ε p => ?_⟩
  · filter_upwards [this, small p] with n h s using h.2.1.trans (mul_le_mul_of_nonneg_right s.1.le s.2)
  · filter_upwards [this, small p] with n h s using h.2.2.1.trans (mul_le_mul_of_nonneg_right s.1.le s.2)
  · filter_upwards [this, small (half_pos p), eventually_share b K.centre m J.top (half_pos p)] with n h s _ G g z i
      using (h.2.2.2 _ r G g z i).trans (mul_le_mul_of_nonneg_right (by linarith [s.1]) s.2)

end RankTwoForms.Taylor
