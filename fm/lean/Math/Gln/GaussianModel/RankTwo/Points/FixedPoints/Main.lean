import Gln.GaussianModel.RankTwo.Points.FixedPoints.Statement
import Gln.GaussianModel.RankTwo.Points.FixedPoints.SmallExcess
import Gln.GaussianModel.RankTwo.Points.Values.Basic
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.FixedPointSequence
import Gln.GaussianModel.RankTwo.Foundations.Weights.LawOfLargeNumbersSample

noncomputable section
namespace RankTwoForms.Points.Fixed
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Finset Lattices
open ValuedField hiding move
open Weight (uniform)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α β : Type} [Fintype α] [Fintype β] {θ Θ ε : ℝ}

theorem exists_uniform {P : Type} (ν : Weight P) [ν.IsMean] [h : ν.IsFinite] (e : 0 < ε) :
    ∃ (n : ℕ) (g : Fin (n + 1) → P), ∀ f C, (∀ z, |f z| ≤ C) → |(uniform _ fun k => f (g k)) - ν f| ≤ ε * C := by
  classical
  obtain ⟨ι, _, c, z, p, h⟩ := h
  let w := Weight.ofFinset univ c fun k _ => p k
  have : w.IsMean := ⟨by simpa [w] using (h fun _ => 1).symm⟩
  obtain ⟨δ, o, small⟩ := exists_pos_mul_lt e (Fintype.card ι)
  obtain ⟨_ | n, pos, y, near⟩ := w.exists_sample (fun k j => if j = k then 1 else 0) o
  · omega
  refine ⟨n, (z <| y ·), fun f C b => ?_⟩
  have := (abs_nonneg _).trans (b (z (y 0)))
  grw [← small, mul_assoc, ← card_univ, ← nsmul_eq_mul, ← sum_le_card_nsmul _ _ _ fun k _ => (abs_mul ..).trans_le
    (mul_le_mul (near k).le (b (z k)) (abs_nonneg _) o.le), ← abs_sum_le_sum_abs]
  simp only [sub_mul, sum_sub_distrib, div_mul_eq_mul_div, ← sum_div, sum_mul, Weight.uniform_apply, h]
  rw [sum_comm]; simp [w]

theorem least_le_add (Y : Rules W) {m u : Member} (n : ∀ P : Problem, Near ε (m.problem P) (u.problem P)) (g : G) :
    Y.least (some g, m) ≤ Y.least (some g, u) + Y.C * ε :=
  have : Nonempty {P : Problem // P.α = 0} := ⟨⟨1, 1, 1, 0⟩, rfl⟩
  sub_le_iff_le_add.1 <| le_ciInf fun P => sub_le_comm.1 <|
    (sub_le_sub_right (Generic.least_le P.2 _) _).trans (le_of_abs_le (Y.ex_near (n _)))

variable [Sheaves L] [Places L]

theorem exists_deeper (F : Far W) (Y : Rules W) (e : β ≃ α) (p m) (X : (F.K.Red θ).Sub _) (o : 0 < θ) (l : θ ≤ Θ) :
    ∃ X' : (F.K.Red Θ).Sub _, ∀ z, F.testOf Y p m X z = Θ / θ * F.testOf Y (p ∘ e) (m ∘ e) X' z := by
  let f : (Σ _ : α, Unit) ≃ Σ _ : β, Unit := ⟨fun x => ⟨e.symm x.1, ()⟩, fun x => ⟨e x.1, ()⟩, fun _ => by simp, fun _ => by simp⟩
  have pos := o.trans_le l
  have le := raiseMod_le_ball X
  refine ⟨(fibMod Θ (twist (Θ - θ) (raiseMod X))).reindex f, fun z => ?_⟩
  have : blockOf (F.value Y z) (p ∘ e) (m ∘ e) = (blockOf (F.value Y z) p m).reindex f := by ext; simp [f, e.surjective.forall]
  have same (X Z : (F.K.Red Θ).Sub _) : exc (X.reindex f) (Z.reindex f) = exc X Z := by simp [excess_eq_rank_sub_rank_inf₂, ← Lin.Sub.reindex_inf]
  rw [Far.testOf, Far.testOf, this, Lax.map_reindex, same, ← fibMod_sub, ← fibMod_sub, excess_fibMod, inf_eq_left.2 ((twist_le _ (sub_nonneg.2 l)).trans le),
    len_twist_left _ (raiseMod X) _]
  nth_rw 1 [← fibMod_raiseMod X]
  rw [excess_fibMod, inf_eq_left.2 le, Hom.map_sup, twist_sub, twist_ball, neg_sub, sub_add_cancel]; field_simp

instance : (atTop.curry (atTop.curry atTop) : Filter (Finset (Set Lattices.Lat) × ℕ × ℕ)).NeBot :=
  (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (.of_forall fun _ => (frequently_curry_iff _).2 (.of_forall fun _ => .of_forall fun _ => trivial)))

variable {Λ : Planes.Levels W}

theorem fixedOn {Y : Rules W} (d : Disjoint Λ.sites Y.sites) : FixedOn Y {F | Mirrored F Λ Y} := by
  intro α J _ _ m φ θ ε meas bdd o e
  have := Fintype.ofFinite α
  have h (j) := eventually_sample Y m d (meas j) (bdd j) o e
  simp only [← eventually_all (ι := J)] at h
  obtain ⟨S, h⟩ := h.exists; obtain ⟨n, h⟩ := h.exists; obtain ⟨k, h⟩ := h.exists
  exact ⟨sample S n k, inferInstance, inferInstance, fun F mirror p j => h j F mirror p⟩

def Agrees (Λ : Planes.Levels W) (Y : Rules W) {α : Type} [Finite α] (m : α → Member) (φ : Lattices.Lat → ℝ) (θ ε : ℝ) (ν : Weight G) : Prop :=
  ∀ F, Mirrored F Λ Y → ∀ (p) (X : (F.K.Red θ).Sub (Σ _ : α, Unit)),
    |(F.w fun z => φ (F.plane z) * F.testOf Y p m X z) - ν fun g => φ g * F.testOf Y p m X fun _ => (g, 0)| ≤ ε

theorem exists_nets {Y : Coordinate W} (d : Disjoint Λ.sites Y.sites) {J : Type} [Countable J] {φ : J → Lattices.Lat → ℝ} (meas : ∀ j, Measurable (φ j))
    (bdd : ∀ j, Bdd (φ j)) : ∃ (n : ℕ → ℕ) (g : ∀ c, Fin (n c + 1) → G), (∀ m, ∀ ε > 0, ∀ᶠ c in atTop, (uniform _ fun k => Y.least (some (g c k), m)) ≤ ε) ∧
      ∀ {α : Type} [Finite α] (m : α → Member) (j), ∀ θ > 0, ∀ ε > 0, ∀ᶠ c in atTop, Agrees Λ Y.toRules m (φ j) θ ε ((uniform _).map (g c)) := by
  obtain ⟨u, dense⟩ := exists_dense_members
  have pos (n : ℕ) := Nat.one_div_pos_of_nat (α := ℝ) (n := n)
  have seq {P : Weight G → Prop} (h : ∀ᶠ S in atTop, ∀ᶠ n in atTop, ∀ᶠ k in atTop, P (sample S n k)) :=
    Generic.eventually_sequences (l := atTop.curry (atTop.curry atTop)) (p := fun a => P (sample a.1 a.2.1 a.2.2)) h
  obtain ⟨a, least, law⟩ := ((eventually_countable_forall.2 fun r : ℕ × ℕ => 
    seq (P := fun ν => (ν fun g => Y.least (some g, u r.1)) ≤ 5 * (1 / (r.2 + 1))) (eventually_least Y (u r.1) (pos r.2))).and <|
    eventually_countable_forall.2 fun r : (Σ k, Fin k → ℕ) × J × ℕ × ℕ => seq (P := Agrees Λ Y.toRules (u ∘ r.1.2) (φ r.2.1) (r.2.2.1 + 1) (1 / (r.2.2.2 + 1)))
      (eventually_sample Y.toRules (u ∘ r.1.2) d (meas r.2.1) (bdd _) r.2.2.1.cast_add_one_pos (pos r.2.2.2))).exists
  choose n g close using fun c => exists_uniform (sample (a c).1 (a c).2.1 (a c).2.2) (pos c)
  have late (i) := (eventually_ge_atTop i).mono fun c l => Nat.one_div_le_one_div (α := ℝ) l
  have tiny (C) {ε : ℝ} (e : 0 < ε) := ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).eventually_le_const (u := ε) (by simpa)).exists
  have := Y.C_pos
  refine ⟨n, g, fun m ε e => ?_, fun {α} _ m j θ o ε e => ?_⟩
  · obtain ⟨i, small⟩ := tiny (5 + 2 * Y.C) e
    obtain ⟨r, near⟩ := dense.mem_nhds (eventually_near_member m (pos i))
    filter_upwards [least (r, i), late i] with c least late
    have := le_of_abs_le (close c (fun g => Y.least (some g, u r)) Y.C fun _ => abs_least_le ..)
    grw [(uniform _).mono fun k => least_le_add Y.toRules near (g c k)]
    simp only [Weight.map_add, Weight.const, Weight.IsMean.mass_eq]; nlinarith
  have := Fintype.ofFinite α
  obtain ⟨C, C₀, bound⟩ := (bdd j).exists_pos
  obtain ⟨Θ, deep⟩ := exists_nat_ge θ
  obtain ⟨i, small⟩ := tiny ((Θ + 1) / θ * (1 + 3 * C * Fintype.card α)) e
  let σ := (Fintype.equivFin α).symm
  choose r near using fun k => dense.mem_nhds (eventually_near_member (m (σ k)) (div_pos (pow_pos (pos i) 2) Y.C_pos))
  filter_upwards [law (⟨_, r⟩, j, Θ, i), late i] with c law late F mirror p X
  obtain ⟨X', e⟩ := exists_deeper (Θ := Θ + 1) F Y.toRules σ p m X o (by linarith)
  simp only [Weight.map_apply, e, mul_left_comm (φ j _), Weight.const_mul]
  grw [← mul_sub, abs_mul, abs_of_pos (by positivity), ← small, mul_assoc]; gcongr
  have move (l z) : |φ j l * F.testOf Y.toRules (p ∘ σ) (m ∘ σ) X' z - φ j l * F.testOf Y.toRules (p ∘ σ) (u ∘ r) X' z| ≤ C * (Fintype.card α * (1 / (i + 1))) := by
    grw [← mul_sub, abs_mul, bound, F.abs_testOf_sub_le]; gcongr
    exact (sum_le_card_nsmul _ _ _ fun k _ => F.dist_member_le _ (pos i).le (.of_forall fun _ => near k _)).trans (by simp)
  have h₁ := F.w.abs_sub_le_const fun z => move (F.plane z) z
  have h₂ := (uniform _).abs_sub_le_const fun k => move (g c k) fun _ => (g c k, 0)
  have h₃ := close c (fun g => φ j g * F.testOf Y.toRules (p ∘ σ) (u ∘ r) X' fun _ => (g, 0)) (C * Fintype.card α) fun _ => by
    grw [abs_mul, bound, F.abs_testOf_le]; simp
  have h₄ := law F mirror (p ∘ σ) X'
  grw [late] at h₃
  rw [abs_le] at *; constructor <;> linarith

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y}

theorem netsOn (d : Disjoint Λ.sites Y.sites) {F : Far W} {f} (mirror : Mirrored F Λ Y.toRules) (emb : F.Embeds R f) (generic : (F.sample R f).IsGeneric F.w) :
    NetsOn S Y.toRules {F | Mirrored F Λ Y.toRules} := by
  intro J _ φ meas bdd
  obtain ⟨n, g, least, law⟩ := exists_nets d (φ := fun j : Option J => j.elim (fun _ => 1) φ) (Option.rec measurable_const meas) (Option.rec (.const _) bdd)
  refine ⟨n, g, fun α _ p m K c => Descent.tendsto_inMean (Metric.tendsto_nhds.2 fun ε e => ?_) (.rk _), fun m j => law m (some j)⟩
  have := Fintype.ofFinite α
  obtain ⟨δ, o, small⟩ := exists_pos_mul_lt e 11
  obtain ⟨ξ, pos, low⟩ := exists_least_le Y R.toMembers p m c o
  obtain ⟨η, η₀, tiny⟩ := exists_pos_mul_lt o (2 * (rk (blockOf S.member p m ⊓ K) / ξ * Fintype.card α))
  have deep := generic.tendsto_excMod ((F.sample R f).values_of_const F.w c)
    (Sample.values_of_tracks (Tracks.sigma fun a => (Tracks.gen (m a)).copy (p a)))
  obtain ⟨θ, deep, θ₀⟩ := ((deep.eventually_const_le (sub_lt_self _ o)).and (eventually_gt_atTop 0)).exists
  filter_upwards [law m none θ θ₀ δ o, eventually_all.2 fun j => least (m j) η η₀] with i law least
  replace law := le_of_abs_le (law F mirror p (redMod θ (f (S.const.toLin K))))
  simp only [Weight.map_apply, Option.elim, one_mul, Far.testOf, ← excMod_eq_excess _ _ θ₀] at law
  have up (g) : excMod θ (f (S.const.toLin K)) (blockOf (F.value Y.toRules fun _ => (g, 0)) p m) ≤ rk K - rk (blockOf (S.value g) p m ⊓ K) := by
    have value : F.value Y.toRules (fun _ => (g, 0)) = fun m => f.compPartialFieldEmb S.const.toLin (S.value g m) := funext fun m =>
      .symm <| (emb.value g m).trans (by simp only [Far.value, far_zero])
    rw [value, inf_comm, ← excess_eq_rank_sub_rank_inf₂]
    exact (reducedExcess_le_excess ..).trans (((f.compPartialFieldEmb S.const.toLin).toPPoint.exc_value_le₂ c (blockOf_mem (S.const_value g) p m)).trans_eq'
      (by rw [PPoint.map_blockOf _ (S.const_value g)]; rfl))
  have t := div_nonneg (rk_nonneg (blockOf S.member p m ⊓ K)) pos.le
  have each (g) : |rk (blockOf (S.value g) p m ⊓ K) - rk (blockOf S.member p m ⊓ K)| ≤
      rk (blockOf (S.value g) p m ⊓ K) - rk (blockOf S.member p m ⊓ K) + 8 * δ + 2 * (rk (blockOf S.member p m ⊓ K) / ξ * ∑ j, Y.least (some g, m j)) := by
    have z (j) (_ : j ∈ univ) := Generic.least_nonneg (Y := Y.toRules) (some g, m j)
    have := mul_nonneg t (sum_nonneg z)
    refine abs_sub_le_iff.2 ⟨by linarith, ?_⟩
    by_cases! h : ∀ j, Y.least (some g, m j) < ξ
    · linarith [low g h]
    obtain ⟨j, h⟩ := h
    grw [← single_le_sum z (mem_univ j), ← h, div_mul_cancel₀ _ pos.ne']; linarith [rk_nonneg (blockOf (S.value g) p m ⊓ K)]
  replace up := (uniform _).mono (fun k => up (g i k)) (.of_finite _)
  replace each := (uniform _).mono fun k => each (g i k)
  simp only [Weight.map_add, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, Weight.const_mul, Weight.map_sum] at up each
  grw [sum_le_card_nsmul _ _ _ fun j _ => least j, nsmul_eq_mul, card_univ] at each
  rw [show exc (fnOver S f K) _ = rk K - rk (blockOf S.member p m ⊓ K) by rw [inf_comm, ← excess_eq_rank_sub_rank_inf₂]; exact (Emb.excess_hom_eq ..).trans (Emb.excess_hom_eq ..)] at deep
  change _ ≤ F.w fun z => excMod θ (f (S.const.toLin K)) (blockOf (F.value Y.toRules z) p m) at deep
  rw [Real.dist_0_eq_abs, abs_of_nonneg (Weight.IsFinite.nonneg _ fun _ => abs_nonneg _)]
  exact each.trans_lt (by linarith)

variable [ValuedLimits] [HasCopies L] {T : Integers.Theta L} (same : ∀ p, T.primes.div p = W.primes.div p)
include same

theorem hasFixed (Y : Rules W) [Levels.Reciprocal T Y] : HasFixed Y :=
  let ⟨_, d⟩ := Planes.Levels.exists_fresh (W := W) Y.countable; ⟨_, typical_mirrored same d.symm, fixedOn d.symm⟩

theorem hasNets_of [Levels.Reciprocal T Y.toRules] (h : ∀ᶠ F in typicalFar W, ∃ f, F.Embeds R f ∧ (F.sample R f).IsGeneric F.w) : HasNets S Y.toRules :=
  let ⟨_, d⟩ := Planes.Levels.exists_fresh (W := W) Y.countable
  let ⟨_, m, _, e, g⟩ := ((typical_mirrored same d.symm).and h).exists
  ⟨_, typical_mirrored same d.symm, netsOn d.symm m e g⟩

end RankTwoForms.Points.Fixed
