import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Modules.NearScaleValues
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.GenericHullInvariance
import Gln.GaussianModel.RankTwo.MainComponent.Ruzsa.Main

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology MeasureTheory Set

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {𝓢 : Surface K Q.P} (𝓕 : Frames 𝓢) {z η : ℝ}

structure Pads.Bound (𝔭 : Pads S) (bound : ℕ → ℝ) (good : ℝ → ℝ → ℝ → ℕ → Prop) : Prop where
  spare : 𝔭.Spare
  pos (n) : 0 < bound n
  hull (n) : ∃ Θ ∈ Ioc (0 : ℝ) 1, ∃ y > 0, ∀ᶠ σ in atTop, ∀ τ : Kind, τ.Valid → τ.a ∈ Icc (σ / 2) σ → τ.b = τ.k → τ.k ≤ y * σ →
    ∫ Λ, τ.m Λ ∈ Icc (τ.k - 1) τ.k → ∀ V, 𝔭.At Q 𝓢 σ n V →
      ∀ᶠ x in 𝓕.complete τ, Off 𝔭.sites x → padHull 𝓢 V (τ.k + Θ) (2 * 𝔭.price n * σ) x ≤ Θ * bound n * σ
  isPad (u : Member) : (∀ i, u.scale i = 1) → ∀ z ≥ 1, ∀ t, ∀ ε > 0, ∃ n κ, Descent.IsPad S t z ε ((S.act u).sysMap (𝔭.sys n)) κ ∧
    bound n ≤ (z + 1) ^ 2 + ε ∧ bound n ≤ ε * 𝔭.price n
  box (j : ℕ) : letI ε : ℝ := 1 / (j + 1); ∃ z ≥ (j + 1 : ℝ), ∃ ρ n i, good z ε ρ n ∧ IsBoxes S z ε (box z ρ n) ∧
    𝔭.sys i = S.prod (box z ρ n) ∧ bound i ≤ (1 + ε) * z ^ 2 ∧ bound i ≤ ε * 𝔭.price i ∧ z ^ 2 ≤ ε * 𝔭.price i

namespace Pads

structure Entry where
  sys : Sys Ω
  (price bound : ℝ)
  pos : 0 < price ∧ 0 < bound ∧ 0 < sys.rank
  size : sys.size = 1
  hull : ∃ Θ ∈ Ioc (0 : ℝ) 1, ∃ y > 0, ∀ᶠ σ in atTop, ∀ (𝔭 : Pads S) n, 𝔭.sys n = sys → ∀ τ : Kind, τ.Valid → τ.a ∈ Icc (σ / 2) σ → τ.b = τ.k →
    τ.k ≤ y * σ → ∫ Λ, τ.m Λ ∈ Icc (τ.k - 1) τ.k → ∀ V, 𝔭.At Q 𝓢 σ n V →
      ∀ᶠ x in 𝓕.complete τ, Off 𝔭.sites x → padHull 𝓢 V (τ.k + Θ) (2 * price * σ) x ≤ Θ * bound * σ

variable {Q 𝓕}

theorem exists_list (e : ℕ → Entry Q 𝓕) : ∃ 𝔭 : Pads S, 𝔭.Spare ∧ ∀ n, 𝔭.sys n = (e n).sys ∧ 𝔭.price n = (e n).price := by
  have top (n) : (e n).sys.source = ⊤ := source_eq (e n).size
  obtain ⟨T, c, o⟩ := HasLim.exists_on fun n => (e n).sys.kernel
  obtain ⟨U, s, u, i⟩ := Set.Infinite.exists_subset_countable_infinite (s := Tᶜ) fun h => not_countable_univ (union_compl_self T ▸ c.union h.countable)
  exact ⟨⟨T ∪ U, c.union u, fun n => (e n).sys.kernel, fun n => lt_top_iff_ne_top.2 fun h => by simpa [Sys.rank, h, exc] using (e n).pos.2.2,
    fun n => On.inl (o n), _, fun n => (e n).pos.1⟩, ⟨T, subset_union_left, i.mono fun _ m => ⟨.inr m, s m⟩, o⟩,
    fun n => ⟨by simpa only [top] using! (e n).sys.sys_source, rfl⟩⟩

theorem At.exists_copy {𝔭 : Pads S} {σ n V M X Y} (v : 𝔭.At Q 𝓢 σ n V) (g : Q.IsGeneric 𝓢.g)
    (e : Q.Evaluates 𝓢.g (sysOver S f ((S.act (.of 1 σ)).sysMap (𝔭.sys n))) M) (r : ∀ z, M.rank z = (𝔭.sys n).rank) (x : X.Valid)
    (o : Off 𝔭.sites (X, Y)) (i : Y ≤ X.lat) : ∃ W : Space K Q.P, W.Valid ∧ W.toSample₂ = M ∧ Disjoint W.sites X.sites ∧
      ∀ l ≥ 0, ∀ Λ ≥ 0, ∀ Λ' ≥ Λ, padHull 𝓢 V l Λ (X, Y) ≤ padHull 𝓢 W l Λ' (X, Y) := by
  rw [sys, SitedFieldEmbedding.sysMap_sys, sysOver_sys, show fnOver S f (S.act _ ⊤) = Fun.const K ⊤ by simp [fnOver]] at e
  obtain ⟨B, _, b, rfl⟩ := Sample.evaluates_iff.1 e
  obtain ⟨p, U, fix, c, d, u⟩ := Descent.exists_perm_seq (X := fnOver S f (S.act (.of 1 σ) (𝔭.kernel n))) x.countable
    ((fnEmb S f).on (SitedFieldEmbedding.on _ (On.compl (𝔭.on n) o.1.symm))) B
  replace b := fix ▸ b.copy p
  let W : Space K Q.P := ⟨U, V.source, fun z => perm p (B z), V.rank⟩
  have w : W.Valid := ⟨c, by simp [W, v.source], u, fun z => by simpa [W, v.source, v.rank] using r z, v.rank_pos⟩
  have le := Space.mul_le_lat w x.1 d.symm le_rfl i w.lies o.2
  refine ⟨W, w, (sample_eq_iff.2 ⟨p, by simp [W, v.source]⟩).symm, d.symm, fun l p Λ q Λ' h =>
    le_trans (div_le_div_of_nonneg_right (Poles.lenHull_kernel_le _ le (le_antisymm ?_ (Weight.nonneg _ fun _ => exc_nonneg ..)) p (mul_nonneg q x.κ_pos.le))
      (x.smul w d.symm).unit_pos.le)
      ((x.smul w d.symm).hull_le_of_le 𝓢 l h le_rfl le.within)⟩
  have same := g.mean_excess₂ b ((g.values_twist _).1 (v.values.of_le (ae_add .. ▸ le_sup_right)))
  exact (Weight.mono _ fun _ => excess_sup_sup .. |>.trans (by simp [W])).trans (same.trans (excess_self₃ _)).le

variable (w : Q.IsGeneric 𝓢.w) (g : Q.IsGeneric 𝓢.g) (c : 𝓕.CastelnuovoBound Q)
include w g c

theorem exists_entry (p : 0 < z) (e : η ∈ Ioc 0 (1 / 3)) : ∃ y > 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, ∀ A, Near.Small S y (Maass.sys ⊤ A) → ∃ E : Entry Q 𝓕,
    E.sys = Maass.sys ⊤ A * S.prod (box z ρ n) ∧ E.price = (1 + z) * z / (2 * η) ∧ E.bound = (1 + 9 * η) * (1 + z) * (1 + η + z) := by
  obtain ⟨y, h, y0⟩ := ((c η e z p 1 one_pos).and self_mem_nhdsWithin).exists
  have ⟨e0, e1⟩ := e
  refine ⟨y, y0, h.mono fun ρ h => h.mono fun n h A small => ⟨⟨_, _, _, ⟨by positivity, by positivity, (small.over.mul (S.over_prod _)).pos⟩, by simp,
    η, ⟨e0, by linarith⟩, y, y0, ?_⟩, rfl, rfl, rfl⟩⟩
  filter_upwards [h η e0, eventually_gt_atTop 0] with σ h s0 𝔭 k eq τ valid a b le ⟨lo, hi⟩ V v
  obtain ⟨T, t, o⟩ := exists_on (S.act (.of 1 σ) A)
  obtain ⟨U, s, u, i⟩ := Set.Infinite.exists_subset_countable_infinite (s := Tᶜ) fun h => not_countable_univ (union_compl_self T ▸ t.union h.countable)
  obtain ⟨B, values, hB⟩ := exists_values w g (M := ⊥) t subset_union_left (i.mono fun _ m => ⟨.inr m, s m⟩) o (Class.bot _) (by simp)
  have := HasLim.of_on (t.union u) fun z => (hB z).1
  have ev : Q.Evaluates (𝓢.w + 𝓢.g) (sysOver S f ((S.act (.of 1 σ)).sysMap (Maass.sys ⊤ A))) (sampledSystem₂ ⊤ B) := by simpa [fnOver] using Sample.evaluates_sys values ⊤
  have rank (x) : (sampledSystem₂ ⊤ B).rank x = (Maass.sys ⊤ A).rank := by simp [hB x]
  obtain ⟨δ, d, h⟩ := h τ.a (by simpa using a) τ.b ⟨valid.b, b ▸ le⟩ τ.m valid.m (b ▸ hi) _ _ small ev rank
  filter_upwards [𝓕.eventually_holds τ d, mem_inf_of_left (preimage_mem_comap h)] with ⟨X, Y⟩ ⟨x, holds⟩ h off
  obtain ⟨W, w, samp, d, le⟩ := v.exists_copy (M := sampledSystem₂ ⊤ B * (Q.near σ).plain (box z ρ n)) g
    (by simpa only [eq, map_mul, S.act_prod, sysOver_mul, Sample.plain_twist] using! (ev.mul (Q.evaluates_plain _ _)).of_le (ae_add .. ▸ le_sup_right))
    (fun _ => by simp only [eq, Samp.rank_mul', Pi.mul_apply, Sys.rank_mul, rank, Sample.rank_plain, S.rank_prod]) x off holds.le
  have k0 := valid.k; have := off.2
  refine (le _ (by positivity) _ (by positivity) _ ?_).trans ((b ▸ h W Y w samp d holds.le (by sites) (b ▸ holds.defect)).trans ?_)
  · grw [ge_iff_le, ← show 0 ≤ τ.k + η - ∫ Λ, τ.m Λ by linarith]; exact le_of_eq (by ring)
  · grw [show τ.k + η - (∫ Λ, τ.m Λ) ≤ 1 + η by linarith]; exact le_of_eq (by ring)

theorem exists_entries (p : 0 < z) (e : η ∈ Ioc 0 (1 / 3)) : ∃ (E : ℕ → Entry Q 𝓕) (κ : ℕ → ℝ),
    (∀ u : Member, (∀ i, u.scale i = 1) → Tendsto (fun n => ((S.act u).sysMap (E n).sys, κ n)) (hyperfilter ℕ) (S.variety.pads z)) ∧
      ∀ n, (E n).price = (1 + z) * z / (2 * η) ∧ (E n).bound = (1 + 9 * η) * (1 + z) * (1 + η + z) := by
  obtain ⟨y, y0, h⟩ := exists_entry w g c p e
  have (j : ℕ) := ((h.and (eventually_isBox S p (j.one_div_pos_of_nat))).mono fun _ h => (h.1.and h.2).exists).exists
  choose ρ n h b using this
  replace b u one : S.variety.family.Box (fun j => S.prod ((box z (ρ j) (n j)).map (· * u))) fun _ => z := fun ε e => Nat.hyperfilter_le_atTop <|
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const e).mono fun j l => (b j u one).imp fun _ b => ⟨by simpa using! b.1.mono l l, b.2⟩
  obtain ⟨A, κ, small, tiny, late⟩ := exists_small_tendsto_pads (S := S) (B := fun j => S.prod (box z (ρ j) (n j))) (by simpa only [mul_one, Multiset.map_id'] using b 1 (by simp)) p y0
  choose E s h using fun j => h j _ (small j)
  refine ⟨E, κ, fun u one => tendsto_pads_turn one p (by simpa only [s]) ?_, h⟩
  simpa only [s, map_mul, S.act_prod, zero_add] using! (box_of_small tiny u).mul (b u one)

theorem exists_box {good : ℝ → ℝ → ℕ → Prop} (h : ∀ z ≥ 1, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, good z ρ n) {x : ℝ} (l : 1 ≤ x) :
    ∃ E : Entry Q 𝓕, ∃ z ≥ x, ∃ ρ n, good z ρ n ∧ IsBoxes S z (1 / x) (box z ρ n) ∧
      E.sys = S.prod (box z ρ n) ∧ E.bound ≤ (1 + 1 / x) * z ^ 2 ∧ E.bound ≤ 1 / x * E.price ∧ z ^ 2 ≤ 1 / x * E.price := by
  have p : 0 < 20 * x := by positivity
  obtain ⟨y, y0, k⟩ := exists_entry w g c p (η := 1 / (20 * x)) ⟨by positivity, by gcongr; linarith⟩
  obtain ⟨ρ, k, h, b⟩ := (k.and ((h (20 * x) (by linarith)).and (eventually_isBox S p (ε := 1 / x) (by positivity)))).exists
  obtain ⟨n, k, h, b⟩ := (k.and (h.and b)).exists
  obtain ⟨E, s, price, bound⟩ := k ⊥ (small_one y0.le)
  refine ⟨E, _, by linarith, ρ, n, h, b, s.trans (one_mul _), ?_, ?_, ?_⟩ <;> simp only [price, bound] <;> field_simp <;> nlinarith [sq_nonneg x, pow_le_pow_right₀ l (show 2 ≤ 3 by simp)]

end Pads

variable {Q 𝓕}

theorem exists_pads (w : Q.IsGeneric 𝓢.w) (g : Q.IsGeneric 𝓢.g) (c : 𝓕.CastelnuovoBound Q) {good : ℝ → ℝ → ℝ → ℕ → Prop}
    (h : ∀ z ≥ 1, ∀ ε > 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ n in atTop, good z ε ρ n) : ∃ (𝔭 : Pads S) (bound : ℕ → ℝ), 𝔭.Bound Q 𝓕 bound good := by
  let I := {q : ℚ × ℚ // 0 < (q.1 : ℝ) ∧ (q.2 : ℝ) ∈ Ioc 0 (1 / 3)}
  choose E κ late hE using fun q : I => Pads.exists_entries w g c q.2.1 q.2.2
  choose B hB using fun j : ℕ => Pads.exists_box w g c (fun z l => h z l _ j.one_div_pos_of_nat) (x := j + 1) (by simp)
  obtain ⟨u, onto⟩ := exists_surjective_nat (I × ℕ ⊕ ℕ)
  let e (n) := (u n).elim (fun i => E i.1 i.2) B
  obtain ⟨𝔭, spare, eq⟩ := Pads.exists_list e
  refine ⟨𝔭, (e · |>.bound), spare, fun n => (e n).pos.2.1, fun n => ?_, fun v one z l t ε p => ?_, fun j => ?_⟩
  · obtain ⟨Θ, m, y, p, h⟩ := (e n).hull
    exact ⟨Θ, m, y, p, h.mono fun _ h => (eq n).2 ▸ h 𝔭 n (eq n).1⟩
  · have small : ∀ᶠ η in 𝓝 (0 : ℝ), η < 1 / 3 ∧ (1 + 9 * η) * (1 + z) * (1 + η + z) < (z + 1) ^ 2 + ε ∧ ((z + 1) ^ 2 + ε) * (2 * η) < ε * ((1 + 1 / 2) * (1 / 2)) := by
      refine .and ?_ (.and ?_ ?_) <;> refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by linarith)
    obtain ⟨a, a0, sub⟩ := exists_Ico_subset_of_mem_nhds small (exists_gt _)
    obtain ⟨η, lo, hi⟩ := exists_rat_btwn a0
    obtain ⟨h₁, h₂, h₃⟩ := sub ⟨lo.le, hi⟩
    obtain ⟨b, lt, sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ((Pads.eventually_isPad S (by positivity) p t).and (Ioo_mem_nhdsLT (show 1 / 2 < z by linarith)))
    obtain ⟨y, m⟩ := exists_rat_btwn lt.out
    obtain ⟨pad, y₁, y₂⟩ := sub m
    let q : I := ⟨(y, η), by linarith, lo, h₁.le⟩
    obtain ⟨k, pad⟩ := ((late q v one).eventually pad).exists
    obtain ⟨n, hn⟩ := onto (.inl (q, k))
    have le : (1 + 9 * η) * (1 + y) * (1 + η + y) ≤ (z + 1) ^ 2 + ε := le_trans (by gcongr) h₂.le
    refine ⟨n, κ q k, ?_⟩
    simp only [eq, e, hn, Sum.elim_inl, hE]
    exact ⟨pad, le, le.trans (by rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; exact h₃.le.trans (by gcongr))⟩
  · obtain ⟨i, hi⟩ := onto (.inr j)
    obtain ⟨z, l, ρ, n, h⟩ := hB j
    exact ⟨z, l, ρ, n, i, by simpa only [eq, e, hi, Sum.elim_inr] using h⟩

end RankTwoForms.Heights.Complete
