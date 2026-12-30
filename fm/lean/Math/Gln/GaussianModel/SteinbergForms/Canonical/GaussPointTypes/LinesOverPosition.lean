import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.JointTypeTests
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.TupleEntropy
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Osgood
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Finset
open scoped BigOperators

variable {E F : Lin} [Tensor E] [Tensor F] {Z I Λ α ι : Type} [TopologicalSpace Z] [Finite ι] {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)]
  (c : SitedFieldEmbedding E F) (coord : Λ → F.Sub Unit) (emb : ∀ i, SitedFieldEmbedding E (Ω i)) (M : I → ℝ) {ε : ℝ}

def Fine (G : Set Z) (X : Z → ∀ i, (Ω i).Sub ι) (δ : ℝ) (z : Z) : Prop := ∀ i, ∀ θ > 0, ∀ᶠ y in 𝓝[G] z, distMod θ (X y i) (X z i) ≤ δ

variable (Z) in
structure Lines where
  val : Z → Λ → ∀ i, (Ω i).Sub Unit
  sites (l : Λ) : ∃ T : Set Site, T.Countable ∧ ∀ z i, On T (val z l i)
  pos (i : I) : 0 < M i
  regular : Set Z
  residual : regular ∈ residual Z
  settles : ∃ P : ∀ {ι : Type} [Finite ι], (∀ i, (Ω i).Sub ι) → Prop, Closed P ∧ (∀ z ∈ regular, ∀ l, P (val z l)) ∧
    (∀ {ι : Type} [Finite ι] (f : Mat ι Unit) {X}, P X → ConvergesWithoutRankLoss M f X) ∧
    ∀ (ι : Type) [Finite ι] [Nonempty ι], ∃ Ψ : E.Sub (ι ⊕ Unit), P (emb · Ψ) ∧ ∀ i, Isometric (emb i Ψ)
  good : Set Z
  dense : Dense good
  fine : ∀ z ∈ regular ∪ good, ∀ l, ∀ δ > 0, Fine regular (val · l) δ z
  generic : ∀ z ∈ good, ∀ i, ∃ ψ : SitedFieldEmbedding F (Ω i), ψ.comp c = emb i ∧ ∀ l, ψ (coord l) = val z l i

namespace Lines
variable {c coord emb M} (L : Lines Z c coord emb M)

abbrev tuple [Finite α] (l : α → Λ) (z : Z) (i : I) : (Ω i).Sub (α × Unit) := .pi fun a => L.val z (l a) i

theorem fine_tuple [Fintype α] {l : α → Λ} {δ z} (h : ∀ a, Fine L.regular (L.val · (l a)) δ z) : Fine L.regular (L.tuple l) (Fintype.card α * δ) z :=
  fun i θ p => (eventually_all.2 (h · i θ p)).mono fun y h => (distMod_pi ..).trans_le ((sum_le_sum fun a _ => h a).trans (by simp))

variable [LocallyCompactSpace Z] [T2Space Z] [Complete E] [Complete F] (flat : ∀ A, Flat c.range A)
include flat

set_option maxHeartbeats 600000 in
theorem stable [Fintype α] [Nonempty α] (l : α → Λ) (e : 0 < ε) : ∃ k, ∀ N, ∀ θ₀ > 0, ∃ δ > 0, ∀ᶠ x in ample (Fin N → Z),
    ∃ U : Fin N → Set Z, (∀ b, IsOpen (U b) ∧ x b ∈ U b) ∧ ∀ᶠ i in comap M atTop, ∀ θ ≥ θ₀, ∀ Y s, letI t z := mark (θ * M i) (L.tuple l z i) Y
      (∀ b, (∃ z ∈ U b ∩ L.good, t z ≤ s + ε) ∧ ∃ z ∈ U b ∩ L.good, s - ε ≤ t z) →
        ∀ z : Fin N → Z, (∀ b, z b ∈ U b ∧ ∀ a, Fine L.regular (L.val · (l a)) δ (z b)) → #{b | 2 * ε < |t (z b) - s|} ≤ k := by
  classical
  obtain ⟨P, closed, mem, settles, packing⟩ := L.settles
  obtain ⟨T, cT, oT⟩ : ∃ T : Set Site, T.Countable ∧ ∀ z i, On T (L.tuple l z i) := by
    choose T c o using L.sites
    exact ⟨⋃ a, T (l a), Set.countable_iUnion fun _ => c _, fun z i => Class.pi _ fun a => On.mono (o _ z i) (Set.subset_iUnion (T <| l ·) a)⟩
  obtain ⟨Ψ, oΨ, mΨ, iso⟩ : ∃ Ψ : E.Sub (α × Unit ⊕ Unit), On Tᶜ Ψ ∧ P (emb · Ψ) ∧ ∀ i, Isometric (emb i Ψ) := by
    obtain ⟨Ψ, m, k⟩ := packing (α × Unit)
    obtain ⟨g, o⟩ := exists_on_compl cT Ψ
    exact ⟨_, o, by simpa using closed.perm g m, fun i => by simpa using (k i).perm g⟩
  obtain ⟨B, eB⟩ : ∃ B : Z → ∀ i, (Ω i).Sub Unit, ∀ z i, B z i = pack (emb i Ψ) (L.tuple l z i) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨A, gen⟩ : ∃ A, ∀ z ∈ L.good, ∀ i, ∃ ψ : SitedFieldEmbedding F (Ω i), ψ.comp c = emb i ∧ ψ A = B z i :=
    ⟨pack (c Ψ) (.pi fun a => coord (l a)), fun z m i => (L.generic z m i).imp fun ψ h => ⟨h.1, by simp [eB, ← h.1, h.2]⟩⟩
  obtain ⟨S, cS, ⟨oA, oS⟩, TS⟩ := Site.exists_large (((eventually_on A).and (eventually_on Ψ)).and (show ∀ᶠ S in Site.large, T ⊆ S from ⟨T, cT, fun _ l _ => l⟩))
  have oB (z i) : On S (B z i) := eB .. ▸ Class.pack _ ((emb i).on oS) (On.mono (oT z i) TS)
  obtain ⟨g, cop, -⟩ := exists_copies ℕ Set.countable_empty cS Set.countable_empty (Set.empty_disjoint _)
  obtain ⟨C, entropy⟩ := (flat A).volume_le
  have n0 : (0 : ℝ) < Nat.card (α × Unit) := mod_cast Nat.card_pos
  obtain ⟨m, m0, k, η, η0, stable⟩ := exists_stable (rk A) C (div_pos e n0)
  refine ⟨k, fun N θ₀ p => ?_⟩
  have small {η} (p : 0 < η) : ∃ δ > (0 : ℝ), N * (m * (Fintype.card α * δ)) < η ∧ Fintype.card α * δ < η :=
    ((ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)).and (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))).exists_gt
  have fine {δ z} (h : ∀ a, Fine L.regular (L.val · (l a)) δ z) : Fine L.regular B (Fintype.card α * δ) z := fun i θ p => (L.fine_tuple h i θ p).mono fun y h => by
    grw [eB, eB, (iso i).distMod_le ((emb i).on oΨ) (by simpa using oT ..) (by simpa using oT ..) p, h]
  let X (x : Fin N → Z) (i) := Lin.Sub.pi fun b => power g m (B (x b) i)
  have close {x y : Fin N → Z} {i θ δ} (p : 0 < θ) (h : ∀ b, distMod θ (B (x b) i) (B (y b) i) ≤ δ) (f : Mat _ Unit) :
      |test θ f (X x i) - test θ f (X y i)| ≤ N * (m * δ) := (abs_test_sub_le ..).trans ((distMod_pi ..).trans_le ((sum_le_sum fun b _ =>
    (distMod_power cop (oB ..) (oB ..) p).trans (mul_le_mul_of_nonneg_left (h b) m.cast_nonneg)).trans (by simp)))
  have unif (s : Finset (Fin N)) := uniform (G := {x : Fin N → Z | ∀ b, x b ∈ L.regular}) (X := X) (f := ∑ b ∈ s, .pull (b, ·))
    (eventually_all.2 fun b => tendsto_residual_of_isOpenMap (continuous_apply b) (isOpenMap_eval b) L.residual) L.pos
    (fun x r => settles _ (closed.pi fun b => closed.finsetInf _ fun _ => closed.perm _ (by
      simpa only [funext (eB _), pack] using closed.map .snd (closed.inf mΨ (closed.comap .fst (closed.pi fun a => mem _ (r b) (l a)))))))
    (fun i θ p x r => Metric.tendsto_nhds.2 fun η q => by
      obtain ⟨δ, d, lt, -⟩ := small q
      exact (eventually_all.2 fun b => (ContinuousWithinAt.tendsto_nhdsWithin (s := {x : Fin N → Z | ∀ b, x b ∈ L.regular}) (t := L.regular)
        (continuous_apply b).continuousWithinAt fun _ h => h b).eventually
        (fine (fun a => L.fine _ (.inl (r b)) _ δ d) i θ p)).mono fun y h => (close p h _).trans_lt lt) (div_pos η0 three_pos) p
  obtain ⟨δ, d, lt, lt'⟩ := small (div_pos η0 three_pos)
  refine ⟨δ, d, (dense_of_mem_residual (eventually_all.2 unif)).mono fun x h => ?_⟩
  obtain ⟨V, v, unif⟩ := (eventually_all.2 h).exists_mem_of_smallSets
  obtain ⟨U, u, sub⟩ := isOpen_pi_iff'.1 isOpen_interior x (mem_interior_iff_mem_nhds.2 v)
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset (set_pi_mem_nhds Set.finite_univ fun b _ => (u b).1.mem_nhds (u b).2) fun y i =>
    ⟨U, fun b => ⟨(u b).1, i b trivial⟩, (eventually_all.2 unif).mono fun i unif θ big Y s both z mz => ?_⟩)
  have θ0 := mul_pos (p.trans_le big) (L.pos i)
  have pick {z V θ} (h : ∀ a, Fine L.regular (L.val · (l a)) δ z) (v : V ∈ 𝓝 z) (p : 0 < θ) :
      ∃ y ∈ L.regular, y ∈ V ∧ distMod θ (B y i) (B z i) ≤ Fintype.card α * δ :=
    have := mem_closure_iff_nhdsWithin_neBot.1 (dense_of_mem_residual L.residual z)
    (eventually_mem_nhdsWithin.and (Eventually.and (mem_nhdsWithin_of_mem_nhds v) (fine h i θ p))).exists
  let W (b) := (B · i) '' {z ∈ U b | ∀ a, Fine L.regular (L.val · (l a)) δ z}
  have good {b z} (h : z ∈ U b ∩ L.good) : B z i ∈ W b := ⟨z, ⟨h.1, fun _ => L.fine _ (.inr h.2) _ _ d⟩, rfl⟩
  have steady : Steady (rk A) C m η S g (θ * M i) W := by
    refine ⟨cS, cop, θ0, fun ⟨_, _, e⟩ => e ▸ oB .., ?_, fun {x y} s a b => ?_, ?_⟩
    · rintro b _ ⟨z, ⟨-, h⟩, rfl⟩
      obtain ⟨w, gw, near⟩ := L.dense.inter_nhds_nonempty (eventually_nhdsWithin_iff.1 (fine h i 1 one_pos)).eventually_nhds
      obtain ⟨y, r, a, b⟩ := pick (fun _ => L.fine _ (.inr gw) _ _ d) near one_pos
      obtain ⟨ψ, -, e⟩ := gen w gw i
      have := abs_rk_sub_le_distMod (θ := 1) (B z i) (B w i)
      grw [distMod_triangle _ (B y i) _, b, distMod_comm, a r, ← e, ψ.rk_eq] at this
      linarith
    · choose x mx ex using a
      choose y my ey using b
      choose x' rx ux dx using fun b => pick (θ := m * θ * M i) (mx b).2 ((u b).1.mem_nhds (mx b).1) (by rw [mul_assoc]; positivity)
      choose y' ry uy dy using fun b => pick (θ := m * θ * M i) (my b).2 ((u b).1.mem_nhds (my b).1) (by rw [mul_assoc]; positivity)
      have := unif s (m * θ) (big.trans (le_mul_of_one_le_left (p.le.trans big) (mod_cast m0))) x' ⟨interior_subset (sub fun b _ => ux b), rx⟩ y'
        ⟨interior_subset (sub fun b _ => uy b), ry⟩
      have q : 0 < m * θ * M i := by rw [mul_assoc]; positivity
      simp only [volume_eq_test, ← ex, ← ey, ← mul_assoc]
      linarith [abs_le.1 (close q dx (∑ b ∈ s, .pull (b, ·))), abs_le.1 (close q dy (∑ b ∈ s, .pull (b, ·)))]
    · choose w mw using fun b => L.dense.inter_open_nonempty _ (u b).1 ⟨_, (u b).2⟩
      choose ψ ext e using fun b => gen _ (mw b).2 i
      exact ⟨(ψ · A), fun b => by simpa only [e] using good (mw b), entropy cop oA ext m _ (by positivity)⟩
  obtain ⟨Y', eq⟩ := (iso i).exists_mark cT ((emb i).on oΨ) Y
  replace eq (z) : mark (θ * M i) (B z i) Y' = _ := eB .. ▸ eq (θ * M i) _ (oT z i)
  refine (card_le_card fun b h => ?_).trans (stable steady Y' ((s + ε) / Nat.card (α × Unit)) ((s - ε) / Nat.card (α × Unit))
    (fun b => let ⟨z, m, l⟩ := (both b).1; ⟨_, good m, by rw [eq]; gcongr⟩) fun b => let ⟨z, m, l⟩ := (both b).2; ⟨_, good m, by rw [eq]; gcongr⟩)
  simp only [mem_filter, mem_univ, true_and] at h ⊢
  refine ⟨B (z b) i, ⟨_, mz b, rfl⟩, fun k => h.not_ge ?_⟩
  rw [eq, ← sub_div, ← add_div, Set.mem_Icc, div_le_div_iff_of_pos_right n0, div_le_div_iff_of_pos_right n0] at k
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Lines

variable {c coord emb M} [Countable I] {𝒰 : Ultrafilter I} (V : ValuedProd 𝒰 Ω M) {Q P Γ : Type} [TopologicalSpace Q]

theorem exists_marks (pos : ∀ i, 0 < M i) (Y : V.K.Mod ι) : ∃ N : ∀ i, (Ω i).Mod ι, ∀ X : ∀ i, (Ω i).Sub ι, ∀ θ > 0,
    Tendsto (fun i => mark (θ * M i) (X i) (N i)) 𝒰 (𝓝 (mark θ (V.lim X) Y)) := by
  obtain ⟨R, rfl⟩ := exists_image Y
  obtain ⟨R, _, rfl⟩ := V.exists_lim R
  refine ⟨fun i => (lat (R i)).map .snd, fun X θ p => ?_⟩
  convert (V.tendsto_len (.of_forall pos) X R 1 .snd p).div_const θ using 2
  · simp [mark, div_div, mul_comm]
  · rw [mark, IsScalingEmbedding.lat_map_snd, sup_comm (_ ⊓ _), ← sup_inf_assoc_of_le _ (ball_le_ball p.le), sup_comm, len_inf_of_le (by simp)]; simp

def Lines.HasRemezBoundOnLines (L : Lines Z c coord emb M) (𝒢 : Gauss V.K Q P c) (q : Q) (O : Set Z) : Prop := ∀ {α : Type} [Fintype α] [Nonempty α] (l : α → Λ),
  ∃ X : P → ∀ i, (Ω i).Sub (α × Unit), (∀ y, 𝒢.val y (.pi fun a => coord (l a)) = V.lim (X y)) ∧ ∀ z ∈ O, ∀ U ∈ 𝓝 z, ∀ ε > 0, ∃ A ∈ 𝓝 q, ∀ θ > 0,
    ∀ Y : ∀ i, (Ω i).Mod _, ∀ᶠ y in 𝒢.mean.ae, 𝒢.pos y ∈ A → ∀ᶠ i in 𝒰,
      (∃ z ∈ U ∩ L.good, mark (θ * M i) (L.tuple l z i) (Y i) ≤ mark (θ * M i) (X y i) (Y i) + ε) ∧
      ∃ z ∈ U ∩ L.good, mark (θ * M i) (X y i) (Y i) - ε ≤ mark (θ * M i) (L.tuple l z i) (Y i)

variable {V} in
theorem Lines.imitated [LocallyCompactSpace Z] [T2Space Z] [Complete E] [Complete F] (L : Lines Z c coord emb M) (flat : ∀ A, Flat c.range A)
    (big : Tendsto M 𝒰 atTop) {𝒢 : Gauss V.K Q P c} {q O} (remez : L.HasRemezBoundOnLines V 𝒢 q O)
    {line : Γ → Z} {cm : Γ → Λ → E.Sub Unit} (value : ∀ γ l, 𝒢.emb (cm γ l) = V.lim (L.val (line γ) l))
    {𝒟} {𝒞 : ∀ N, Filter (Fin N → Γ)} (each : ∀ N b, Tendsto (· b) (𝒞 N) 𝒟) (general : ∀ N, Tendsto (line ∘ ·) (𝒞 N) (ample _))
    (inside : ∀ᶠ γ in 𝒟, line γ ∈ O) (fine : ∀ l, ∀ δ > 0, ∀ᶠ γ in 𝒟, Fine L.regular (L.val · l) δ (line γ)) : 𝒢.Imitated coord q cm 𝒞 := by
  intro α _ l ε e
  have := Fintype.ofFinite α
  obtain _ | _ := isEmpty_or_nonempty α
  · have z (X : V.K.Sub (α × Unit)) : X = ⊥ := by ext x; simp [Subsingleton.elim x 0]
    exact .of_forall fun _ _ _ => .of_forall fun _ => ⟨_, univ_mem, fun _ _ _ => .of_forall fun _ _ => by
      simp only [z (𝒢.emb _), z (𝒢.val _ _)]; simp [e.le]⟩
  have e3 := div_pos e three_pos
  obtain ⟨k, h⟩ := L.stable flat l e3
  obtain ⟨X, lim, remez⟩ := remez l
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop.atTop_mul_const e3).eventually_ge_atTop (k * Nat.card (α × Unit) : ℝ)] with N N0 many θ₀ p
  obtain ⟨δ, d, h⟩ := h N θ₀ p
  filter_upwards [(general N).eventually h, eventually_all.2 fun b => (each N b).eventually (eventually_all.2 fun a => fine (l a) δ d),
    eventually_all.2 fun b => (each N b).eventually inside] with γ ⟨U, u, h⟩ fine inside
  choose A mA remez using fun b => remez _ (inside b) _ ((u b).1.mem_nhds (u b).2) _ e3
  refine ⟨_, iInter_mem.2 mA, fun θ le Y => ?_⟩
  have θ0 := p.trans_le le
  obtain ⟨Y', t⟩ := exists_marks V L.pos Y
  filter_upwards [eventually_all.2 (remez · θ θ0 Y')] with y both m
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity), lim]
  have const (b) : 𝒢.emb (.pi fun a => cm (γ b) (l a)) = V.lim (L.tuple l ((line ∘ γ) b)) := by simp [value, Lines.tuple]
  simp only [const]
  refine le_of_tendsto (tendsto_finsetSum _ fun b _ => ((t _ θ θ0).sub (t _ θ θ0)).abs) ?_
  filter_upwards [big.le_comap h, eventually_all.2 fun b => both b (Set.mem_iInter.1 m b)] with i h both
  replace h := Nat.cast_le (α := ℝ).2 (h θ le _ _ both _ fun b => ⟨(u b).2, fine b⟩)
  have bound (X) : mark (θ * M i) X (Y' i) ∈ Set.Icc (0 : ℝ) (Nat.card (α × Unit)) :=
    ⟨mark_nonneg _ _ (mul_pos θ0 (L.pos i)).le, (mark_le_rk _ _ (mul_pos θ0 (L.pos i))).trans (rk_le_card _)⟩
  grw [← h, natCast_card_filter, sum_mul] at many
  refine le_trans ?_ ((add_le_add_left many (∑ _ : Fin N, 2 * (ε / 3))).trans (by simp; linarith))
  rw [← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  split_ifs
  · linarith [abs_sub_le_of_le_of_le (bound (L.tuple l ((line ∘ γ) b) i)).1 (bound _).2 (bound (X y i)).1 (bound _).2]
  · linarith

end SteinbergForms.Canonical.Types
