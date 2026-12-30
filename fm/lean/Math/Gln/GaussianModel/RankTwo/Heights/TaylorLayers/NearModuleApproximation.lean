import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.LimitField
import Gln.GaussianModel.RankTwo.Heights.Sizes.Defs
import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Basic

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations hiding red
open GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Lin.Sub Filter Topology ValuedField MeasureTheory FinModule
open Finset (sum_le_sum)

theorem exists_grid {O : Set Posn} (m : MeasurableSet O) {ξ} {ℓ ℓ' a : ℝ} (h : a * ℓ < volume.real (O ∩ boxAt ξ ℓ)) {N} {c : Fin N → Posn} (t : Tiling ℓ ℓ' c) :
    ∃ x ∈ boxAt ξ ℓ', a * N < ∑ k, O.indicator 1 (x + c k) := by
  have j k (_ : k ∈ Finset.univ) : IntegrableOn (fun x => O.indicator (1 : Posn → ℝ) (x + c k)) (boxAt ξ ℓ') :=
    (integrable_const (1 : ℝ)).indicator (measurable_add_const (c k) m)
  contrapose! h
  have := setIntegral_mono_on (integrable_finsetSum _ j) (integrable_const _) measurableSet_boxAt h
  simp only [integral_finsetSum _ j, integral_boxAt_add] at this
  rw [← t.integral_eq (f := O.indicator 1) ((integrable_const (1 : ℝ)).indicator m), integral_indicator_one m, measureReal_restrict_apply m, integral_boxAt_const t.pos.le] at this
  exact this.trans_eq (by rw [← t.card_mul, Fintype.card_fin]; ring)

theorem abs_mean_le {O : Set Posn} {N : ℕ} {x : Fin N → Posn} {f : Posn → ℝ} {y b ε η : ℝ} (n : 0 < N) (most : (1 - ε) * N ≤ ∑ k : Fin N, O.indicator 1 (x k)) (e : 0 ≤ η)
    (all : ∀ u, |f u - y| ≤ b) (h : ∀ k, x k ∈ O → |f (x k) - y| ≤ η) : |(∑ k : Fin N, f (x k)) / N - y| ≤ η + b * ε := by
  have := (Finset.abs_sum_le_sum_abs ..).trans <| sum_le_sum (s := .univ) (f := fun k => |f (x k) - y|) (g := fun k => η + b - b * O.indicator 1 (x k)) fun k _ => by
    by_cases m : x k ∈ O <;> simp [m, h, le_add_of_nonneg_of_le e (all _)]
  have p := (abs_nonneg _).trans (all 0)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at this
  rw [div_sub' (by positivity), abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]; linear_combination this + b * most

theorem abs_excMod_sub_le {K : Lin} [Tensor K] [ValuedField K] {α : Type} [Finite α] {θ : ℝ} (p : 0 < θ) (Z : K.Sub _) (A B) :
    |excMod θ (Z.map (piInr α)) A - excMod θ (Z.map (piInr α)) B| ≤ Nat.card α :=
  have le (A) : excMod θ (Z.map (piInr α)) A ≤ Nat.card α := (excMod_le_rk _ _).trans (by simpa using rk_mono (le_top (a := Z)))
  abs_sub_le_of_nonneg_of_le (excMod_nonneg _ _) (le A) (excMod_nonneg _ _) (le B)

def copiesOf {k : Lin} [Tensor k] {ι : Type} [Finite ι] (c : ℕ → Equiv.Perm Site) (Ψ : ℕ → k.Sub ι) (n : ℕ) : k.Sub ι := perm (c n.unpair.1) (Ψ n.unpair.2)

variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {Y : Coordinate W} {R : S.Realises Y} {j : SitedFieldEmbedding S.const.lin E}
  {ι : Type} [Finite ι] {𝒢 : Ground Q R j} {F : Far W} (𝓠 : 𝒢.AtPrime F) {θ δ ε ℓ : ℝ} {ξ : Posn} {T : Set Site} {N : ℕ} {w : Fin N → Posn}

theorem embAt_principalPosition (u) : 𝓠.embAt (principalPosition u) = 𝓠.emb u := SitedFieldEmbedding.ext fun _ _ X => by
  obtain ⟨A, a, rfl⟩ := 𝒢.exists_germ X
  rw [𝓠.embAt_germ _ a, 𝓠.emb_germ _ a]

include 𝓠 in
theorem excMod_lim_const (X Z : L.Sub ι) (p : 0 < θ) : excMod θ (F.limit.lim fun _ => X) (F.limit.lim fun _ => Z) = exc X Z := by
  have q := div_pos p 𝓠.unit_pos
  simpa [𝓠.unit_pos.ne'] using tendsto_nhds_unique (𝓠.tendsto_reductionRankModulo (fun _ => X) (fun _ => Z) q) ((Q.tendsto_reductionRankModulo (P := ⊤) trivial trivial q).comp 𝓠.tendsto_huge)

def near : SitedFieldEmbedding L F.K := F.limit.diagPoint.toSitedFieldEmbedding fun ι _ X Z => by
  simpa [← F.limit.diagPoint_apply, exc] using (excMod_lim_const 𝓠 X Z one_pos).ge.trans (reducedExcess_le_excess _ _)

theorem near_apply (X : L.Sub ι) : near 𝓠 X = F.limit.lim fun _ => X := F.limit.diagPoint_apply X

theorem isTrivial_near : IsTrivial (near 𝓠) := fun _ _ X Z _ p => by rw [near_apply, near_apply, excMod_lim_const 𝓠 X Z p]

theorem Imitates.reduce {X : L.Sub ι} {A : Posn → L.Sub ι} (h : Imitates Q Θ.field T (δ / 𝓠.unit) ξ w ε X A) (c : T.Countable) (p : 0 < δ) (n : 0 < N)
    {a : Posn → F.K.Sub ι} (has : ∀ u, HasLim fun i => A (u + (F.p i).frob)) (eq : ∀ u, (F.limit.lim fun i => A (u + (F.p i).frob)) = a u) {Z} (z : On Tᶜ Z) :
    ((near 𝓠).range Z → exc Z (near 𝓠 X) ≤ (∑ k : Fin N, excMod δ Z (a (ξ + w k))) / N + 2 * ε) ∧
      ∀ θ > 0, (∑ k : Fin N, excMod θ Z (a (ξ + w k))) / N ≤ excMod θ Z (near 𝓠 X) + 2 * ε + 3 * Nat.card ι * θ / δ := by
  have u := 𝓠.unit_pos
  have lim (Z : F.I → L.Sub ι) [HasLim Z] {θ} (t : 0 < θ) := (tendsto_finsetSum .univ fun k _ =>
    𝓠.tendsto_reductionRankModulo (fun i => A (ξ + w k + (F.p i).frob)) Z (div_pos t u)).div_const (N : ℝ)
  simp only [eq, div_mul_cancel₀ _ u.ne'] at lim
  replace h := And.intro @h.le @h.ge
  simp only [meanRankModulo, Fintype.card_fin] at h
  have le {Z} (z : On Tᶜ Z) := ge_of_tendsto ((lim (fun _ => Z) p).add_const ε) (𝓠.tendsto_huge.eventually (h.1 le_top trivial z))
  have ge {Z} (z : On Tᶜ Z) {θ} (t : 0 < θ) : (∑ k : Fin N, excMod θ (a (ξ + w k)) Z) / N ≤ excMod θ (near 𝓠 X) Z + ε + 3 * Nat.card ι * θ / δ := by
    obtain ⟨Z, _, o, rfl⟩ := F.limit.exists_lim_off c z
    refine (le_of_tendsto_of_tendsto (lim Z t) (((𝓠.tendsto_reductionRankModulo (fun _ => X) Z (div_pos t u)).add_const ε).add_const _)
      ((𝓠.tendsto_huge.eventually (Q.huge_le (h.2 (div_pos t u)))).mono fun i h => h _ (o i))).trans_eq ?_
    rw [near_apply]; field_simp
  have r₁ := le (On _).bot
  simp only [F.limit.lim_bot, excMod_bot _ p, excess_bot₂] at r₁
  have r₂ : (∑ k : Fin N, rk (a (ξ + w k))) / N ≤ rk X + ε + 3 * Nat.card ι * 0 / δ :=
    ge_of_tendsto (Continuous.continuousWithinAt (f := fun θ => rk X + ε + 3 * Nat.card ι * θ / δ) (s := .Ioi 0) (by fun_prop))
      (eventually_nhdsWithin_of_forall fun θ t => by simpa [excMod_bot _ t] using ge (On _).bot t)
  have swap {θ} (t : 0 < θ) : (∑ k : Fin N, excMod θ Z (a (ξ + w k))) / N =
      (∑ k : Fin N, excMod θ (a (ξ + w k)) Z) / N + rk Z - (∑ k : Fin N, rk (a (ξ + w k))) / N := by
    simp [excMod_swap (a _) Z t, Finset.sum_add_distrib, sub_div, add_div, n.ne']
  refine ⟨fun m => ?_, fun θ t => by linarith [swap t, ge z t, excMod_swap (near 𝓠 X) Z t, (near 𝓠).rk_eq X]⟩
  obtain ⟨Z, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 m
  have := le ((near 𝓠).on_iff.1 z)
  rw [← near_apply 𝓠] at this
  rw [swap p, (near 𝓠).excess_hom_eq, (near 𝓠).rk_eq, excess_swap₂]; linear_combination this + r₂

def IsPresentedOnInterval (pad : Set Site) (ρ : ℝ) (m : ℕ) (δ ε H : ℝ) (Ψ : ℕ → F.K.Sub (Unit ⊕ Unit)) : Prop := ∃ (Φ : Fin m → E.Sub (Unit ⊕ Unit)) (ξ : Posn) (ℓ v θ : ℝ) (O : Set Posn),
  (∀ n, 𝒢.BothSizesLeCost (H * ℓ) (Φ n)) ∧ 1 ≤ H * ℓ ∧ |ξ.1| ≤ ρ ∧ ℓ ∈ Set.Ioc 0 (volOf 2⁻¹) ∧ 0 < v ∧ δ ≤ θ ∧ MeasurableSet O ∧ (1 - ε) * ℓ < volume.real (O ∩ boxAt ξ ℓ) ∧ ∀ u ∈ O,
    FinModule.Alike pad (ε * δ * v) (presented θ v fun n : Option (Fin m) => n.elim ⊥ (𝓠.embAt u <| Φ ·)) (presented θ v fun n : Option (Fin m) => n.elim ⊥ (Ψ ·))

theorem exists_hasImitation [Imitations Q] [HasCopies L] (ρ : ℝ) (m : ℕ) (e : 0 < ε) : ∃ C > 0, ∀ (pad U : Set Site) (c : ℕ → Equiv.Perm Site) (δ Δ H : ℝ) (Ψ),
    pad.Countable → U.Countable → Copies pad U c → (∀ n, On (pad ∪ U) (Ψ n)) → δ ∈ Set.Ioc 0 1 → Δ ∈ Set.Ioc 0 1 → IsPresentedOnInterval 𝓠 pad ρ m δ ε H Ψ →
      HasImitation (near 𝓠) Θ.field pad m (Δ * δ) ((3 + 4 * m / Δ) * ε) (C * H) (copiesOf c Ψ) := by
  obtain ⟨C, pos, imitate⟩ := Imitations.out (Q := Q) (Unit ⊕ Unit) (Fin m) (ρ + 1) e
  have unit := 𝓠.unit_pos
  refine ⟨C * (1 + 1 / 𝓠.unit), by positivity, fun pad U c δ Δ H Ψ cp cU copies on ⟨p, p'⟩ ⟨q, q'⟩ ⟨Φ, ξ, ℓ, v, θ, O, cost, big, hξ, ⟨l, l'⟩, hv, deep, meas, most, alike⟩ => ?_⟩
  obtain ⟨U', cU', d, o⟩ := exists_on_union pad (pi Φ)
  obtain ⟨γ, new, same⟩ := exists_copies_extend copies cp cU cU' d
  let k (n : Fin m) : Fin m := ⟨n.1.unpair.2, n.1.unpair_right_le.trans_lt n.2⟩
  choose A fn germ using fun n : Fin m => 𝒢.exists_germ (perm (γ n.1.unpair.1) (Φ (k n)))
  have more : H * ℓ ≤ (1 + 1 / 𝓠.unit) * (H * ℓ) := le_mul_of_one_le_left (by linarith) (by simpa using unit.le)
  have sized (n i) : 𝒢.Sized i ((1 + 1 / 𝓠.unit) * (H * ℓ)) (Fun.const E (𝒢.germ (A n))) := by
    rw [germ, SitedFieldEmbedding.map_perm]; exact 𝒢.mono (𝒢.perm (cost (k n) i) _) more
  obtain ⟨ℓ', N, w, tiles, h⟩ := imitate Θ.field (fun n => Square.mirror Θ (A n)) _ (Δ * δ / 𝓠.unit) ℓ pad le_rfl
    (fun n => ⟨(fn n).mirror.1, (Square.cost_heightBounds_iff.2 ⟨(𝒢.cost₁ (fn n)).1 (sized n 0), (𝒢.cost₂ (fn n)).1 (sized n 1)⟩).mirror (fn n).2⟩)
    (by positivity) (by grw [← big, p', q']; simp) (big.trans more) l ((sideOf_le_iff (by simp)).2 l') cp
  have hN : 0 < N := Nat.pos_of_ne_zero fun z => l.ne (by simpa [z] using tiles.card_mul)
  obtain ⟨x, hx, grid⟩ := exists_grid meas most tiles
  obtain ⟨T, X, cT, dT, low, h⟩ := h x (by
    rw [abs_le] at hξ ⊢; constructor <;> linarith [hx.1.1, hx.1.2, tiles.fst_le ⟨0, hN⟩, tiles.fst_nonneg ⟨0, hN⟩, (sideOf_le_iff (by simp)).2 l'])
  choose T' cT' dT' close using fun u : {k // x + w k ∈ O} => exists_sites_of_copies (alike _ u.2) (b := none) ⟨rfl, rfl⟩ new cp (cU.union cU')
    (Option.rec ⟨(On _).bot, (On _).bot⟩ fun n => ⟨(𝓠.embAt _).on (On.mono (map_pull_pi (X := Φ) n ▸ (On _).map o) (by gcongr; simp)), On.mono (on n) (by gcongr; simp)⟩) m
  let X' (n : ℕ) := if h : n < m then X ⟨n, h⟩ else ⊥
  have hH : 0 < H := pos_of_mul_pos_left (by linarith) l.le
  refine ⟨X', T ∪ ⋃ u, T' u, cT.union (Set.countable_iUnion cT'), dT.union_right (Set.disjoint_iUnion_right.2 dT'), fun n => ?_, ?_⟩
  · simp only [X']; split_ifs
    exacts [⟨(low _).1, (low _).2.1, (low _).2.2.trans_eq (by field_simp)⟩, ⟨Θ.field.bot, Bdl.bot, by rw [ht_bot]; positivity⟩]
  refine .of_and fun α _ n g Z lt fix z => ?_
  lift n to α → Fin m using lt
  have has (u n) : HasLim fun i => Square.mirror Θ (A n) (u + (F.p i).frob) := (fn n).mirror.sites.elim fun _ h => .of_on h.1 fun _ => h.2 _
  obtain ⟨le, ge⟩ := (h α n g fun a s m => fix a s (.inl m)).reduce 𝓠 cT (mul_pos q p) hN (a := fun u => tuple n g fun n => perm (γ n.1.unpair.1) (𝓠.embAt u (Φ (k n))))
    (by unfold tuple; infer_instance) (fun u => by simp [tuple, ← 𝓠.embAt_germ u (fn _), germ]) (Z := Z.map (piInr α)) ((On _).map (On.mono z (by simp)))
  have mean {s} (t : 0 < s) (t' : s ≤ 1) := abs_mean_le (y := excMod (s * (Δ * δ)) (Z.map (piInr α)) (tuple (n · |>.1) g (copiesOf c Ψ))) (b := Nat.card α)
    (f := fun u => excMod (s * (Δ * δ)) (Z.map (piInr α)) (tuple n g fun n => perm (γ n.1.unpair.1) (𝓠.embAt u (Φ (k n)))))
    (η := Nat.card α * (4 * m / Δ * ε / s)) hN grid.le (by positivity) (fun _ => abs_excMod_sub_le (by positivity) ..) fun u i => by
      have := close ⟨u, i⟩ α (n · |>.1.unpair.1) (some <| k <| n ·) g Z (s * (Δ * δ)) (fun a => (Nat.unpair_left_le _).trans_lt (n a).2)
        (fun a s m => fix a s (.inr (Set.mem_iUnion_of_mem _ m))) (On.mono z (Set.compl_subset_compl.2 (Set.subset_union_of_subset_right (Set.subset_iUnion ..) _)))
        (by positivity) (by grw [t', q']; simpa)
      simp only [tuple, copiesOf, fun i n => On.congr (on n) (same i)]
      exact ((le_div_iff₀' (by positivity)).2 this).trans_eq (by field_simp)
  rw [show tuple (n · |>.1) g (fun n => near 𝓠 (X' n)) = near 𝓠 (tuple n g X) by simp [tuple, X']]
  refine ⟨fun i => ?_, fun s t t' => ?_⟩
  · have := (abs_le.1 (mean one_pos le_rfl)).2
    rw [one_mul] at this; linear_combination le (Class.map _ i) + this
  · have cancel : 3 * Nat.card (α × (Unit ⊕ Unit)) * (s * (Δ * δ)) / (Δ * δ) = Nat.card α * (6 * s) := by simp; field_simp; ring
    linear_combination ge (s * (Δ * δ)) (by positivity) + (abs_le.1 (mean t t')).1 + cancel + 3 * (Nat.card α : ℝ) * le_div_self e.le t t'

end RankTwoForms.Heights.Thick
