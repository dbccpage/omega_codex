import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.FunctionalHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.SummandTwists
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.FiniteApproximation

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Rays

open CategoryTheory RamanujanBound QuaternionForms Filter
open Transport (IsAmple)
open Robustness.Values (Bed Hall stage)
open Robustness.Ranks (IsRank)
open Robustness.Covers (Cvx)
open Robustness.Compare (hit LatticeWithQuotients Order IsClear)
open Robustness.Link (kos)
open Robustness.Exact (off)

variable {P K ι κ : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] [Fintype κ] [DecidableEq κ] {d n : ℕ} {𝕏 : Summit.Model P d} {H : (convex P).Convex} {a b c : Deg H} {η δ ε m : ℝ}

theorem clear_sub {W} {Z : κ → GrMod (𝕏.self.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (e : W ⟶ Strong.piMod Z) (inj : Function.Injective (e.app (a + c)).hom) (cv : Cvx (b - a))
    (l : ∀ w : Fin (d + 1) → _, Products.Lat.Divides 𝕏.self w ↑(b - a) (d • (b - a).1) → ∑ l, kos Rk (Z l) (𝕏.self.all.cen (b - a) <| w ·) (b - a) (a + c) ≤ .ofReal η) : Clear (W.twist c) a b η := by
  obtain ⟨w, chart, -⟩ := 𝕏.self.all.params cv
  refine ⟨(𝕏.self.all.of (b - a) <| w ·), fun _ => Tests.Filtration.of_mem .., le_trans ?_ ((StrongRankDescent.socle_le_kos (a := a + c) (b := b + c) (𝕏.self.all.cen (b - a) <| w ·) (by simp) (by module)).trans
    ((Robustness.Compare.kos_pi Z fun _ => Tests.Filtration.of_mem ..).trans (l w (Products.Spans.divides_of_isChart _ chart))))⟩
  apply Robustness.Link.gauge_le Rk (e.app (a + c)).hom
  exact fun v k => ⟨(Submodule.mem_iInf _).2 fun i => (Products.Rough.hom_act e _ v).symm.trans ((congrArg _ ((Submodule.mem_iInf _).1 k i)).trans (map_zero _)), fun z => inj (z.trans (map_zero _).symm)⟩

theorem serene_of_pow_dvd_ramDeg [NeZero d] {𝕋 : Summit.Near.EvenSiteBaseChange 𝕏.self} {χ 𝒯 𝓞 h W} {T : Pairs.Leaf H 𝕋 χ} (k : T.IsTorsionReduced 𝒯 𝓞 h n (.ofReal η)) {Γ : Bed H 𝕋}
    (odd : ∃ ι, Γ.R.IsRowMatrixModel T.V ι ∧ ∀ a, Weak.ample H a → Weak.Invariant ((T.Y.row a).map (ι a))) (finite : ∀ a, Cvx a → elen (T.V.obj a) ≠ ⊤)
    (kills : ∀ a, Cvx a → Cvx (a + W) → T.V.act a (a + W) (𝕏.self.all.of W 1) = 0) (pos : 0 ≤ η ∧ 0 ≤ m) (size : Rk (T.Y.row 0) (T.X.row 0) ≤ .ofReal m) :
    SummandHypotheses Γ T.Y (T.torsion 𝒯) 𝓞 W h n η (η + (d + 1) * m) := ⟨odd, finite, kills, k.calm, k.poles, fun a am high => by
  obtain ⟨w, chart, -⟩ := 𝕏.self.all.params (Weak.isConvex_of_ample am)
  replace size := (Inner.Folding.Term.rk_mod (T.torsion 𝒯) T.Y 0).trans_le ((Rk.anti_right (T.le_torsion 𝒯 0)).trans size)
  rw [elength_eq_rank_top_bot, ENNReal.ofReal_add pos.1 (mul_nonneg (by positivity) pos.2), ENNReal.ofReal_mul' pos.2]
  refine (Rk.triangle ..).trans (add_le_add (k.fill am high (Products.Spans.divides_of_isChart _ chart)) ((Rk.iSup_le_sum ..).trans
    ((Finset.sum_le_sum fun _ _ => (le_self_add.trans (Rk.range_add_ker _).le).trans size).trans_eq ?_)))
  simp; norm_cast⟩

set_option maxHeartbeats 800000 in
variable (d) in
theorem exists_summand [NeZero d] : ∃ C ≥ (1 : ℝ), ∀ J K t₁ : ℕ, ∀ c ≥ (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ {P ι : Type} [Grand.Limit.Divisors P] {𝕏 : Summit.Model P d} {H} {𝒰 : Ultrafilter ι}
    {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕏.self} {χ : ∀ i, _} (L L₁ L₂ : ∀ i, Pairs.Leaf H (𝕋 i) (χ i)) {Γ : ∀ i, Bed H (𝕋 i)} {𝒯 : ι → _} {W R A w w' o u : ι → Deg H} {𝓞 h η δ m ε B ρ τ r j}
    {am : ∀ i, IsAmple (𝕏.self.all.rich H) (R i)}, IsRank 𝒰 (L := fun i => stage (𝕋 i) (am i) (bare 𝕏.self H)) j ρ → IsSturdy 𝒰 𝓞 h B J c Γ → Zigzag (𝕋 := 𝕋) 𝒰 𝓞 h B W J K c ε ρ R w τ A w' →
    Weak.ample H h → 0 < η ∧ 0 ≤ δ ∧ 0 ≤ m ∧ ε ≤ 1 ∧ j ≤ J → Reads (H := fun _ => H) j (C * η) r 𝒰 R ρ (fun i => (L₁ i).Y.mod (L₁ i).X) →
    (∀ᶠ i in 𝒰, SummandHypotheses (Γ i) (L i).Y ((L i).torsion (𝒯 i)) 𝓞 (W i) h n η m ∧ (L i).IsTorsionReduced (𝒯 i) 𝓞 h n (.ofReal η)) →
    (∀ᶠ i in 𝒰, StrongRankDescent.Twin (t₁ • h) (L i).Y (L i).X (L₁ i).Y (L₁ i).X ∧ R i - h ∈ 𝓞 ∧ w i - t₁ • h ∈ 𝓞) →
    (∀ᶠ i in 𝒰, StrongRankDescent.Twin (u i) (L i).Y ((L i).torsion (𝒯 i)) (L₂ i).Y (L₂ i).X ∧ (Cvx (A i) ∧ Cvx (o i)) ∧
      StrongRankDescent.Joins (((L i).Y.mod ((L i).torsion (𝒯 i))).twist (w' i)) (((L i).Y.mod ((L i).torsion (𝒯 i))).twist (o i + u i)) (StrongRankDescent.ray (A i) j) δ) →
    ∃ s Q, |r - s| ≤ 2 * (j * (j * (η + C * η))) + J * (8 * (C * η) + 4 * (ε * m)) ∧ Reads (H := fun _ => H) (𝕋 := 𝕋) j (C * η) s 𝒰 A τ Q ∧
      ∀ᶠ i in 𝒰, StrongRankDescent.Joins (Q i) (((L₂ i).Y.mod (L₂ i).X).twist (o i)) (StrongRankDescent.ray (A i) j) δ := by
  refine (exists_zigzag d).imp fun C => .imp_right fun main J K t₁ c c0 => ((main J K c c0).and (eventually_ge_atTop (J + t₁))).mono ?_
  rintro n ⟨main, long⟩ P ι _ 𝕏 H 𝒰 𝕋 χ L L₁ L₂ Γ 𝒯 W R A w w' o u 𝓞 h η δ m ε B ρ τ r j am rank thick zigzag big ⟨η0, δ0, m0, one, le⟩ read early first second
  obtain ⟨x, s, near, reads⟩ := main (early.mono fun _ => And.left) thick zigzag big η0 m0 one
  clear main
  have ch : Cvx h := Weak.isConvex_of_ample big
  refine ⟨s, _, (abs_sub_le ..).trans (add_le_add (read.joins rank (reads j le).1 ?_ η0.le) near), (reads j le).2, ?_⟩
  · filter_upwards [early, first] with i k l
    obtain ⟨⟨-, pure⟩, twin, base, pole⟩ := And.intro k l
    obtain ⟨y, inv⟩ := pure.poles _ pole
    have row (t : ℕ) : Cvx (t • R i + t₁ • h) := ((Cvx.smul (.of (pure.poles _ base).choose_spec.1) t.cast_nonneg).add (ch.smul (t + t₁).cast_nonneg)).congr
    have := (twin.joins_ray (S := StrongRankDescent.ray (R i) j) (η := η) ((L i).le_torsion (𝒯 i)) (by
      rintro _ ⟨t, k, rfl⟩
      exact ⟨((Cvx.smul (.of (pure.poles _ base).choose_spec.1) t.cast_nonneg).add (ch.smul t.cast_nonneg)).congr,
        (show (t + t₁) • h + t • (R i - h) = t • R i + t₁ • h by module) ▸ pure.few _ (nsmul_mem base t) _ (by have := k.2; omega)⟩))
    exact zero_add η ▸ ((StrongRankDescent.joins_of_scalar (η := 0) y inv.2.1 (by rintro _ ⟨t, -, rfl⟩; exact (inv.2.2 (row t) (by module)).trans_le zero_le)).flip.next this le_rfl η0.le).flip
  filter_upwards [second] with i k
  obtain ⟨twin, cv, tiny⟩ := k
  rw [← Robustness.Values.twist_eq _ (rfl : o i + u i = _)] at tiny
  exact add_zero δ ▸ tiny.next (((twin.joins_ray (S := {a | Cvx a}) (η := 0) le_rfl fun _ c => ⟨c, (Rk.self _).trans_le zero_le⟩).twist (o i)).mono
    (by rintro _ ⟨t, -, rfl⟩; exact Cvx.add (Products.Rough.convex_nsmul cv.1 t) cv.2) le_rfl) δ0 le_rfl

set_option maxHeartbeats 800000 in
theorem HasComparableRanks.sums [NeZero d] {𝒰 : Ultrafilter ι} {𝕋 : ι → Summit.Near.EvenSiteBaseChange 𝕏.self} {O : ι → Order 𝕏 H} {F : ι → _} {C θ' B ω θ α τ} {Q : κ → _} {e s : κ → ℝ} (side : κ → Bool)
    (alike : HasComparableRanks (𝕋 := 𝕋) 𝒰 (fun i => (O i).on (F i)) n C (2 ^ (d + 1) * ((d + 2) * ε) + η) θ' B ω θ α τ) (rank : IsRank 𝒰 (L := fun i => stage (𝕋 i) (O i).ample (bare 𝕏.self H)) n τ)
    (reads : ∀ l, 0 ≤ e l ∧ Reads (H := fun _ => H) (𝕋 := 𝕋) n (e l) (s l) 𝒰 (O · |>.k) τ (Q l)) (pos : 0 ≤ δ ∧ 0 ≤ C ∧ 0 ≤ η ∧ 0 ≤ ε) (small : ∑ l, e l ≤ (d + 2) * ε)
    (supply : ∀ᶠ i in 𝒰, ∃ (W t : _) (S : LatticeWithQuotients (O i) (𝕋 i) W C η θ'), IsClear (O i) W (F i) n t ε ∧ (∀ j a, Function.Surjective ((S.g j).app a).hom) ∧ letI k := (O i).k
      (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, S.Γ.R.dim (x • k + k + d • k) ≤ B ∧ Hall S.Γ.R (x • k + k + d • k) (θ • k) ω) ∧
      ∀ j, StrongRankDescent.Joins (W j) (Strong.piMod fun l : {l // side l = j} => Q l i) (StrongRankDescent.ray k n) δ ∧ ∀ r ∈ Set.Icc 1 n, Products.Rough.dm (⊤ : Submodule (𝕋 i).base.Cᵐᵒᵖ ((W j).obj (r • k))) ≤ m) :
    |∑ l : {l // side l = true}, s l - ∑ l : {l // side l = false}, s l| ≤ α + 4 * (n * (n * (δ + (d + 2) * ε))) := by
  have _ i : Nonempty (GrMod (𝕏.self.all.deg H) (GenericFibreTheory.Rational.Spaces (𝕋 i).base.Cᵐᵒᵖ)) := ⟨Limits.HasZeroObject.zero.choose⟩
  have _ i : Nonempty (GrMod (𝕏.self.all.deg H) (ModuleCat.{0} (𝕋 i).base.Cᵐᵒᵖ)) := ⟨Limits.HasZeroObject.zero.choose⟩
  obtain ⟨U, good : ∀ᶠ i in 𝒰, i ∈ U, each⟩ := supply.exists_mem
  choose! W each using each
  choose t S clear onto hall near using each
  choose! V rest using fun i u => (S i u).exists_finite (clear i u) (onto i u) pos.2
  choose E less casts using rest
  have size i u j k l := ((casts i u j).2 k l).trans ((near i u j).2 k l)
  have main := alike (fun j i => V i j) m (good.mono fun i u => ⟨size i u, E i u, fun x l => ⟨(less i u _).1.trans (hall i u x l).1, (less i u _).2 (hall i u x l).2⟩⟩)
  have key j : |τ (V · j) - ∑ l : {l // side l = j}, s l| ≤ _ := Reads.joins (H := fun _ => H) (Q := (W · j)) rank
    ⟨_, m, rfl, good.mono fun i u => ⟨(casts i u j).1, fun k l => size i u j k (Finset.mem_Icc.1 l)⟩⟩
    ((reads_sum (H := fun _ => H) rank fun l : {l // side l = j} => (reads l).2).imp fun _ => .imp fun _ => .imp_right fun l => l.mono fun _ => .imp_left (casts_bare · <|
      (le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => (reads _).1)).trans ((Fintype.sum_subtype_add_sum_subtype (side · = j) e).trans_le small)))
    (good.mono fun i u => (near i u j).1) pos.1
  have a := abs_le.1 (key true); have b := abs_le.1 (key false)
  rw [abs_le] at main ⊢
  constructor <;> linarith only [a.1, a.2, b.1, b.2, main.1, main.2]

end FormsAsCovers.Summit.Prime.Rays
