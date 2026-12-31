import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Theta.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericFibre.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.JoiningAffinoidNetwork
import Gln.GaussianModel.SteinbergForms.Local.Kummer.PolydiscCover
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusComparison.Circles

noncomputable section
namespace SteinbergForms.Filling.FilledFibreOverMultiple
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass RankTwoForms Filter Topology MeasureTheory Set
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Roots Rim)
open Stokes (Shared Built Region Passage)
open scoped MatrixGroups Cover.Points

theorem exists_near_up [SteinbergRankThree.Datum] (z : Roots ℂ_[ℓ]) {δ : ℝ} (p : 0 < δ) : ∃ y : Roots Cl, ‖Roots.up y - z‖ < δ := by
  obtain ⟨c, q, h⟩ := SteinbergForms.Filling.Stokes.exists_near_graph p
  obtain ⟨a, l⟩ := (Leaf.InC.dense (K := Cl)).exists_dist_lt (Roots.log z) q
  obtain ⟨y, rfl⟩ := Roots.log_surjective a
  obtain ⟨x, o, near⟩ := h (z - Roots.up y) (by simpa [dist_eq_norm] using l)
  obtain ⟨t, rfl⟩ := Roots.log_eq_zero.1 o
  exact ⟨t • Roots.unity + y, by simpa [sub_sub_eq_add_sub] using near⟩

theorem _root_.SteinbergForms.Leaf.Rim.HasKind.small_centre [SteinbergRankThree.Datum] {r : Rim} {k} : r.HasKind k → ‖r.centre‖ ^ 2 ≤ (ℓ : ℝ)⁻¹ := fun ⟨_, d, l, e, _⟩ => by
  have : ‖r.centre‖₊ ≤ Leaf.pw 1 := le_trans (by simp [Rim.size]) (e.trans_le (Leaf.negPower_anti l.le))
  exact (pow_le_of_le_one (norm_nonneg _) (Roots.norm_lt_one _).le two_ne_zero).trans ((NNReal.coe_le_coe.2 this).trans_eq (by rw [Limit.coe_power₂, Real.rpow_neg_one]))

variable [Datum] [SteinbergRankThree.Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [SteinbergForms.Legs.Claims O.W] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E]
  [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] [Tensor K] [ValuedField K] {σ : Scale} [SteinbergRankThree.AdicField σ K] {𝔰 : Scope C E} {c : Local.Choice} {Φ : Type}
  [Group Φ] [TopologicalSpace Φ] {𝔪 : 𝔰.Marks} {j : SitedFieldEmbedding (constants O.L).lin K} {𝓕 : Functions 𝔾c Φ E' Fn} {Λ : Leaves c.𝔭 K} {S : Shared Λ.setting} (G : General c 𝔪 j)
include G

theorem General.goodOver (S : Shared Λ.setting) {r : Rim} (small : ‖r.centre‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) {A : Leaf.Annulus} (inA : Typical.closedDisc r ⊆ A.set 0) (a) :
    (𝔪.generic c j a).GoodOver Λ.setting (c.tame σ) c.𝔭.G.subtype r := by
  have free := Nat.hyperfilter_le_atTop
  have p : (0 : ℝ) < (ℓ : ℝ)⁻¹ := inv_pos.2 (one_pos.trans Leaf.ell_gt)
  have pos := lt_min (Real.sqrt_pos.2 p) (NNReal.coe_pos.2 (Leaf.negPower_pos r.depth))
  obtain ⟨y, near⟩ := exists_near_up r.centre pos
  obtain ⟨_, ⟨x, tiny, rfl⟩, z⟩ := (((SteinbergForms.Local.Kummer.eventually_log 0 pos).filter_mono (nhdsWithin_le_nhds (s := {Roots.log (0 : Roots Cl)}ᶜ))).and self_mem_nhdsWithin).exists
  replace z : x ≠ 0 := ne_of_apply_ne Roots.log z
  rw [lt_min_iff] at near tiny; rw [dist_zero_right] at tiny
  obtain ⟨F, le, -⟩ := Sheets.exists_fibre (K := K) free (c := y) z ((Real.le_sqrt (norm_nonneg _) p.le).1 (by
    simpa using (IsUltrametricDist.norm_add_le_max (Roots.up y - r.centre) r.centre).trans (max_le near.1.le (Real.le_sqrt_of_sq_le small))))
    ((Real.le_sqrt (norm_nonneg _) p.le).1 tiny.1.le)
  have mem (i) : Roots.up (F.pt i) ∈ Typical.closedDisc r := by
    have := (IsUltrametricDist.norm_add_le_max (Roots.up (F.pt i - y)) _).trans (max_le ((Roots.norm_up _).trans_le ((le i).trans tiny.2.le)) near.2.le)
    rwa [_root_.map_sub, sub_add_sub_cancel] at this
  have off : Local.Off (range F.pt) Roots.up := ⟨⟨_, (Real.sqrt_lt' one_pos).2 (by simpa using Leaf.ell_inv_lt),
    forall_mem_range.2 fun i => (Roots.norm_up _).trans_le (Real.le_sqrt_of_sq_le (F.small i))⟩,
    A.off.imp fun _ => .imp_right fun h => forall_mem_range.2 fun i => h _ (by simpa using (inA (mem i)).1) (by simpa using (inA (mem i)).2)⟩
  obtain ⟨X, Z, R, d, b, e⟩ := S.full.exists_areas S.back F
  have : Local.Unbounded (hyperfilter ℕ) := ⟨_, tendsto_natCast_atTop_atTop.mono_left free⟩
  obtain ⟨W, -⟩ := RankTwoForms.exists_valuedPow (𝒰 := hyperfilter ℕ) (K := K) one_pos
  exact Map.Input.goodOver (Y := filled (.of X Z R d b e)) Λ.setting le_rfl (Local.continuous_tameFamily C _) W (G.near W) volume (G.most off X Z R d b e) inA
    (X.pt_outer.mono fun i k => show Roots.up (X.pt (X.outer i)) ∈ _ by rw [k, X.base_pt]; exact mem _) a

variable {X : Region Λ.setting} {B : Fin 2 → Built X.𝒦 S} {r : Fin 2 → Rim} {β : Fin 2 → SitedFieldEmbedding 𝔰.Far Fn} {u : ∀ i, SitedFieldEmbedding E' (B i).V.K}

theorem General.shares (P : Passage B X) (gen : ∀ i, (B i).IsGeneric (r i)) (small : ∀ i, ‖(r i).centre‖ ^ 2 ≤ (ℓ : ℝ)⁻¹) (stocks : Chow.Stocks S.back X)
    (sur : ∀ i, Chow.Surrounds X.A (r i) (univ : Set (Leaf.Pt n))) (h : ∀ i, Map.Input (filled (B i)) 𝔪 j 𝓕 (β i) (u i)) (q : 𝔰.Coord) :
    ∃ U : Set Site, U.Countable ∧ ∀ π : Equiv.Perm Site, Disjoint (π '' U) (Λ.setting.sites ∪ X.sites) →
      Crossing.Fibres.Shares P.annulus fun i y => perm π ((h i).map y (β i (𝔰.coord q))) := by
  obtain ⟨U, count, o⟩ := Map.Input.exists_sites 𝔪 q
  have a : (𝔪.generic c j q.2.1).Around B r (c.tame σ) c.𝔭.G.subtype := ⟨G.dense _, continuous_subtype_val, rational, gen, stocks, sur, fun i => (h i).gauss_good _,
    fun i _ _ e _ inA => G.goodOver S (e ▸ small i) inA _⟩
  exact ⟨U, count, fun π d => a.shares P (fun i => (h i).isValue o π) (count.image π) d⟩

end SteinbergForms.Filling.FilledFibreOverMultiple
