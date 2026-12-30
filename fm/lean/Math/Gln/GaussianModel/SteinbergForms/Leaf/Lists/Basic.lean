import Gln.GaussianModel.SteinbergForms.Leaf.Lists.VertexWeights
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.JetExistence
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.LocallyNearlyAnalytic
import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.ChartCell

noncomputable section

namespace SteinbergForms.Leaf.Setting

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Finset Grids
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open Filling (Divisor)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {v : Vertex m} {V : Finset Rim} {d : Side → ℝ} {z : Pt (m + 1)}

theorem Fun.Invariant.le_of_domain {J : Type} [Fintype J] {φ : L.Fun} {Ω Y : Set (Pt (m + 1))} {Z : J → Set G} {P : J → Set (Pt (m + 1))} {u w} {b : J → _}
    (h : φ.Invariant Ω u) (o : Bounded Ω) (s : Y ⊆ Ω) (l : ∀ z ∈ Y, u z ≤ w z) (k : ∀ j, Z j ⊆ L.window ∧ P j ⊆ Ω ∧ φ.IsBoundedByPow (Z j) (P j) (b j))
    (c : ∀ g, ∀ z ∈ Y, ∃ γ j, L.toG γ * g ∈ Z j ∧ L.toSL γ • z ∈ P j ∧ b j (L.toSL γ • z) ≤ w z) : φ.IsBoundedByPow .univ Y w := by
  classical
  obtain ⟨t, f⟩ := L.exists_moves o o
  refine .cover_left (s := (t ×ˢ (univ : Finset J)).powerset) (V := fun s => ⋂ p ∈ s, L.toG p.1 • Z p.2) fun g _ a =>
    ⟨{p ∈ t ×ˢ (univ : Finset J) | g ∈ L.toG p.1 • Z p.2}, by simp, by simp, .cover (s := t ×ˢ (univ : Finset J))
      (V := fun p => {z ∈ Y ∩ L.toSL p.1 • P p.2 | b p.2 ((L.toSL p.1)⁻¹ • z) ≤ w z}) fun z i => ?_⟩
  obtain ⟨γ, j, p, q, r⟩ := inv_surjective.exists.1 (c g z i)
  rw [map_inv] at p q r
  replace p : g ∈ L.toG γ • Z j := Set.mem_smul_set_iff_inv_smul_mem.2 p
  rw [← Set.mem_smul_set_iff_inv_smul_mem] at q
  obtain ⟨x, y, k⟩ := k j
  replace f := f γ g a z (s i) (Set.smul_set_mono x p) (Set.smul_set_mono y q)
  refine ⟨(γ, j), by simpa, ⟨⟨i, q⟩, r⟩, IsBoundedByPow.mono (Z := L.toG γ • Z j) ?_ (Set.inter_subset_left.trans (Set.iInter₂_subset (γ, j) (by simp [f, p]))) .rfl fun _ _ => le_rfl⟩
  rw [← sub_sub_cancel (L.act γ φ) φ]
  exact ((k.act γ).mono Set.inter_subset_left (fun _ i => i.1.2) fun _ => And.right).sub
    ((h γ).mono (Set.inter_subset_left.trans (Set.smul_set_mono x)) (fun _ i => ⟨s i.1.1, Set.smul_set_mono y i.1.2⟩) fun z i => l z i.1.1)

theorem eventually_class {p : Rim → Pt (m + 1) → Prop} (h : ∀ c ∈ V, ∀ᶠ z in (v.over c).generic, p c z) :
    ∀ᶠ X in L.long v V, ∀ u : X.Node, ∀ z ∈ u.class, p u.1 z := by
  have (c : V) : ∀ᶠ X in L.long v V, ∀ z ∈ ⋃ p, Grid.Node.class (X := X.toGrid) (c, p), p c z :=
    mem_inf_of_right (mem_iInf_of_mem c ((h c c.2).smallSets.comap _))
  exact (eventually_all.2 this).mono fun X h u z i => h u.1 z (Set.mem_iUnion.2 ⟨u.2, i⟩)

theorem Listing.mem_class (X : L.Listing v V) {j} (h : z ∈ X.piece j) : z ∈ (X.node j).class :=
  ⟨(X.affinoid j).bounded.log_ne h, fun i => (X.dist_le j z h i).trans_lt (by simp [X.depth_pos])⟩

theorem eventually_generic {p : Rim → Pt (m + 1) → Prop} (h : ∀ c ∈ V, ∀ᶠ z in (v.over c).generic, p c z) :
    ∀ᶠ X in L.long v V, ∀ j, ∀ z ∈ X.piece j, p (X.rim j) z := (eventually_class h).mono fun X h _ z i => h _ z (X.mem_class i)

theorem tendsto_depth : Tendsto (fun X => ((∑ k, X.depth k + 1 : ℕ) / X.count : ℝ)) (L.long v V) (𝓝 0) := tendsto_comap.mono_left inf_le_left

theorem tendsto_loss (d) : Tendsto (·.loss d) (L.long v V) (𝓝 0) := mul_zero (∑ k ∈ sides V, d k) ▸ tendsto_depth.const_mul _

theorem eventually_bound (D β) : ∃ h : Rim → ℝ, ∀ᶠ X in L.long v V, ∀ j, ∀ z ∈ X.piece j, v.bound D β z = pw (h (X.rim j)) := by
  choose M p _ h using fun c => hasPositiveGenericLimit_bound (v.over c) D β
  choose t e using fun c => Curve.exists_eq_negPower (p c)
  exact ⟨t, eventually_generic (p := fun c z => v.bound D β z = pw (t c)) fun c _ => e c ▸ h c⟩

theorem eventually_share {ε : ℝ} (p : 0 < ε) : ∀ᶠ X in L.long v V, ∀ j, X.share (X.leaves j) ∈ Set.Icc 0 ε := (tendsto_depth.eventually_le_const p).mono fun X h j => by
  obtain ⟨a, b, c⟩ : 0 < X.covolume ∧ (1 : ℝ) ≤ X.count ∧ (1 : ℝ) ≤ #(patterns m) := ⟨X.covolume_pos, mod_cast X.count_pos, mod_cast (univ_nonempty.image _).card_pos⟩
  have : volume.real (X.leaves j) ≤ X.covolume := X.sum_volume (X.node j) ▸
    (single_le_sum (fun _ _ => Set.indicator_nonneg (fun _ _ => measureReal_nonneg) _) (mem_univ j)).trans' (by simp)
  refine ⟨by unfold Listing.share; positivity, ?_⟩
  grw [Listing.share, this, ← c, ← le_self_pow₀ b (by simp), ← h, ← Nat.le_add_left 1]; simp [field]

namespace Listing
variable (X : L.Listing v V)

theorem sum_share (f : Rim → ℝ) : ∑ j, X.share (X.leaves j) * f (X.rim j) = ∑ c ∈ V, f c := by
  classical
  have : ∑ j, volume.real (X.leaves j) * f (X.rim j) = ∑ u : X.Node, X.covolume * f u.1 := by
    rw [Fintype.sum_congr _ _ fun u : X.Node => congr($((X.sum_volume u).symm) * f u.1)]; simp only [sum_mul]; rw [sum_comm]
    exact Fintype.sum_congr _ _ fun j => by rw [Fintype.sum_eq_single (X.node j) fun _ n => by simp [n.symm]]; simp [rim]
  obtain ⟨a, b, c⟩ : 0 < X.covolume ∧ 0 < X.count ∧ 0 < #(patterns m) := ⟨X.covolume_pos, X.count_pos, (univ_nonempty.image _).card_pos⟩
  simp only [share, div_mul_eq_mul_div, ← sum_div, this]
  rw [Fintype.sum_prod_type]; simp [← mul_sum, sum_attach V f, field]

theorem unit_pos (j : X.J) : 0 < X.unit := by
  have := X.covolume_pos; have := L.unit_pos; have := (X.hasMass j).pos ⟨_, (X.point_mem j).2⟩; have := simplex_pos (ι := Colour m)
  have : 0 < #(patterns m) := (univ_nonempty.image _).card_pos
  unfold unit; positivity

theorem core_eq (_ : ∀ k, 0 < d k) (j t) : X.core d j t = X.piece j ∩ X.tubes d t :=
  Set.sep_ext_iff.2 fun z h => by simp [Grid.tubes, (X.mem_class h).1, Grid.Node.size_eq (X.mem_class h)]

variable (p : ∀ k, 0 < d k)
include p

theorem loss_nonneg : 0 ≤ X.loss d := mul_nonneg (sum_nonneg fun k _ => (p k).le) (by positivity)

theorem depth_lt (u : X.Node) (i) : X.depth (u.2.1.1 i) < X.loss d / (d (u.side i) / X.count) := by
  have := X.count_pos; have := p (u.side i)
  grw [loss, ← single_le_sum (fun k _ => (p k).le) (u.side_mem i), ← single_le_sum (f := X.depth) (by simp) (mem_univ (u.2.1.1 i))]; field_simp; simp

theorem exists_mem_core {t} (l : X.loss d ≤ t) (g : G) (h : z ∈ X.tubes d t) : ∃ γ j, L.toG γ * g ∈ X.leaves j ∧ L.toSL γ • z ∈ X.core d j t := by
  have := X.count_pos
  obtain ⟨u, k⟩ := X.exists_class ((mul_pos (sum_pos (fun k _ => p k) ⟨_, inl_mem_sides 0⟩) (by positivity)).trans_le l) h
  obtain ⟨⟨γ, j⟩, ⟨-, a, b⟩, -⟩ := X.unique u g h.1 fun i => by
    grw [← negPower_anti (X.depth_lt p u i).le, div_eq_mul_inv, ← negPower_rpow, NNReal.le_rpow_inv_iff (div_pos (p _) (by positivity)), ← negPower_anti l]
    exact Finset.sup_le_iff.1 (Grid.Node.size_eq k d ▸ h.2) i (mem_univ _)
  exact ⟨γ, j, a, X.core_eq p j t ▸ ⟨b, by simpa⟩⟩

open Filling.Cells in
theorem nonempty_jet (j B) {Z : Set G} (z : MeasurableSet Z) (w : Z ⊆ L.window) {S T : Set Site} (c : S.Countable) (s : L.sites ⊆ S)
    (t : S ⊆ T) (room : (T \ S).Infinite) {e π : Bop K} (he : IsProj e) (hπ : IsProj π) (oe : e.On (S \ L.sites)) (oπ : π.On S)
    (r : π.rank = X.unit * e.rank * X.share Z * (X.rim j).volume m d) (small : X.unit * X.share Z * (X.rim j).volume m d < 1) :
    Nonempty (X.Jet d j B Z T e π) := by
  obtain ⟨_, _, _⟩ : 0 < X.covolume ∧ 0 < X.count ∧ 0 < #(patterns m) := ⟨X.covolume_pos, X.count_pos, (univ_nonempty.image _).card_pos⟩
  have E : X.unit * X.share Z * (X.rim j).volume m d = L.unit * volume.real Z * (X.mass * simplex (Colour m) * ∏ i, d ((X.node j).side i) / X.count) := by
    simp [-Fintype.prod_option, Grid.Node.prod_side, unit, share, rim, field]
  have D (i) := (X.depth_lt p (X.node j) i).le
  have P (i) : 0 < d ((X.node j).side i) / X.count := div_pos (p _) (by positivity)
  rw [mul_comm X.unit, mul_assoc e.rank, mul_assoc e.rank, E] at r; rw [E] at small; clear E
  obtain ⟨δ, E⟩ : ∃ δ : _ → ℝ, ∀ i, d ((X.node j).side i) / X.count = δ i := ⟨_, fun _ => rfl⟩
  simp only [Listing.Jet, E] at r small D P ⊢
  obtain ⟨R, big⟩ := (eventually_all.2 fun i => eventually_ge_atTop (X.loss d / δ i + |B| / δ i)).exists
  obtain ⟨F, agree, H⟩ := X.hasMass j (pw R) (negPower_pos R)
  obtain ⟨k, ⟨M, ⟨ν, _, β, co, C, sp⟩, deg⟩, lev, ⟨𝕜, fix⟩, tiny⟩ := (H.and <| (eventually_ge_atTop L.level).and <|
    (show ∀ᶠ k in atTop, ∃ 𝕜, Leaf.Stage.Fixes (𝕜, k) (· ∈ X.piece j) from (eventually_atTop.1 (X.affinoid j).fixes).elim fun s h =>
      (eventually_ge_atTop s.2).mono fun _ l => ⟨s.1, h _ ⟨le_rfl, l⟩⟩).and <|
    ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ Local.one_lt_p (n := (m + 1) ^ 2) (by simp))).const_div_atTop
      (L.unit * volume.real Z)).eventually_le_const (sub_pos.2 small)).exists
  obtain ⟨𝕜', l, a, b, rat⟩ := ((eventually_ge_atTop 𝕜).and <| (eventually_all.2 fun i => eventually_polys (sp.Z_mem i)).and <|
    (eventually_all.2 fun i => eventually_polys (sp.β_mem i)).and sp.rational).exists
  have pos := (X.hasMass j).pos ⟨_, (X.point_mem j).2⟩
  have := Local.p_pos
  rify at deg; rw [← pow_two] at deg; rw [← pow_mul'] at tiny
  have cut := rank_cut z lev
  rw [Set.inter_eq_left.2 w] at cut
  have rk : (L.cut k Z).rank * (M * simplex (Colour m) * ∏ i, δ i) = L.unit * volume.real Z * (X.mass * simplex (Colour m) * ∏ i, δ i) := by rw [cut, deg]; field_simp
  obtain ⟨f, inj, mem⟩ : ∃ f : ℕ → Site, f.Injective ∧ ∀ i, f i ∈ T \ S := ⟨_, Subtype.val_injective.comp room.natEmbedding.injective, fun _ => Subtype.prop _⟩
  refine jet_of_rounds (k := (𝕜', k)) (Z := F) (u := fun i => X.loss d / δ i - X.depth ((X.node j).2.1.1 i)) (c := M * simplex (Colour m))
    (T' := L.sites ∪ .range fun i => f (2 * i)) (S := S ∪ .range fun i => f (2 * i)) P (fun i => sub_nonneg.2 (D i)) (X.loss_nonneg p) (fun z h i x l => ?_) (fun δ' q => ?_)
    Set.subset_union_left (by gcongr) (c.union (Set.countable_range _)) (by grind) (Set.infinite_of_injective_forall_mem (f := fun i => f (2 * i + 1))
      (fun _ _ h => by simpa using inj h) fun i => ⟨(mem _).1, by simp only [Set.mem_union, (mem _).2, Set.mem_range, inj.eq_iff]; lia⟩)
    he hπ (oe.mono (by grind)) (oπ.mono Set.subset_union_left) (by rw [r, rk])
  · have : (pw R : ℝ) ≤ pw (X.loss d / δ i - X.depth ((X.node j).2.1.1 i) + x) := negPower_anti (by linarith [big i, (X.depth ((X.node j).2.1.1 i)).cast_nonneg (α := ℝ)])
    rw [← power_coe, ← and_iff_left this (a := ‖_‖ ≤ _), ← max_le_iff, agree i z h, max_le_iff, and_iff_left this, NNReal.coe_le_coe, div_le_iff₀ (negPower_pos _), ← pw_add]
    ring_nf
  have Q (i) := (q i).1
  have T := (tendsto_exponents Q).comp σ.tendsto_N
  rw [show Fintype.card (Colour m) = 2 * (m + 1) - 1 by simp; omega] at T
  obtain ⟨A, h⟩ := (eventually_all.2 fun i => tendsto_natCast_atTop_atTop.eventually_ge_atTop (δ' i)).exists
  rw [mul_assoc]
  refine Split.nonempty_labelledJetData (s := (𝕜', k)) ⟨ν, β, co, C, sp, a, b, rat _, fix.mono ⟨l, le_rfl⟩⟩ (by rify; rw [deg]; positivity) (fun i => sub_nonneg.2 (D i))
    ⟨fun _ => lower_exponents Q _, fun _ => lower_exponents Q _, fun _ => le_rfl, ⟨A, fun i J j a => ?_⟩, T, T⟩ lev z z .rfl Set.subset_union_left
    (Set.infinite_of_injective_forall_mem (f := fun i => f (2 * i)) (fun _ _ h => by simpa using inj h) fun i => ⟨by simp, fun h => (mem _).2 (s h)⟩) ?_
  · rify; grw [← h a, ← div_le_iff₀' (Q a), ← (mem_exponents Q).1 j]
    exact single_le_sum (f := fun i => J i / δ' i) (fun i _ => div_nonneg (by simp) (Q i).le) (mem_univ a)
  have := simplex_pos (ι := Colour m); have := (L.cut k Z).rank_nonneg
  grw [prod_le_prod₀ (fun i _ => (Q i).le) fun i _ => (q i).2]; linarith

end SteinbergForms.Leaf.Setting.Listing
