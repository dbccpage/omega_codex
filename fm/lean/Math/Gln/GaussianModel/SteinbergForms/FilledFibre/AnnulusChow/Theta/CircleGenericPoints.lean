import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.TypicalFibres
import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.GenericRank

noncomputable section
namespace SteinbergForms.Filling.Typical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Set MeasureTheory
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim)
open SteinbergForms.Theta (Test)
open Cells (apart)
open scoped MatrixGroups Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {W : Set (Pt (m + 1))} {𝒰 : Ultrafilter I} {v : Leaf.Vertex m} {c : Rim} {S : Set (I → G × Pt (m + 1))}

def shares (X : L.Listing v {c}) : Weight X.J := .ofFinset .univ (X.share <| X.leaves ·) fun _ _ => by have := X.covolume_pos; unfold Setting.Listing.share; positivity

instance (X : L.Listing v {c}) : (shares X).IsMean := ⟨by simpa [shares] using X.sum_share 1⟩

def closedDisc (c : Rim) : Set (Leaf.Roots ℂ_[ℓ]) := {y | ‖y - c.centre‖₊ ≤ Leaf.pw c.depth}

variable (L 𝒰 v c S) in
def Mostly : Prop := ∀ W, Leaf.Bounded W → ∃ (α : Type) (_ : Countable α) (𝒳 : α → Set (L.Listing v {c})), (∀ a, 𝒳 a ∈ Filling.Limit.lists L v {c}) ∧
  ∀ X : I → L.Listing v {c}, (∀ i j, (X i).piece j ⊆ W) → (∀ a, ∀ᶠ i in 𝒰, X i ∈ 𝒳 a) →
    ∀ᶠ j in (Weight.ulim 𝒰 fun i => shares (X i)).ae, (fun i => (X i).point (j i)) ∈ S

theorem Mostly.mono {T} (h : Mostly L 𝒰 v c S) (l : ∀ x ∈ S, ∀ W, Leaf.Bounded W → (∀ᶠ i in 𝒰, (x i).2 ∈ W) → x ∈ T) : Mostly L 𝒰 v c T := fun W b =>
  let ⟨α, n, 𝒳, a, h⟩ := h W b; ⟨α, n, 𝒳, a, fun X x y => (h X x y).mono fun _ k => l _ k W b (.of_forall fun i => x i _ ((X i).point_mem _).2)⟩

variable {A : Leaf.Annulus} (inA : closedDisc c ⊆ A.set 0)
include inA

variable (v) in
theorem exists_rare {R ρ} (h : IsRank (L.toG.prod L.toSL).range 𝒰 R S ρ) (anchor : Anchored 𝒰 (fun _ => closedDisc c) S) (bW : Leaf.Bounded W) {η δ : ℝ} (p : 0 < η)
    (d : 0 < δ) : ∃ 𝒳 ∈ Filling.Limit.lists L v {c}, ∀ X : I → L.Listing v {c}, (∀ i j, (X i).piece j ⊆ W) → (∀ᶠ i in 𝒰, X i ∈ 𝒳) → ∃ U, Weight.Internal 𝒰 U ∧
      (∀ x, {j : ∀ i, (X i).J | R (fun i => (X i).point (j i)) + η ≤ ρ}.indicator 1 x ≤ U x) ∧ Weight.ulim 𝒰 (fun i => shares (X i)) U ≤ δ := by
  obtain ⟨_, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨L.topGroup, L.locallyCompact, L.second, L.borel, L.haar⟩
  obtain ⟨z, Y, y, inY, _, _, μ, _, most⟩ := anchor
  obtain no | ⟨⟨X₀⟩⟩ := isEmpty_or_nonempty (L.Listing v {c}); · exact ⟨_, univ_mem, fun X => no.elim (X inY.exists.choose)⟩
  have T := nodeTiling X₀ (shares X₀).nonempty.some
  obtain ⟨D, window, B, sub, cD, bB, hull, spread⟩ := exists_mean_le μ T v A (y.union bW)
  obtain ⟨𝒜, charts, h⟩ := h D B cD bB
  obtain ⟨E, spread⟩ := spread 𝒜 charts
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (mul_pos d p) (E + 4)
  obtain ⟨f, gauge, lim⟩ := h ε e
  have mem : ∀ᶠ i in 𝒰, ∀ x ∈ T.hull, (x.1, x.2 • z i) ∈ D ×ˢ B := inY.mono fun i h x k => ⟨(hull x k).1, (hull x k).2 ⟨_, .inl h.1, rfl⟩⟩
  obtain ⟨k, high⟩ := exists_anchor μ T (gauge · |>.1) bB e mem (most.mono fun s h g k => (lim (fun i => (g, s • z i)) (mem.mono fun _ h => h _ k)).2 (h g))
  refine ⟨_, spread ε e _ (gauge k).1 c, fun X inW fine => ?_⟩
  have pts (i j) : (X i).point j ∈ D ×ˢ B := ((X i).point_mem j).imp (window <| Setting.Listing.leaves_subset _ j ·) (sub <| .inr <| inW i j ·)
  let u (i j) := max 0 (ρ + ε - f k ((X i).point j)) / η
  have bd (i j) : |u i j| ≤ max 0 (ρ + ε) / η := by rw [abs_of_nonneg (by positivity)]; unfold u; gcongr; exact sub_le_self _ ((gauge k).1.mem _).1
  choose U t using fun j : ∀ i, _ => (⟨_, tendsto_ultrafilterLimitMean_of_le (𝒰 := 𝒰) (.of_forall fun i => bd i (j i))⟩ : ∃ U, Tendsto (fun i => u i (j i)) 𝒰 (𝓝 U))
  have bU : Bdd U := ⟨_, fun j => le_of_tendsto' (t j).abs fun _ => bd ..⟩
  refine ⟨U, ⟨bU, u, t⟩, fun j => indicator_apply_le' (fun (l : _ ≤ ρ) => ge_of_tendsto (t j) <| ((lim _ (.of_forall fun i => pts i (j i))).1 k).mono fun i h =>
    (one_le_div p).2 (le_max_of_le_right (by linarith))) fun _ => ge_of_tendsto' (t j) fun _ => by positivity, le_of_tendsto (Weight.tendsto_ultralimit₃ _ t bU) ?_⟩
  filter_upwards [fine, inY, high] with i h inY high
  simp only [shares, Weight.ofFinset_apply, u, fun j => max_eq_right (sub_nonneg.2 ((gauge k).2 _ (pts i j))), ← mul_div_assoc, ← Finset.sum_div, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, show ∑ j, (X i).share ((X i).leaves j) = 1 by simpa using (X i).sum_share 1, div_le_iff₀ p]
  linarith [h inA (fun j => (inW i j).trans subset_union_right) _ (.inl inY.1) inY.2]

variable {k F : Lin} [Tensor k] [Tensor F] [Complete F] {H Δ Addr Λ J : Type} [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ]
  [TopologicalSpace Λ] {toH : Δ →* H} {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} {𝒮 : Local.Sections σ Addr toH mat} {φ : G →* H} {e : Λ → Local.ConfigurationLabel (m + 1) H} {j : SitedFieldEmbedding k K}
  {j' : SitedFieldEmbedding k F} {X : Λ → Theta.Family F Addr} {𝒱 : Ultrafilter J} [GaussianFoundations.Unbounded (𝒰 : Filter I)] [Local.Unbounded 𝒰] [Local.Unbounded 𝒱] {V : ValuedPow 𝒰 1 K}
  {V' : ValuedPow 𝒱 1 K}

theorem mostly_generic (cφ : Continuous φ) (cont : Theta.Family.Continuous j' X) (rat : ∀ γ ∈ (L.toG.prod L.toSL).range, ∃ δ, toH δ = φ γ.1 ∧ (mat δ).1 = γ.2)
    (dense : ∀ g, ∀ z ∈ Local.offGraphs (m + 1), ∀ r > 0, ∃ y : J → _, (∀ i, apart z (y i) ≤ r) ∧ (fun i => (g, y i)) ∈ generic 𝒮 φ e j j' X V') (ce : Continuous e)
    {𝒯 : Set (Test k Λ Addr)} (count : 𝒯.Countable) (tests : Test.Dense 𝒯) (anchor : Anchored 𝒰 (fun _ => closedDisc c) (generic 𝒮 φ e j j' X V)) :
    Mostly L 𝒰 v c (generic 𝒮 φ e j j' X V) := fun B d => by
  obtain ⟨_, _, _, _, _⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨count.to_subtype, L.locallyCompact, L.second, L.borel, L.haar⟩
  have gauges := fun T {C B} => exists_gauges V cφ cont rat dense (finite_lattice L) T (C := C) (B := B)
  have rank (T : 𝒯) : IsRank (L.toG.prod L.toSL).range 𝒰 (fun x => 1 - T.1.count ((V.diag one_pos).comp j) (families 𝒮 φ e V x)) (generic 𝒮 φ e j j' X V)
      (1 - T.1.count j' X) := fun C B c d => by
    refine (gauges T c d).imp fun _ => .imp_right fun h ε p => (h ε p).imp fun f => .imp_right fun h x i => ⟨(h x i).1, fun good => ?_⟩
    obtain ⟨η, q, l⟩ := ((cont.tendsto T).eventually_le_const (lt_add_of_pos_right _ (half_pos p))).exists_gt
    have := good (T.1.vary (T.1.param η)); simp only [Test.count_param] at this
    exact ((h x i).2 η q).mono fun _ h => h.mono fun _ _ => by linarith
  choose 𝒳 mem rare using fun a : 𝒯 × ℕ × ℕ => exists_rare v inA (rank a.1) anchor d (Nat.one_div_pos_of_nat (n := a.2.1)) (Nat.one_div_pos_of_nat (n := a.2.2))
  refine ⟨_, inferInstance, 𝒳, mem, fun Z sub fine => ?_⟩
  have null := Null.iUnion fun a : 𝒯 × ℕ => show Null 𝒰 (fun i => shares (Z i))
      {x | 1 - a.1.1.count ((V.diag one_pos).comp j) (families 𝒮 φ e V fun i => (Z i).point (x i)) + 1 / (a.2 + 1) ≤ 1 - a.1.1.count j' X} from fun ε p =>
    let ⟨n, l⟩ := exists_nat_one_div_lt p; let ⟨U, x, y, z⟩ := rare (a.1, a.2, n) Z sub (fine _); ⟨U, x, y, z.trans l.le⟩
  refine Eventually.mono ((Weight.ae_iff _).2 (le_antisymm (le_of_eq_of_le (congrArg _ (Set.ext fun _ => not_not)) null.prob) (Weight.prob_nonneg ..))) fun x le => ?_
  have mem (i) : (Z i).point (x i) ∈ closure L.window ×ˢ B := ((Z i).point_mem _).imp (subset_closure <| (Z i).leaves_subset _ ·) (sub i _ ·)
  refine tests.haveSameType_of_count_le (𝒮.semi_family V _ (d.tame.mono (range_subset_iff.2 (mem · |>.2))) ce) cont (fun T _ η q => le_of_forall_pos_le_add fun ε p => ?_)
    fun T i => le_of_not_gt fun l => let ⟨n, l⟩ := exists_nat_one_div_lt (sub_pos.2 l); le (mem_iUnion_of_mem (⟨T, i⟩, n) (by rw [mem_ofPred]; linarith))
  obtain ⟨f, top, lim⟩ := (gauges T L.isCompact_window d).choose_spec.2 _ (half_pos p)
  obtain ⟨n, l⟩ := ((lim _ (.of_forall mem)).2 η q).exists
  obtain ⟨i, l⟩ := l.exists
  linarith [(top n).2 _ (mem i)]

end SteinbergForms.Filling.Typical
