import Gln.GaussianModel.SteinbergForms.FilledFibre.ChowGenericFibre.FractionJetBoundCost
import Gln.GaussianModel.SteinbergForms.FilledFibre.Irreducible.CircleFibres
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.OnCircle
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.LocalSections

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {Q : Problem K (m + 1) G} {c : Rim}
  {α β κ θ δ ε η μ w N : ℝ}

variable (b c Y) in
def Long (θ l : ℝ) (a : G × Pt (m + 1) → Bop K) : Prop := ∀ᶠ y in generic c, ∀ᶠ r in 𝓝[>] 0, ∀ c' : Rim, c'.size y ≤ r → ∀ᶠ X in lists L {c'},
  (∀ j, X.leaves j ⊆ b.home ∧ X.piece j ⊆ Y) → l ≤ ∑ j, X.share (X.leaves j) * (a (X.point j)).len θ

theorem Long.mono {Y' l l'} {a a' : G × Pt (m + 1) → Bop K} (h : Long b Y c θ l a) (s : Y' ⊆ Y) (k : l' ≤ l) (e : ∀ x ∈ b.home ×ˢ Y', (a' x).len θ = (a x).len θ) :
    Long b Y' c θ l' a' := Eventually.mono h fun _ h => h.mono fun _ h _ i => (h _ i).mono fun X h u => k.trans <| (h fun j => (u j).imp_right (·.trans s)).trans_eq <|
  Finset.sum_congr rfl fun j _ => by rw [e _ ((X.point_mem j).imp ((u j).1 ·) ((u j).2 ·))]

variable (L) in
theorem exists_roomy {E : Set Site} (c : E.Countable) (d : Disjoint E L.sites) (p : 0 < η) : ∃ R : Room L, Roomy R ∧ R.cut.rank ≤ η ∧ Disjoint E (R.all ∪ R.far) := by
  obtain ⟨S, cS, iS, dS⟩ := Stage.exists_room (c.union L.countable)
  obtain ⟨e, o, pe, r⟩ := Bop.exists_proj_rank (K := K) ((c.union L.countable).union cS) (lt_min p one_pos).le (min_le_right ..)
  obtain ⟨T, sT, cT, o⟩ := o.exists_countable
  obtain ⟨U, cU, iU, dU⟩ := Stage.exists_room (c.union ((L.countable.union cS).union cT))
  have cA := ((L.countable.union cS).union cT).union cU
  obtain ⟨Z, cZ, iZ, dZ⟩ := Stage.exists_room (c.union cA)
  rw [disjoint_union_left] at dS dU dZ
  obtain ⟨g, s⟩ := Stage.exists_swap cA cZ iZ dZ.2
  exact ⟨⟨L.sites ∪ S, _, Z, g, s, by simp, by grind, by simpa [dS.2.symm.sdiff_eq_left], e, pe, o.mono (by grind), by simpa [r]⟩,
    ⟨_, subset_union_left, subset_union_left, o.mono subset_union_right, by simpa [dU.2.symm.sdiff_eq_left]⟩, by simp [r],
    (((d.union_right dS.1).union_right (by grind)).union_right dU.1).union_right dZ.1⟩

theorem mild_level (w β a) : Mild A (coords m) (level (m := m) w β a) := mild_total pole_mem β a

theorem stocked_neBot (s : Stock L b.home) (p : 0 < μ) (h : A.Holds μ c) : ∀ᶠ k in atTop, ∀ Y ⊇ region A (coords m) k, (stocked Y s c).NeBot := by
  have i : Interior A (coords m) (s.reach {c} ∩ A.zone μ (coords m) 1) := ⟨μ, p, (s.bounded _).subset inter_subset_left, 1, one_pos, inter_subset_right⟩
  refine i.eventually.mono fun k l Y sub => comap_neBot_iff_frequently.2 (frequently_inf_principal.2 ?_)
  refine ((s.out (V := {c}) (by simp)).and_eventually (Eventually.filter_mono lists_le
    (Setting.eventually_generic (p := fun _ z => z ∈ A.zone μ (coords m) 1) ?_))).mono fun X ⟨⟨u, a⟩, g⟩ =>
      ⟨⟨u, (a · |>.1)⟩, ⟨X, fun j z i => sub (l ⟨(a j).2 i, g j z i⟩)⟩, rfl⟩
  simp only [Finset.mem_singleton, forall_eq]
  filter_upwards [(tendsto_generic c).eventually (generic_holds h), generic_walls (coords m) c] with z x y using ⟨x, fun l i => (y l i).ge⟩

theorem eventually_lengths (two : 2 ≤ m) (s : Stock L b.home) (p : 0 < μ) (h : A.Holds μ c) {β a}
    (flat : ∀ᶠ y in generic c, baseWeightValuation y β + a = 0) (pθ : 0 < θ) (pε : 0 < ε) : HoldsForStageData b A Q fun {R Y} t => ∀ᶠ X in stocked Y s c, ∀ S, Solution t Q (level w β a) S →
      ∃ v : Bop K, v.On (R.all ∪ Q.free)ᶜ ∧ Deep 0 v ∧ Long b Y c θ (mean t X.1 X.2 S θ - ε) (t.fractionData.frac v · S) ∧
        mean t X.1 X.2 S θ - ε ≤ ∑ j, X.1.share (X.1.leaves j) * (t.fractionData.frac v (X.1.point j) S).len θ := by
  refine ⟨1, one_pos, (Chow.eventually_fibres (b := b) two p h).mono fun k fib Y sub int R _ _ dj => ?_⟩
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (lt_min pε one_pos) (2 * θ + 4)
  obtain ⟨small, one⟩ := lt_min_iff.1 small
  filter_upwards [fib Y sub int R (mild_level w β a) pθ pη, eventually_read int (mild_level w β a) pη, eventually_err pη] with t fib read ⟨err, loss, l⟩
  filter_upwards [(fib.filter_mono inf_le_left).comap Subtype.val, eventually_stocked (p := fun X => ∀ j, level w β a (X.1.point j).2 = 0) (Eventually.filter_mono lists_le <|
    (Setting.eventually_generic (p := fun _ z => level w β a z = 0) (by simpa using generic_level flat)).mono fun X h _ _ _ j => h j _ (X.point_mem j).2)]
    with ⟨X, mem⟩ fib zero S sol
  let x (j) : G × Y := ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)
  have o : (op (power K η).1 • S).On (Q.free ∪ R.far)ᶜ := sol.off.smul (Bop.on_power ..)
  have all : R.all ⊆ (Q.free ∪ R.far)ᶜ := ((dj.mono Q.subset subset_union_left).symm.union_right R.isSwap.disjoint).subset_compl_right
  obtain ⟨v, ov, dv, len⟩ := t.fractionData.fractionConstruction.exists_len (mul_pos R.pos t.fractionData.rank_pos) err.1 (x := x) (θ := fun _ => θ + η)
    (fun j => (t.fractionData.on_read o all (x j)).mono (by simp)) (fun j => t.fractionData.jets_read (by rw [_root_.map_smul, sol.cut]) _)
    (fun j => by simpa using (read sol.toRipe (x j)).mul (θ := 0) (.power η) (by simp [x, zero j])) fun _ => add_pos pθ pη
  have free := (dj.mono_left Q.subset).subset_compl_left
  choose E sE cE oE using fun j => (((t.fractionData.on_read o all (x j)).perm R.swap).mono (T := Q.freeᶜ) (forall_mem_image.2 fun u i n => i <| .inl <| by
    have := R.isSwap.fix (R.swap u) (fun k => free (Or.inl k) n) fun k => free (Or.inr (R.isSwap.maps u (R.isSwap.invol u ▸ k))) n
    rw [R.isSwap.invol] at this; rwa [this])).exists_countable
  have cW := (R.isSwap.left.union R.isSwap.right).union (countable_iUnion cE)
  obtain ⟨⟨V, sV, cV, ov⟩, T, -, iT, dT⟩ := And.intro ov.exists_countable (Stage.exists_room (cW.union Q.countable))
  rw [disjoint_union_left] at dT
  obtain ⟨g, fix, into⟩ := Limit.exists_perm_into (T := T) cW cV (by rwa [dT.1.symm.sdiff_eq_left])
  have og : (g • v).On (R.all ∪ Q.free)ᶜ := (ov.perm g).mono <| into.trans <| union_subset
    (fun u i => not_or_intro (sV i.1) (union_subset free (iUnion_subset sE) i.2))
    ((dT.1.mono_left (subset_union_left.trans subset_union_left)).union_left (dT.2.mono_left Q.subset)).subset_compl_left
  refine ⟨_, og, dv.perm g, (fun h k => ⟨Long.mono (Y := Y) (l := ∑ j, X.share (X.leaves j) * (t.fractionData.frac (g • v) (X.point j) S).len θ - η) h .rfl k fun _ _ => rfl,
    k.trans (sub_le_self _ pη.le)⟩) ?_ ?_⟩
  · exact (fib mem S sol.toRipe sol.cut _ (dv.perm g) (sol.off.mono (by grind))).mono fun _ h => h.mono fun _ h _ i => (h _ i).mono fun _ h k =>
      sub_le_iff_le_add.2 (h (k · |>.2))
  have sum : ∑ j, X.share (X.leaves j) = 1 := by simpa using X.sum_share 1
  have le (j) : ((t.fractionData.cell (x j)).read S).len θ / (R.cut.rank * t.fractionData.rank) ≤ (t.fractionData.frac (g • v) (X.point j) S).len θ + (ε - η) := by
    have := len j
    rw [← Bop.len_perm g _ (t.fractionData.fractionConstruction.frac _ _ _), t.fractionData.fractionConstruction.perm_frac (fun u i => fix u (.inl (.inr i))) ((oE j).fixed fun u i => fix u (.inr (mem_iUnion_of_mem j i))),
      ← t.fractionData.frac_eq (x := X.point j), Stage.SectionFractionData.frac_power, _root_.map_smul, op_smul_eq_mul, Limit.len_mul_power, Limit.len_mul_power, add_sub_cancel_right,
      ← div_le_iff₀' (mul_pos R.pos t.fractionData.rank_pos)] at this
    have := loss.1; have := err.1
    linarith [show (2 * (θ + η) + t.loss) * t.err ≤ (2 * θ + 3) * η from mul_le_mul (by linarith [mul_pos pθ pη]) err.2.le err.1.le (by positivity)]
  have := Finset.sum_le_sum (s := .univ) fun j _ => mul_le_mul_of_nonneg_left (le j) (show 0 ≤ X.share (X.leaves j) by have := X.covolume_pos; unfold Setting.Listing.share; positivity)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum, ← mul_div_assoc] at this
  rw [mean]; linarith

theorem eventually_long (two : 2 ≤ m) (s : Stock L b.home) (p : 0 < μ) (h : A.Holds μ c) {β a}
    (flat : ∀ᶠ y in generic c, baseWeightValuation y β + a = 0) (pθ : 0 < θ) (pε : 0 < ε) : HoldsForStageData b A Q fun {R Y} t => ∀ᶠ X in stocked Y s c, ∀ S, Solution t Q (level w β a) S →
      ∃ v : Bop K, v.On (R.all ∪ Q.free)ᶜ ∧ Deep 0 v ∧ Long b Y c θ (mean t X.1 X.2 S θ - ε) (t.fractionData.frac v · S) :=
  (eventually_lengths two s p h (w := w) flat pθ pε).mono fun _ _ h => h.mono fun _ h S k => (h S k).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

def params {R : Room L} (t : AffinoidFractionData b R A Y) := ((t.err, t.loss, t.width), t.plan, t.shape, t.discs.inner, t.modulus, t.leaves, t.quality)

theorem exists_fractionData {P S} {D : Cells.Discs S} {T Z g e Y' ρ} (M : Stage.SectionFractionData b P D T Z g e Y ρ δ ε) (s : Y' ⊆ Y) : ∃ N : Stage.SectionFractionData b P D T Z g e Y' ρ δ ε,
    N.sites = M.sites ∧ N.narrow = M.narrow ∧ ∀ v φ, (N.frac v · φ) = (Prod.snd ⁻¹' Y').indicator (M.frac v · φ) := by
  refine ⟨M.restrict s, rfl, rfl, fun v φ => funext fun x => ?_⟩
  by_cases i : x.2 ∈ Y'
  · rw [indicator_of_mem (mem_preimage.2 i)]; exact ((M.restrict s).frac_eq i v φ).trans (M.frac_eq (s i) v φ).symm
  · rw [indicator_of_notMem (mem_preimage.not.2 i), Stage.SectionFractionData.frac_of_not _ i]

theorem exists_smaller {R : Room L} (t : AffinoidFractionData b R A Y) {A' Y'} (s : Y' ⊆ Y) (l : region A' (coords m) t.quality ⊆ region A (coords m) t.quality) : ∃ u : AffinoidFractionData b R A' Y',
    params u = params t ∧ ∀ v φ, (u.fractionData.frac v · φ) = (Prod.snd ⁻¹' Y').indicator (t.fractionData.frac v · φ) := by
  obtain ⟨M, a, n, e⟩ := exists_fractionData t.fractionData s
  exact ⟨{ t with fractionData := M, sites_eq := a.trans t.sites_eq, narrow := n ▸ ⟨t.narrow.1.mono l le_rfl, t.narrow.2.mono (subset_univ _) l fun _ _ => le_rfl⟩ }, rfl, e⟩

theorem HoldsForStageData.frequently (two : 2 ≤ m) {ν : ℚ≥0} (pν : (0 : ℝ) < ν) {A' : Leaf.Annulus} {χ : Pt (m + 1) → ℝ} {p : (G × Pt (m + 1) → Bop K) → Prop}
    (h : HoldsForStageData b (shrink A ν) Q fun t => ∃ a, (∃ ψ : Pt (m + 1) → ℝ, (∀ z, z.base ∈ A'.set 0 → χ z ≤ ψ z) ∧ t.Makes ψ a) ∧ p a) (dj : Disjoint Q.sites L.sites)
    (pμ : 0 < μ) (sub : A'.set 0 ⊆ (shrink A ν).set μ) (int : Interior A' (coords m) Y) :
    ∃ᶠ f in fractions A' b χ, ∃ a, p a ∧ ∃ V ⊇ Y, f.1 = (Prod.snd ⁻¹' V).indicator a := fun no => by
  obtain ⟨n, no, big⟩ := ((fractions_iff.1 no).and int.eventually).exists
  have small : ∀ᶠ k in atTop, region (shrink A' 0) (coords m) k ⊆ region (shrink A ν) (coords m) k :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pμ).mono fun k l z i =>
      ⟨⟨set_anti _ l (sub (set_anti _ (by positivity) (set_shrink .. ▸ i.1.1))), i.1.2⟩, i.2⟩
  have eq (k) : region (shrink A' 0) (coords m) k = region A' (coords m) k := by simp [region]
  obtain ⟨r, pr, h⟩ := h
  obtain ⟨⟨k, h, l, s⟩, R, x, y, z⟩ := And.intro (h.and ((eventually_ge_atTop n).and small)).exists (exists_roomy L Q.countable dj pr)
  have := neBot_of_interior_shrink (b := b) (R := R) two pν (interior_region (A := shrink A ν) k)
  obtain ⟨t, ⟨_, ⟨ψ, le, φ, v, ripe, o, cut, ov, dv, rfl⟩, pa⟩, q, no⟩ := ((h _ .rfl (interior_region k) R x y z).and <| (of_quality fun _ => small).and <|
    ((eventually_comap (f := params)).1 (no 0 _ (by simp; positivity) .rfl (eq n ▸ interior_region n) R)).comap params).exists
  replace s := (region_mono l).trans (eq k ▸ s)
  obtain ⟨u, e, h⟩ := exists_smaller t s q
  refine no u e _ ⟨φ, v, ?_, o, cut, ov, dv, rfl⟩ ⟨_, pa, _, big, h v φ⟩
  rw [show u.quality = t.quality from congr($e.2.2.2.2.2.2)]
  exact ⟨ripe.1.mono q le_rfl, ripe.2.mono (subset_univ _) q fun z i => Leaf.negPower_anti (le z (set_anti _ (by positivity) (set_shrink .. ▸ i.1.1)))⟩

theorem Solution.frac {R : Room L} {t : AffinoidFractionData b R A Y} {ψ S} {v : Bop K} (s : Solution t Q ψ S) (dj : Disjoint Q.sites (R.all ∪ R.far)) (o : v.On (R.all ∪ Q.free)ᶜ) (d : Deep 0 v) :
    t.Makes ψ (t.fractionData.frac v · S) ∧ ∀ x, Q.new * t.fractionData.frac v x S = t.fractionData.frac v x S ∧ (t.fractionData.frac v x S).On Q.freeᶜ :=
  ⟨⟨S, v, s.toRipe, s.off.mono (by grind), s.cut, o.mono (by simp), d, rfl⟩, fun x =>
    ⟨by rw [t.fractionData.mul_frac (Q.on_new.mono (sdiff_subset.trans dj.subset_compl_right)), s.new],
      t.fractionData.on_frac (s.off.mono (by grind)) (o.mono (by simp)) (dj.mono Q.subset subset_union_right).subset_compl_left x⟩⟩

end SteinbergForms.Filling.Chow
