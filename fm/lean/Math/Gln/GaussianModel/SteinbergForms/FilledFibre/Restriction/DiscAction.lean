import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.CountableWalls
import Gln.GaussianModel.SteinbergForms.FilledFibre.AffinoidFractions.LowerBound
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.LocalSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.DiscFractions.Action

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations hiding deg
open Maass RankTwoForms ValuedField Filter Topology MeasureTheory MulOpposite Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Setting Pt)
open Limit (Outline)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G I O : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G}
  {A : Leaf.Annulus} {W : Walls m} {D F : Divisor (m + 1)} {P : Outline} {q n : ℕ} {T : Set Site} {e : Bop K} {S : L.Fun}
open Make Stage
open Cells (apart above)

variable (W F P q n T e S) in
def Product (Y : Set (G × Pt (m + 1))) (C : ℝ) (f : (G × Pt (m + 1) → Bop K) × Set G × ℝ) : Prop := ∀ V θ, P.area.Inner 1 W V → ∃ (S' : L.Fun) (y : Bop K),
  (L.left e S' = S' ∧ S'.IsSection V θ ∧ S'.IsBoundedByPow univ V fun z => Leaf.pw (low z F - P.rise q z - C)) ∧ Deep 0 y ∧ (1 - y).rank ≤ e.rank / (n + 1) ∧
    ∀ x ∈ Y, ∃ c, Nearly T (1 / (n + 1)) c ∧
      Cells.Low (L.left c (L.left (f.1 x) (op y • S) - S')) (x.1 • f.2.1) {z | apart x.2 z ≤ f.2.2 ∧ z.base ∈ P.disc q} n

theorem Product.perm {Y C a p} {g : Equiv.Perm Site} (f : ∀ s ∈ L.sites, g s = s) (l : L.sites ⊆ T) (o : ∀ x, (a x : Bop K).On L.sitesᶜ) (k : e.On L.sitesᶜ)
    (h : Product W F P q n (g '' T) (g • e) ((L.copy g f).map S) Y C (g • a, p)) : Product W F P q n T e S Y C (a, p) := fun V θ i => by
  obtain ⟨S', y, ⟨x₁, x₂, x₃⟩, d, r, H⟩ := h V θ i
  obtain ⟨⟨S', rfl⟩, y, rfl⟩ := And.intro ((L.copy g f).map.surjective S') (MulAction.surjective g y)
  have rk (y : Bop K) : (1 - g • y).rank = (1 - y).rank := by rw [← Bop.rank_perm g (1 - y), smul_sub, smul_one]
  refine ⟨S', y, ⟨(L.copy g f).map.injective (((L.copy g f).left _ k).trans x₁), (Setting.isSection_copy f).1 x₂, (Setting.le_copy f).1 x₃⟩,
    by simpa using d.perm g⁻¹, by simpa only [rk, Bop.rank_perm] using r, fun x i => ?_⟩
  obtain ⟨c, N, H⟩ := H x i
  obtain ⟨c, rfl⟩ := MulAction.surjective g c
  have off : c.On Tᶜ := by simpa [← image_compl_eq g.bijective] using N.off.perm g⁻¹
  exact ⟨c, ⟨off, by simpa using N.deep.perm g⁻¹, rk c ▸ N.rank⟩, (Setting.le_copy f).1 <| by
    simpa only [(L.copy g f).left _ (off.mono (compl_subset_compl.2 l)), _root_.map_sub, (L.copy g f).left _ (o x), (L.copy g f).smul, Pi.smul_apply] using H⟩

variable (L A W D F n) in
def OnDiscs (Y : Set (G × Pt (m + 1))) (C : ℝ) (f : (G × Pt (m + 1) → Bop K) × Set G × ℝ) : Prop := ∀ P : Outline, P.area.centre ∈ A.set (1 / (n + 1)) →
  ∀ᶠ q in atTop, ∃ V θ, ∃ δ > 0, P.area.Inner 1 W V ∧ ∀ {g : Equiv.Perm Site} {T₀ T e} {S : L.Fun}, (∀ s ∈ L.sites, g s = s) → (∀ x, (g • f.1 x).On Tᶜ) →
    L.sites ⊆ T₀ → T₀ ⊆ T → T.Countable → (T \ T₀).Infinite → IsProj e → e.On (T₀ \ L.sites) → e.rank ∈ Ioc 0 δ →
      Make.Source T e V θ (fun z => low z D - P.rise q z) S → Product W F P q n T e S Y C (g • f.1, f.2)

theorem exists_disc (P : Outline) (ρ : ℕ) : ∀ᶠ q in atTop, ∃ A : Leaf.Annulus, A.holes = ∅ ∧ A.centre = P.area.centre ∧ A.depth = (P.frameCircle q).depth - ρ ∧
    A.set 0 = P.disc (q - ρ) := (eventually_ge_atTop ρ).mono fun q l =>
  ⟨shrink P.area (2 + (q - ρ : ℕ)), by simp [shrink, P.holes], rfl, by simp [shrink, Outline.frameCircle, l]; ring, by rw [set_shrink, zero_add, NNRat.cast_add, NNRat.cast_natCast]; simp [Outline.disc]⟩

theorem depthSum_single_circle (z : Pt (m + 1)) (c : ℝ) : baseWeightValuation z.base (.single (P.frameCircle q) c) = c * ((P.frameCircle q).depth - P.rise q z) := by simp [Outline.rise, Leaf.Potential.lg]

theorem mild_rise (d : D ∈ poles W) (c : ℝ) : Mild A W fun z => low z D - P.rise q z - c := by
  convert mild_total (A := A) d (.single (P.frameCircle q) 1) (-(P.frameCircle q).depth - c) using 2; rw [depthSum_single_circle]; ring

theorem eventually_holds {μ} (h : P.area.centre ∈ A.set μ) : ∀ᶠ q in atTop, A.Holds μ (P.frameCircle q) :=
  (P.tendsto_pw_rim_depth.eventually (Ioc_mem_nhdsGT (NNReal.coe_pos.2 (Leaf.negPower_pos (A.depth + μ))))).mono fun q l =>
    ⟨max_le (by simpa [← NNReal.coe_le_coe, norm_sub_rev, Outline.frameCircle] using h.1) l.2,
      fun k j => le_sup_of_le_left (by simpa [← NNReal.coe_le_coe, norm_sub_rev, Outline.frameCircle] using h.2 k j)⟩

theorem product_of_room {b : Back L} {R A Y ψ a V θ δ χ Z C p} {t : Make.AffinoidFractionData b R A Y} (k : t.Makes ψ a) (h : ∀ {T₀ T e} {S : L.Fun}, T ⊆ R.all → L.sites ⊆ T₀ → T₀ ⊆ T →
      T.Countable → (T \ T₀).Infinite → IsProj e → e.On (T₀ \ L.sites) → e.rank ∈ Ioc 0 δ → Make.Source T e V θ χ S → Product W F P q n T e S Z C (a, p))
    {g : Equiv.Perm Site} {T₀ T e} {S : L.Fun} (f : ∀ s ∈ L.sites, g s = s) (o : ∀ x, (g • a x).On Tᶜ) (s₀ : L.sites ⊆ T₀) (s₁ : T₀ ⊆ T) (c : T.Countable)
    (i : (T \ T₀).Infinite) (pe : IsProj e) (oe : e.On (T₀ \ L.sites)) (r : e.rank ∈ Ioc 0 δ) (s : Make.Source T e V θ χ S) : Product W F P q n T e S Z C (g • a, p) := by
  have off := k.off; have sites := R.sites.trans R.subset
  obtain ⟨E, cE, oE⟩ : ∃ E : Set Site, E.Countable ∧ ∀ x, (a x).On E := by
    obtain ⟨φ, v, -, far, -, -, -, rfl⟩ := k
    clear * - far
    obtain ⟨⟨S, s, p⟩, T, c, q⟩ := And.intro φ.exists_on v.exists_on
    exact ⟨_, (s.union c).union R.isSwap.right, t.fractionData.on_frac (R := S ∪ T ∪ R.far) ((p.inter far).mono fun _ i => .inl (.inr ⟨.inl (.inl i.1), i.2⟩)) (q.mono fun _ i => .inl (.inr i)) subset_union_right⟩
  obtain ⟨u, fix, into⟩ := Limit.exists_perm_into (T := R.all) (L.countable.union (cE.mono (inter_subset_left (t := R.allᶜ ∩ (g⁻¹ : Equiv.Perm Site) '' Tᶜ))))
    (c.image (g⁻¹ : Equiv.Perm Site)) (R.infinite.mono fun s i => ⟨R.subset i.1, (·.elim i.2 (·.2.1 (R.subset i.1)))⟩)
  have F (s) (i : s ∈ L.sites) : (u * g⁻¹) s = s := (congrArg u (Equiv.Perm.inv_eq_iff_eq.2 (f s i).symm)).trans (fix s (.inl i))
  refine .perm F (s₀.trans s₁) (fun x => (o x).mono (compl_subset_compl.2 (s₀.trans s₁))) (oe.mono fun _ => And.right) ?_
  rw [show (u * g⁻¹) • g • a = a by
    rw [mul_smul, inv_smul_smul]; exact funext fun x => ((oE x).inter ((off x).inter (inv_smul_smul g (a x) ▸ (o x).perm g⁻¹))).fixed (fix · <| .inr ·)]
  refine h (T₀ := (u * g⁻¹) '' T₀) ((image_comp u _ T).le.trans (into.trans (union_subset (fun s i => i.2.elim (sites ·) fun j => ?_) .rfl)))
    (fun s i => ⟨s, s₀ i, F s i⟩) (image_mono s₁) (c.image _) (image_sdiff (u * g⁻¹).injective .. ▸ i.image (u * g⁻¹).injective.injOn) (pe.perm _)
    (by simpa only [image_sdiff (u * g⁻¹).injective, Site.image_of_fix F] using oe.perm (u * g⁻¹)) (by rwa [Bop.rank_perm])
    ⟨(L.copy _ F).on_iff.2 s.on, by rw [← (L.copy _ F).left _ (oe.mono fun _ => And.right), s.cut], (Setting.isSection_copy F).2 s.isSection, (Setting.le_copy F).2 s.le⟩
  exact ((image_compl_eq g⁻¹.bijective).le j.2.2 i.1).elim

def Spreads {b : Back L} {R A Y V d} (t : Make.AffinoidFractionData b R A Y) (core : G × Y → Bop K) {X : L.Listing (gauss m) V} (J : Rack X d T e) (mem : ∀ j, X.piece j ⊆ Y)
    (ψ : Pt (m + 1) → ℝ) (S χ : L.Fun) (U : G × Y → Set G) (N : G × Y → Set (Pt (m + 1))) (θ : ℝ) : Prop := ∀ {T' Z g φ u y}, R.all ⊆ T' → Swap T' Z g →
  Ripe A (coords m) t.quality ψ φ → φ.On T' → Deep 0 u → Deep 0 y → (∀ j, letI c := t.fractionData.cell ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)
      g • c.read φ * ((J.jets j).read S * u) = g • c.read t.fractionData.narrow * ((J.jets j).read χ * y)) → ∀ x,
    Cells.Low (op (g • (core x * (t.fractionData.cell x).read φ) * u) • S - op (g • (core x * (t.fractionData.cell x).read t.fractionData.narrow) * y) • χ) (U x) (N x) θ

set_option maxHeartbeats 400000 in
theorem Spreads.acts {b : Back L} {R A Y V d ψ χ U N θ ε a core} {t : Make.AffinoidFractionData b R A Y} {X : L.Listing (gauss m) V} {J : Rack X d T e} {mem}
    (h : Spreads t core J mem ψ S χ U N (θ + 3 * t.loss)) (cores : t.Cores ε core) (pε : 0 ≤ ε) (lε : t.err ≤ ε) (sT : T ⊆ R.all) (oS : S.On T) (oχ : χ.On T)
    (int : Deep 0 (J.read S)) (fills : (∑ j, J.block j).rank - (J.read χ).count t.loss ≤ ε * (∑ j, J.block j).rank)
    (read : ∀ φ, Ripe A (coords m) t.quality ψ φ → ∀ j, Deep 0 ((t.fractionData.cell ((X.point j).1, ⟨_, mem j (X.point_mem j).2⟩)).read φ)) (makes : t.Makes ψ a) :
    ∃ y k : Bop K, Deep (-(2 * t.loss)) y ∧ Deep 0 k ∧ (1 - k).rank ≤ 2 * ε * (∑ j, J.block j).rank ∧ ∀ x : G × Y, ∃ c, Nearly R.all (3 * ε) c ∧
      Cells.Low (L.left c (L.left (a (x.1, x.2)) (op k • S) - op y • χ)) (U x) (N x) θ := by
  have sites := R.sites.trans R.subset; have oa := makes.off
  obtain ⟨φ, u, ripe, oφ, cut, ou, du, rfl⟩ := makes
  replace oχ := oχ.mono (sT.trans le_sup_left); replace oS := oS.mono (sT.trans le_sup_left)
  obtain ⟨y, k, dy, dk, rk, H⟩ := (t.fractionData.fractionConstruction.comap id lε).exists_action (l := (J.mono sT).reading mem S) (θ := θ) (m := core) (p := J.read χ)
    (fun x => Limit.isRel_low sites oS oχ (U x) (N x)) ⟨(J.mono sT).blocks, le_rfl, t.fractionData.fractionConstruction.off (J.on_read oS sT), int, J.sum_read S⟩ (J.on_read oS sT)
    ⟨t.fractionData.fractionConstruction.off (J.on_read oχ sT), J.sum_read χ, fills⟩ pε ou du (t.fractionData.off_read oφ) (t.fractionData.jets_read cut) (read φ ripe)
    (fun x => t.fractionData.fractionConstruction.off (cores.on x)) cores.rank fun u y du dy rel x => by
      obtain ⟨T', large, Z, p, fix, swap, on⟩ := exists_wider R.isSwap sites oφ
      have e₁ (x) := read_copy (t.fractionData.cell x) (fix · <| sites ·) (fix · <| t.fractionData.subset.2 ·) φ
      have e₂ {a : Bop K} (o : a.On R.all) : p⁻¹ • a = a := inv_smul_eq_iff.2 (o.fixed fix).symm
      have H := h large swap ⟨(Setting.isSection_copy _).2 ripe.1, (Setting.le_copy _).2 ripe.2⟩ on du dy (fun j => by
        simp only [mul_smul, e₁, inv_smul_smul, e₂ (t.fractionData.fractionConstruction.on_frame _)]
        exact ((J.mono sT).block_mix (fun j => R.isSwap.off_copy (t.fractionData.off_read oφ (((J.mono sT).reading mem S).pt j))) j _ _).symm.trans
          (congr(J.block j * $rel).trans ((J.mono sT).block_mix (fun _ => R.isSwap.off_copy (t.fractionData.fractionConstruction.off (t.fractionData.fractionConstruction.on_frame _))) j _ _))) x
      simp only [mul_smul R.swap, smul_mul' p⁻¹, e₁, inv_smul_smul, e₂ (t.fractionData.fractionConstruction.on_frame _), e₂ (cores.on _)] at H
      exact H
  refine ⟨y, k, dy, dk, rk, fun x => (H x).imp fun c ⟨oc, dc, rc, H⟩ => ⟨⟨oc, dc, rc⟩, ?_⟩⟩
  have left {c : Bop K} (o : c.On R.allᶜ) {S : L.Fun} (p : S.On R.all) (u : Bop K) : L.left c (op u • S) = op (c * u) • S := by
    rw [_root_.map_smul, p.left_eq (by rwa [union_eq_left.2 sites]), smul_smul, op_mul]
  rw [left (oa _) oS, _root_.map_sub, left oc oS, left oc oχ]; beta_reduce; rw [t.fractionData.frac_eq x.2.2]; exact H

end SteinbergForms.Filling.Stokes
