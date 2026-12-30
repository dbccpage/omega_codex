import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.ChartIndependence
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.AffineExpressions
import Gln.GaussianModel.SteinbergRankThree.Labels.Formulas.Basic
import Gln.GaussianModel.SteinbergRankThree.Labels.Approximate.Copies

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Matrix Topology

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] {κ κ' : Type} [Finite κ] [Finite κ'] {ι V : σ → Type}

theorem Bop.Represents.of_perm {Y : K.Sub κ} {f : Mat κ κ'} {w a b g} (h : Represents (perm g Y) f w a b) : Represents Y f w a b :=
  ⟨by rw [← h.rk_eq, ← Hom.map_map, Emb.rk_eq], fun n l => by rw [← len_move g]; simpa using h.len_le n l⟩

theorem IsSlowFamily.option [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] {J : Type} {m : J → P → ∀ i, Matrix (ι i) (ι i) Cl} (h : IsSlowFamily m)
    (n : ∀ᶠ i in σ.𝒰, Nonempty (ι i)) : IsSlowFamily fun j : Option J => j.elim (fun _ _ => 1) m := fun ρ ε p => by
  filter_upwards [h ρ ε p, self_mem_nhdsWithin] with η h (q : 0 < η) z m
  obtain ⟨T, f, o, r, d⟩ := h z m
  refine ⟨T, f, o, r, Option.rec (le_trans ((ordRank_congr (.of_forall fun i => ?_)).trans (ordRank_zero ?_)).le p.le) d⟩
  · ext; simp [onJets, actOn]
  · filter_upwards [n, (σ.tendsto_cast.const_mul_atTop q).eventually_ge_atTop 1] with i _ l
    have := nonempty_jet (P := P) (Nat.floor_pos.2 l)
    infer_instance

variable [AdicField σ K]

namespace Formula
variable (F : Formula κ P K)

abbrev pencil [Fintype F.Index] (c : Option F.Index → Bop K) : Pencil P K :=
  ⟨F.Basis, F.chart, F.chart_one, _, c, fun j => j.elim (fun _ _ => 1) F.mat, Option.rec .one F.analytic⟩

variable {F} in
theorem Within.onSpace_move {S} (w : F.Within S) {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) (R : Chart V) (d : Disjoint R.sites F.chart.sites)
    (d' : Disjoint (R.move g).sites F.chart.sites) (μ) : F.onSpace (R.move g) μ = perm g (F.onSpace R μ) := by
  have s : (F.chart.move g).sites = F.chart.sites := (Finset.image_congr fun s m => f s (w.chart m)).trans Finset.image_id
  have e (i u c) : Set.EqOn ((F.chart.move g).emb i u c) (F.chart.emb i u c) F.chart.sites := fun s m =>
    congrArg _ (g.symm_apply_eq.2 (f s (w.chart m)).symm)
  have k (a) : ordMap K ((R.tens F.chart d).move g) a = ordMap K ((R.move g).tens F.chart d') a := by
    rw [Near.move_tens _ _ _ _ (s ▸ d')]
    refine ordMap_of_links (fun _ => .refl _) (fun i u v x y => ?_) a
    have this (x u c) : Set.EqOn x ((F.chart.move g).emb i u c) F.chart.sites ↔ _ := ⟨(·.trans (e ..)), (·.trans (e ..).symm)⟩
    simp only [Chart.links_tens, s, this]; rfl
  rw [onSpace, onSpace, dite_eq_left d, dite_eq_left d', ← eval_move]
  simp only [k]
  exact congrArg (Lin.Sub.relImage · _) (On.fixed w.expr f).symm

structure IsPencilDifference (f : κ' → κ) (w : ℝ) (a b : Pencil P K) : Prop where
  left : a.IsSlow
  right : b.IsSlow
  pos : 0 < w
  value (z) : rk ((F.value z).map (.pull f)) = w * ((a.value z).rank - (b.value z).rank)
  space {V : σ → Type} [∀ i, DecidableEq (V i)] {R : Chart V} (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) : ordMap K R (fun _ => 1) = 1 →
    F.Within (↑R.sites)ᶜ → (∀ᶠ i in σ.𝒰, ∀ c, μ i (fun _ => c) = c • 1) → ∃ R' : Chart V, a.Off R'.sites ∧ b.Off R'.sites ∧
      ordMap K R' (fun _ => 1) = 1 ∧ Bop.Represents (F.onSpace R μ) (.pull f) w (a.op R' μ) (b.op R' μ)

theorem exists_isPencilDifference (f : κ' → κ) : ∃ w a b, F.IsPencilDifference f w a b := by
  have := Fintype.ofFinite F.Index
  obtain ⟨T, _, _, w, p, d, ⟨a, oa, ea⟩, ⟨b, ob, eb⟩, h⟩ := Bop.exists_represents F.chart.sites.countable_toSet F.expr f
  simp only [ea, eb, Fintype.sum_option, Option.elim] at h
  have s := F.slow.option (nonempty_of_chart_one F.chart_one)
  refine ⟨w, F.pencil a, F.pencil b, ⟨s, oa⟩, ⟨s, ob⟩, p, fun z => ?_, fun {V _ R} μ e o c => ?_⟩
  · simpa only [Pencil.value, Fintype.sum_option, Option.elim, ordOp_eq_one.2 F.chart_one, val_ordOp, value] using
      (h (fun j => ordOp K F.chart (F.mat j z)) fun j => (on_ordOp ..).mono d.subset_compl_right).rk_eq
  obtain ⟨⟨A, cA, oA⟩, B, cB, oB⟩ := And.intro (F.pencil a).exists_off (F.pencil b).exists_off
  obtain ⟨S, l, cS, oS⟩ := On.exists_countable o.expr
  have wS : F.Within (F.chart.sites ∪ S) := ⟨Set.subset_union_left, On.mono oS Set.subset_union_right⟩
  obtain ⟨g, fix, n⟩ := exists_perm_disjoint (F.chart.sites.countable_toSet.union cS) R.sites.countable_toSet
    (((cA.union cB).union T.countable_toSet).mono Set.sdiff_subset) Set.disjoint_sdiff_left
  have n : Disjoint (A ∪ B ∪ T) (R.move g).sites := Set.disjoint_right.2 fun x m k => by
    obtain ⟨y, r, rfl⟩ := Finset.mem_image.1 m
    exact Set.disjoint_right.1 n ⟨y, r, rfl⟩ ⟨k, fun k => Set.union_subset o.chart l k (by rwa [g.injective (fix _ k)])⟩
  simp only [Set.disjoint_union_left] at n
  have x := oA _ n.1.1
  refine ⟨_, x, oB _ n.1.2, chart_one_move e g, .of_perm (g := g) ?_⟩
  have one : ordOp K ((R.move g).tens F.chart x.chart) (actOn μ fun (_ : P) _ => 1) = 1 := by
    refine (ordOp_congr _ (c.mono fun i c => ?_)).trans (ordOp_eq_one.2 (chart_one_tens (chart_one_move e g) F.chart_one _))
    rw [← one_kronecker_one]; ext; simp only [actOn, of_apply, c, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, mul_comm]
  rw [← wS.onSpace_move fix R (Finset.disjoint_right.2 fun _ m => o.chart m) x.chart, onSpace, dite_eq_left x.chart, Pencil.op_eq x,
    Pencil.op_eq (oB _ n.1.2)]
  simpa only [Fintype.sum_option, Option.elim, one, val_ordOp] using h (fun j => ordOp K ((R.move g).tens F.chart x.chart) (actOn μ (F.mat j)))
    fun j => (on_ordOp ..).mono (by rw [Chart.tens_sites, Finset.coe_union]; exact (n.2.symm.union_left d).subset_compl_right)

theorem exists_pencils : ∃ (a b : Pencil P K) (w : ℝ), a.IsSlow ∧ b.IsSlow ∧ 0 < w ∧
    (∀ z, rk (F.value z) = w * ((a.value z).rank - (b.value z).rank)) ∧
    ∀ t > 0, ∀ R : Chart fun i => Jet P (t * σ.N i), ordMap K R (fun _ => 1) = 1 → F.Within (↑R.sites)ᶜ → ∀ z,
      rk (F.jets R z) = w * ((a.rank fun i => jetMul (t * σ.N i) z) - b.rank fun i => jetMul (t * σ.N i) z) := by
  obtain ⟨w, a, b, h⟩ := F.exists_isPencilDifference id
  have m (X : K.Sub κ) : X.map (.pull id) = X := by ext; simp
  refine ⟨a, b, w, h.left, h.right, h.pos, by simpa only [m] using h.value, fun t p R e o z => ?_⟩
  have := NeZero.of_pos p
  obtain ⟨R', x, y, e, r⟩ := h.space (fun i => jetMul (t * σ.N i) z) e o (by simp)
  simpa only [m, Pencil.rank_op x e (.jetMul z), Pencil.rank_op y e (.jetMul z), jets] using r.rk_eq

end Formula
end SteinbergRankThree
