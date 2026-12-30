import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Packings.CellClass.JetSurjectivity
import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Submodularity

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Divisor Filter Topology Hodge Hodge.Variety Finset
variable {Ω : Lin} [Tensor Ω] [Complete Ω]

theorem Hodge.Variety.cls_submodular {V : Variety Ω} {N A K R : Ω.Sub Unit} (x : V.Finite (sys N A)) (k : V.const K) (r : V.const R) (e : K ⊔ R = N)
    (g : exc N A ≤ exc (K ⊓ R) A) : V.cls (sys N A) + V.cls (sys (K ⊓ R) A) ≤ V.cls (sys K A) + V.cls (sys R A) := by
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 x.over
  have c a : V.const (![K, R, N, K ⊓ R] a) := by fin_cases a; exacts [k, r, n, V.const.inf k r]
  have l a : K ⊓ R ≤ ![K, R, N, K ⊓ R] a ∧ ![K, R, N, K ⊓ R] a ≤ N := by fin_cases a <;> simp [← e, inf_le_sup]
  have rank a := le_antisymm (excess_mono₃ (l a).2 le_rfl) (g.trans (excess_mono₃ (l a).1 le_rfl))
  refine sub_nonneg.1 <| (sum_cls_nonneg (c := ![1, 1, -1, -1]) (fun a _ => x.sub (c a) (l a).2 ((rank a).symm ▸ p)) (by simp [Fin.sum_univ_four])
    fun M m Λ z => ?_).trans_eq (by simp [Fin.sum_univ_four]; abel)
  simp only [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_sys, rank, ← mul_div_assoc, ← sum_div]
  refine div_nonneg ?_ (mul_pos p m.pos).le
  simp [Fin.sum_univ_four, ← e]
  linarith [Sys.preHull_mul_submodular (k := V.const) z (le_refl (K ⊓ R)) A M]

namespace Surface.Var
variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {u v : S.Var} [u.Pointed] [v.Pointed] {z : ℕ → P} {x : P}
  {ζ : Profile G} (s : tsupport ζ ⊆ interior S.nhd)
include s

theorem exists_sum_cell_le {F : S.Ground} [F.Pointed] (l : F.GroundLe v.toGround) (i : F.Independent z) (r : ∀ n, v.Rational (z n)) :
    ∃ δ > 0, ∀ᶠ w : ℝ in atTop, ∀ n : ℕ, n < δ * w ^ 2 → ∑ j ∈ range n, v.cell (z j) ζ ≤ w • v.H := by
  obtain ⟨χ, -, small, -, one, -⟩ := Level.exists_flat ⊥ (nhd_mem_bot S) one_pos
  obtain ⟨δ, d, h⟩ := i.exists_spanning ((tsupport_sup_eq ζ χ).trans_subset (Set.union_subset (s.trans interior_subset) small))
  refine ⟨δ, d, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0, eventually_ge_atTop (S.bound * ζ.peak * 1)] with w h p wide n lt
  obtain ⟨T, m, rfl⟩ := F.exists_frame p
  replace h := h T m rfl; replace m := l.frames m
  have pad := Level.thin_bot (G := G) ▸ v.tower.tendsto_pad m
  simpa [H] using le_of_tendsto_of_tendsto (tendsto_finsetSum (range n) fun j _ => pad.sub (tendsto_cell (r j) s m zero_le_one wide)) pad <| by
    filter_upwards [S.thin_fits (v.subset m), thin_ne_zero, thin_le_profile (one_pos.trans_eq (one.self_of_nhdsSet 1 rfl).symm)] with α f ne le
    let I n := T.space ⊓ (range n).inf fun j => T.K (z j) ζ
    have c n : v.const (I n) := v.const.inf (v.const_space m) (inf_induction (Class.top _) (fun _ a _ b => Class.inf _ a b) fun j _ => r j T m ζ)
    have span (n : ℕ) (lt : n < δ * T.width ^ 2) {ψ} (le : ψ ≤ ζ ⊔ χ) : T.K (z n) ψ ⊔ I n = T.space := le_antisymm (by simp [I])
      ((h n lt).trans (sup_le_sup (T.K_anti _ le) (inf_le_inf_left _ (inf_mono_fun fun _ _ => T.K_anti _ le_sup_left))))
    refine (le_add_of_nonneg_right (nef_cls (sys (I n) (T.K v.pt α))).nonneg).trans ?_
    induction n with
    | zero => simp [I, Var.pad]
    | succ n ih =>
      have lt' := (Nat.cast_le.2 n.le_succ).trans_lt lt
      have e : I (n + 1) = T.K (z n) ζ ⊓ I n := by simp only [I, range_add_one, inf_insert]; ac_rfl
      have g := Hulls.exc_sup_eq_sub_of_le (show I (n + 1) ≤ _ from inf_le_left) (T.K (z (n + 1)) α)
      rw [span _ lt (le.trans le_sup_right), excess_self₃, eq_comm, sub_eq_zero, S.exc_K f, ← S.exc_K f v.pt] at g
      have := cls_submodular (Stage.Fits.finite (s := v.tower) ⟨m, f, Level.bot_fixes, ne⟩) (r n T m ζ) (c n) (span n lt' le_sup_left)
        (e ▸ g.trans_le (v.excess_cell_le_generic m f (c _) _))
      rw [sum_range_succ, e]
      exact sub_nonneg.1 ((sub_nonneg.2 (add_le_add (ih lt') this)).trans_eq (by simp only [real_one_smul, kernelClass, Var.pad]; abel))

variable (l : u.toGround.GroundLe v.toGround) (p : v.pt = u.pt)

theorem cl_dot_cell_congr {y : P} (g : u.Generic x) (g' : u.Generic y) (r : v.Rational x) (r' : v.Rational y) (a) :
    (Map.ofLe l p).towerHom.cl a ⬝ v.cell y ζ = (Map.ofLe l p).towerHom.cl a ⬝ v.cell x ζ := by
  let o : S.Var := ⟨u.toGround, x, g⟩
  let w : S.Var := ⟨u.enlarge o.field o.const_le o.rich_field, u.pt,
    p ▸ v.generic.anti ⟨(u.adjoin_le).2 ⟨l.const, fun T m => r T (l.frames m)⟩, l.frames⟩⟩
  have le : u.toGround.GroundLe w.toGround := ⟨o.const_le, le_rfl⟩
  have : w.Pointed := le.pointed
  have key {y} (g : u.Generic y) (r : v.Rational y) :
      (Map.ofLe l p).towerHom.cl a ⬝ v.cell y ζ = (Map.ofLe le rfl).towerHom.cl a ⬝ w.cell x ζ := by
    obtain ⟨σ, c, k⟩ := o.exists_emb g
    let f : w.toGround.Hom v.toGround := ⟨σ, id,
      PartialFieldEmb.mem_of_adjoin σ (fun X h => (c h).symm ▸ l.const h) fun q => (k _ q.1.2 q.2).symm ▸ r _ (l.frames q.1.2) _, (l.frames ·),
      fun _ => (one_mul _).symm, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun m => c (u.const_space m),
      fun m n d a b => by rw [Scaling.one_app]; exact c (u.const_D m n d a b)⟩
    let φ := Map.ofHom f le_rfl
    have cell := φ.cl_cell (x := x) (fun _ => o.field_K) s (fun ψ => (Scaling.one_app ψ).trans ψ.real_one_smul.symm) r s fun T m =>
      ⟨T, l.frames m, (one_mul _).symm, fun ψ => ⟨Map.ofHom_K f _ m ψ, (Map.ofHom_const f _ (o.field_K m ψ)).trans ((k T m ψ).trans (by simp))⟩⟩
    have same : (Map.ofLe l p).towerHom.cl = (φ.towerHom.comp (Map.ofLe le rfl).towerHom).cl := Hom.cl_congr fun A =>
      PartialFieldEmb.ext_adjoin (k := u.const) (A := u.kernels u.pt) _ _ (fun X h => ((Map.ofHom_const f le_rfl (le.const h)).trans (c h)).symm)
        (fun q => ((Map.ofHom_K f le_rfl q.1.2 q.2).trans (by rw [p, Scaling.one_app]; rfl)).symm)
    rw [same, Hom.cl_comp, ← cell.trans (one_smul ℝ _), ContinuousLinearMap.comp_apply, Hom.cl_dot, (φ.scale_hom _).trans (one_pow 2), one_mul]
  rw [key g r, key g' r']

theorem cl_dot_cell (i : u.Independent z) (r : ∀ n, v.Rational (z n)) (a n) : (Map.ofLe l p).towerHom.cl a ⬝ v.cell (z n) ζ = 0 := by
  have g n : u.Generic (z n) := let ⟨_, l, g, _⟩ := i n; g.anti l
  suffices (form (v.cell (z n) ζ)).comp (Map.ofLe l p).towerHom.cl = 0 from (dot_comm ..).trans congr($this a)
  refine ext_cls fun X _ => (dot_comm (v.cell (z n) ζ) _).trans ?_
  have nef := (Map.ofLe l p).towerHom.nef (nef_cls X)
  have same j := cl_dot_cell_congr s l p (g n) (g j) (r n) (r j) (u.variety.cls X)
  change (Map.ofLe l p).towerHom.cl (u.variety.cls X) ⬝ _ = 0
  generalize (Map.ofLe l p).towerHom.cl (u.variety.cls X) = ξ at *
  refine le_antisymm (le_of_not_gt fun pos => ?_) (by simpa using nef.dot_le (cell_nonneg (r n) s))
  obtain ⟨δ, d, h⟩ := exists_sum_cell_le s l i r
  obtain ⟨k, big⟩ := exists_lt_nsmul pos (ξ ⬝ v.H)
  obtain ⟨w, h, w0, lt⟩ := (tendsto_natCast_atTop_atTop.eventually (h.and ((eventually_gt_atTop 0).and (eventually_gt_atTop (k / δ))))).exists
  have := nef.dot_le (h (k * w) (by push_cast; linear_combination (w : ℝ) * (div_lt_iff₀ d).1 lt))
  simp only [dot_sum, same, sum_const, card_range, nsmul_eq_mul, dot_smul, Nat.cast_mul] at this big
  linarith [mul_lt_mul_of_pos_left big w0]

end Surface.Var
end SteinbergRankThree
