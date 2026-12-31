import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SpannedFamilies
import Gln.GaussianModel.SteinbergForms.HodgeMetric.MapToModel.Main

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Lin.Sub Cover Cover.Lengths HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open Divisor (std ample_std)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {I ι κ : Type} [Fintype ι] [Fintype κ] {ε : ℝ}

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {A : Y.Pt → K.Sub ι} {D : Divisor n}

omit [n.AtLeastTwo] in
theorem Frames.List.Spanned.copy (h : Y.gauss.Spanned D ε A) (g) : Y.gauss.Spanned D ε fun y => perm g (A y) := by
  obtain ⟨κ, _, a, m, l⟩ := h
  refine ⟨κ, ‹_›, a.map (g • ·), fun _ _ => Y.perm_mem g (m ..), le_of_eq_of_le (congrArg _ (funext fun y => .trans ?_ ((perm g).dist_eq ..))) l⟩
  simp [-Emb.dist_eq, Lin.Map.range, Bop.perm_toMap]; rfl

theorem _root_.SteinbergForms.HodgeMetricFramesVote.Approx.of_spanned (h : ∀ ε > 0, ∃ D, Y.gauss.Spanned D ε A) : Approx Y {Y.gauss.mean} A :=
  .of_near (fun ε p => let ⟨_, _, _, _, m, l⟩ := h ε p; ⟨_, .range m, by simpa [toMap_eq] using l⟩) le_rfl

theorem _root_.SteinbergForms.Cover.Algebraic.copy {G : DimGroup} {P : Type} [MulAction G P] {pt} {N : Frame K G P} (h : Cover.Algebraic Y pt N) (g) :
    Cover.Algebraic Y pt (N.move g) := fun ψ => .of_spanned fun _ p => ((h ψ).spanned p).imp fun _ k => k.copy g

theorem Frames.List.Spanned.toric {G : Type} [Group G] {T : Y.Toric G} {w} (h : Y.gauss.Spanned (w • std n 1) ε A) (a : Approx Y T.means A) : T.Spanned w ε A := by
  obtain ⟨κ, _, f, m, l⟩ := h
  refine ⟨κ, ‹_›, _, ⟨f, m, fun _ => rfl⟩, fun b r g => le_of_eq_of_le ?_ l⟩
  have key {B : Y.Pt → K.Sub ι} (h : Approx Y T.means B) : ((T.vertex b r).mean fun y => rk (B (T.move g y))) = Y.gauss.mean fun y => rk (B y) := by
    have gauss : Y.gauss.mean ∈ T.means := T.vertex_zero ▸ T.vertex_mem_means 1 0
    refine .trans (Approx.mean_rk_eq (𝓕 := {(T.vertex b r).mean, Y.gauss.mean}) (fun i ε p => ?_) _ _ (by simp) (by simp)) (h.mean_rk T gauss ⟨1, 0, g, by rw [T.vertex_zero]⟩)
    obtain ⟨C, ⟨Φ, e⟩, l⟩ := h i ε p
    have mem {a} (m : a ∈ all Y ∅) : a ∘ T.move g ∈ all Y ∅ := ⟨m.1.elim fun _ k => ⟨_, T.move_mem g k⟩, fun _ => m.2 _⟩
    exact ⟨fun y => C (T.move g y), ⟨⟨Φ.κ, Φ.μ, Φ.f.map (· ∘ T.move g), Φ.h.map (· ∘ T.move g), fun _ _ => mem (Φ.f_mem ..), fun _ _ => mem (Φ.h_mem ..)⟩, fun _ => e _⟩, by simpa [T.vertex_zero, Weight.map_apply] using And.intro (l _ ⟨b, r, g, rfl⟩) (l _ ⟨1, 0, g, rfl⟩)⟩
  simp only [toMap_eq, dist_eq_excess_add_excess, exc, Weight.map_add, Weight.map_sub, key a, key (.range m), key (a.sup (.range m)), key (.sup (.range m) a)]
end

variable {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {A B : ∀ i, (Y i).Pt → (K i).Sub ι}

variable (Y) in
def Spanning (A : ∀ i, (Y i).Pt → (K i).Sub ι) : Prop := ∀ ε > 0, ∃ t : ℝ, ∀ i, (Y i).gauss.Spanned (t • std n 1) ε (A i)

namespace Spanning

theorem eventually (h : Spanning Y A) (p : 0 < ε) : ∀ᶠ t : ℝ in atTop, ∀ i, (Y i).gauss.Spanned (t • std n 1) ε (A i) :=
  let ⟨t, h⟩ := h ε p; (eventually_ge_atTop t).mono fun _ l i => (h i).mono (Divisor.smul_std_le l) le_rfl

theorem const (X : ∀ i, (K i).Sub ι) : Spanning Y fun i _ => X i := fun _ p => ⟨0, fun _ => (Frames.List.Spanned.const _).mono (by simp) p.le⟩

theorem map (h : Spanning Y A) (f : Mat ι κ) : Spanning Y fun i y => (A i y).map f := fun ε p => (h ε p).imp fun _ h i => (h i).map f

theorem of_near (h : ∀ ε > 0, ∃ B, Spanning Y B ∧ ∀ i, ((Y i).gauss.mean fun y => dist (B i y) (A i y)) ≤ ε) : Spanning Y A := fun _ p =>
  let ⟨_, s, l⟩ := h _ (half_pos p); (s _ (half_pos p)).imp fun _ h i => by simpa using (h i).near (l i)

theorem inf (a : Spanning Y A) (b : Spanning Y B) : Spanning Y fun i y => A i y ⊓ B i y := fun ε p => by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨t, pt, a, b, l⟩ := ((eventually_gt_atTop 0).and ((a.eventually q).and ((b.eventually q).and (Frames.List.Spanned.cost_eventually_mul_one_add_inv_pow_sub_one_le n (Nat.card ι) q)))).exists
  exact ⟨_, fun i => ((a i).inf (b i) (ample_std.smul pt) pt).mono (smul_smul ..).le (by linarith)⟩

theorem comap (a : Spanning Y A) (f : Mat κ ι) : Spanning Y fun i y => (A i y).comap f := fun ε p => by
  obtain ⟨t, pt, a, l⟩ := ((eventually_gt_atTop 0).and ((a.eventually (half_pos p)).and (Frames.List.Spanned.cost_eventually_mul_one_add_inv_pow_sub_one_le n (Nat.card ι) (half_pos p)))).exists
  refine ⟨t * t, fun i => ?_⟩
  simpa using ((a i).preimage (f := fun _ => .ofMat f) ⟨.of fun k j _ => (f.row k j : Bop (K i)), fun _ _ => (Y i).forms_mono (by simpa using Divisor.smul_std_le pt.le)
    ((Y i).const_mem _), fun y => (toMap_eq ..).trans (congrFun (ev_mat f) y)⟩ (ample_std.smul pt) pt).mono (δ := ε) (smul_smul ..).le (by linarith)

theorem relImage (a : Spanning Y A) (R : ∀ i, (K i).Sub (ι ⊕ κ)) : Spanning Y fun i y => (R i).relImage (A i y) := by
  simpa only [Lin.Sub.relImage, inf_comm] using ((const R).inf (a.comap .fst)).map .snd

theorem pi {A : κ → ∀ i, (Y i).Pt → (K i).Sub ι} (h : ∀ k, Spanning Y (A k)) : Spanning Y fun i y => .pi (A · i y) := by
  have (s : Finset κ) : Spanning Y fun i y => s.inf fun k => (A k i y).comap (.pull fun j => (k, j)) := by
    induction s using Finset.cons_induction with
    | empty => exact const fun _ => ⊤
    | cons k s _ ih => simpa only [Finset.inf_cons] using ((h k).comap _).inf ih
  convert this .univ; ext; simp [Function.comp_def]

end Spanning

variable {G : DimGroup} {Φ : Width →L[ℝ] Width}

theorem spanning_K {P : I → Type} [∀ i, MulAction G (P i)] {V : ∀ i, Variety (K i) G (P i)} {pt : ∀ i, (Y i).Pt → P i} {N : ∀ i, Frame (K i) G (P i)} {w} {ψ : I → Cell G}
    (framed : ∀ i, ∃ F : Framed (Y i) (V i) (pt i), ∀ w, F.width (Φ w) = w) (alg : ∀ i, Cover.Algebraic (Y i) (pt i) (N i)) (fits : ∀ i, (V i).full.Fits (N i) (ψ i))
    (width : ∀ i, (N i).width ≤ w) : Spanning Y fun i y => (N i).K (pt i y) (ψ i) := fun ε p => by
  obtain ⟨t, pos, big, wide⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun k => eventually_ge_atTop (Φ w k)).and
    ((ample_std.tendsto_volume (std n (Φ (w + w)))).eventually_le_const (u := 1 + ε / 6) (by simpa)))).exists
  refine ⟨t, fun i => ?_⟩
  obtain ⟨F, inv⟩ := framed i
  obtain ⟨g, -, d⟩ := exists_perm_disjoint Set.countable_empty (N i).countable (Y i).countable (by simp)
  have r := ((alg i).copy g).reads d (ψ i)
  have ample := (ample_std (n := n)).smul pos
  have a := (F.excess_std inv ((alg i).copy g) d ((fits i).move g) (d := t • 1) ((F.pull_mono inv (width i)).trans fun k => by simpa using big k)).2
  rw [map_smul, exc, sup_eq_left.2 (((alg i).copy g).mixed_le d ..), rk_inf_pow (On.indep ((Y i).on_frame _) ((N i).move g).on_space d)] at a
  have rank (y) : rk (((N i).move g).K y (ψ i)) = rk ((N i).move g).space - (N i).unit * (ψ i).area := by
    linarith [(V i).full.exc_K ((fits i).move g) y, excess_of_ge₂ (((N i).move g).K_le y (ψ i)), show ((N i).move g).unit * (ψ i).area = (N i).unit * (ψ i).area from rfl]
  have q := mul_nonneg (N i).unit_pos.le (ψ i).area_nonneg
  have mean : ((Y i).gauss.mean fun y => rk (((N i).move g).K (pt i y) (ψ i))) = rk ((N i).move g).space - (N i).unit * (ψ i).area := by simp only [rank]; simp
  have one : (N i).unit * (ψ i).area ≤ 1 := by linarith [r.rk_eq, rk_nonneg (value (Y i) fun y => ((N i).move g).K (pt i y) (ψ i)), rk_le_one ((N i).move g).space]
  rw [div_le_iff₀ ample.volume_pos] at wide
  replace wide := (Divisor.volume_le (D := std n (t • 1 + Φ ((N i).width + (V i).bound • (ψ i).peak))) (by
    rw [← map_smul, ← map_add, Divisor.deg_std, Divisor.deg_std, add_comm]
    exact add_le_add (F.pull_mono inv (add_le_add (width i) ((fits i).wide.trans (width i)))) le_rfl)).trans wide
  have u := (Y i).unit_pos; have := ample.volume_pos
  simpa using ((r.spanned ((N i).move g).countable (fun _ => Frame.on_K ..) ample (ε := ε / 6) (by
    rw [mean]; simp only [(Y i).rk_frame, Frame.move_unit, Frame.move_width] at a ⊢
    linear_combination a + (Y i).unit * (((N i).unit * (ψ i).area) * wide + (t • std n 1).volume * (ε / 6) * one)) (by positivity)).copy g⁻¹).mono le_rfl (by linarith)

open SteinbergForms.Sections in
theorem spanning_emb {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {C : ∀ i, Covering v (Y i)}
    (p : ∀ i, (C i).Pulls Φ) {X : Ω.Sub ι} (m : v.field X) : Spanning Y fun i y => (C i).φ.emb y (onField (C i).hom X) := .of_near fun ε pos => by
  obtain ⟨_, h, -⟩ := v.exists_values m (on_univ X)
  obtain ⟨k, T, ψ, R, t, c, d, -⟩ := v.exists_expr_values h pos
  refine ⟨_, .relImage (.pi fun k => spanning_K (N := fun i => (C i).hom.frame (T k)) (ψ := fun _ => ψ k) (p · |>.framed)
    (fun i => (p i).framed.choose.algebraic ((C i).fits (t k).1 (t k).2).mem)
    (fun i => have f := (C i).fits (t k).1 (t k).2; ⟨(C i).V.subset_full f.mem, f.small, f.wide⟩) fun i => ((C i).hom.width_eq (t k).1).le) fun i => (C i).hom.emb R,
    fun i => Weight.le_const _ fun y => ?_⟩
  have b := v.field_block (t · |>.1) ψ
  let σ := ((C i).φ.emb y).comp (onField (C i).hom) fun _ _ _ h => (onField_mem _ h).1
  have K (k) : σ ((T k).K v.pt (ψ k)) = _ := (congrArg ((C i).φ.emb y ·) (onField_K _ (t k).1 _)).trans ((C i).φ.emb_K ((C i).φ.generic y) ((C i).hom.mem (t k).1) _)
  have const : σ R = _ := (congrArg ((C i).φ.emb y ·) (onField_const _ c)).trans ((C i).φ.emb_const y ((C i).hom.const c))
  rw [← σ.dist_eq m (v.field.relImage (v.const_le c) b), PHom.map_relImage _ (v.const_le c) b, dist_comm] at d
  change dist _ (σ X) ≤ ε
  clear_value σ
  simpa [Frame.block, v.field_K, K, const, t] using d.le

end SteinbergForms.Filling
