import Gln.GaussianModel.MaassForms.Classes.Invariance.SubsystemExcess
import Gln.GaussianModel.MaassForms.Classes.Invariance.QuotientSlopes
import Gln.GaussianModel.MaassForms.Classes.Hull.Boxes
import Gln.GaussianModel.MaassForms.Classes.Product.Hom
import Gln.GaussianModel.MaassForms.Classes.Hull.ThinCellSlopes
import Gln.GaussianModel.MaassForms.Classes.Variety
import Gln.GaussianModel.MaassForms.Curve.Ideals

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Invariance

section
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {ι ι' : Type} {V : Product Ω ι} {V' : Product Ω' ι'} {e : ι ↪ ι'} {c : ι → ℝ}
  {X Y : Sys Ω} {i : ι} {N A : Ω.Sub Unit} {ε : ℝ} {T : Frame Ω (V.curve i).G (V.curve i).P}

theorem Invariance.bundle_emb_cell (m : T ∈ V.frames i) (α : Profile _) : Bdl ((V.height i).emb (T.K (α.about (V.pt i)))) :=
  ((V.isVar i).bdl_iff (V.finiteHeight_kernel m α).1).2 ((V.var i).subbundle_kernel (V.frames_subset i m) α)

theorem Invariance.h0_cell (m : T ∈ V.frames i) (α : Profile _) {w} (l : w ≤ α.mass) : h0 ⊥ ((V.height i).emb (T.K (α.about (V.pt i)))) w ≤ 0 := by
  have := (V.curve i).rich
  rw [(V.isVar i).h0_eq ((V.finiteHeight_iff₂.1 (V.finiteHeight_kernel m α)).2 i)]
  exact ((V.var i).h0_K_le (V.frames_subset i m) α w).trans (by simp [l])

theorem Product.Hom.exists_stretches (f : V.Hom V' e c) (i) : ∃ ψ : SitedFieldEmbedding (V.height i).L (V'.height (e i)).L, Stretches ψ (c i) ∧
    ∀ X : Ω.Sub Unit, V.field X → ψ ((V.height i).emb X) = (V'.height (e i)).emb (f.emb X) := by
  have v := V.isVar i; have v' := V'.isVar (e i)
  have r ⦃μ : Type⦄ [Finite μ] (X : (V.height i).L.Sub μ) : (V.height i).emb.range X := v.surjective X
  obtain ⟨ψ, h⟩ : ∃ ψ : SitedFieldEmbedding (V.height i).L (V'.height (e i)).L, ∀ X : Ω.Sub Unit, V.field X → ψ ((V.height i).emb X) = (V'.height (e i)).emb (f.emb X) :=
    ⟨((V'.height (e i)).emb.comp f.emb fun _ _ _ => f.field).after ((V.height i).emb.symm.after (.id _) fun _ _ _ => r _) fun _ _ X => PartialFieldEmb.symm_mem _ (r X),
      fun X x => congrArg (fun X => (V'.height (e i)).emb (f.emb X)) (PartialFieldEmb.symm_apply_apply _ x)⟩
  have out {Y : (V.height i).L.Sub Unit} (y : Degrees.Bdl Y) : ∃ X, (V.height i).emb X = Y ∧ V.field X ∧ (V.var i).Subbundle₃ X := by
    obtain ⟨X, x, rfl⟩ := r Y; exact ⟨X, rfl, x, (v.bdl_iff x).1 y⟩
  refine ⟨ψ, ⟨f.pos i, fun y => ?_, fun y => ?_, fun w y => ?_, fun M => ?_⟩, h⟩
  · obtain ⟨X, rfl, x, b⟩ := out y; rwa [h X x, v'.bdl_iff (f.field x), f.var_finiteHeight_emb_iff i x]
  · obtain ⟨X, rfl, x, b⟩ := out y; rw [h X x, v'.ht_eq (f.field x), v.ht_eq x]; exact f.ht_eq i x
  · obtain ⟨X, rfl, x, b⟩ := out y; rw [h X x, v'.h0_eq ((f.var_finiteHeight_emb_iff i x).2 b), v.h0_eq b, f.h0 i w x]
  obtain ⟨α, a⟩ := exists_profile_mass (G := (V.curve i).G) (abs_nonneg M)
  have m := V.frame_mem i (α.mass + 1)
  exact ⟨_, bundle_emb_cell m α, by simp [(V.height i).emb.rk_eq (V.finiteHeight_kernel m α).1, Frame.rk_K, Frame.unit_pos], h0_cell m α (a ▸ le_abs_self M)⟩

theorem Product.Hom.even (f : V.Hom V' e c) {D t η} (x : X.Over V.const V.field) (h : (V.height i).Even X D t η) :
    (V'.height (e i)).Even (f.sys X) (c i * D) (c i * t) η := by
  obtain ⟨ψ, s, p⟩ := f.exists_stretches i
  refine ((V'.height (e i)).even_sys (f.const x.source) (f.field x.kernel)).2 ?_
  rw [← p _ (V.const_le x.source), ← p _ x.kernel]; exact s.isEven ((V.height i).neutral x.source).1 h

namespace Invariance

theorem stable_of_slopes {μ w} (x : (sys N A).Over V.const V.field) (s : IsSubbundlePair ((V.height i).emb A) ((V.height i).emb N))
    (z : h0 ⊥ ((V.height i).emb A) μ ≤ 0) (p : 0 < μ) (e : μ * rk N = w * exc N A)
    (t : h0 ((V.height i).emb A) ((V.height i).emb N) (-(w - μ)) ≤ ε * (μ * rk N)) : Stable (V.fieldOn {i}ᶜ) (sys N A) ε := fun S c => by
  obtain ⟨_, _, T, c, d, n, a, q⟩ := (sys N A).exists_off c
  refine ⟨_, _, T, c, d, n, a, q, fun Y Y' K o o' y y' k l => ?_⟩
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 q.symm
  obtain ⟨cn, fa, r⟩ := Sys.over_sys.1 x
  have fn := V.const_le cn; have F := V.fieldOn_le {i}ᶜ
  have ne {X : Ω.Sub Unit} (x : V.fieldOn {i}ᶜ X) : Neutral ((V.height i).emb X) := by
    rw [neutral_iff, (V.isVar i).bdl_iff (F x), (V.isVar i).ht_eq (F x)]; exact (V.var i).const_iff.1 x
  generalize V.height i = h at *
  have gn := V.field.perm_mem g fn; have ga := V.field.perm_mem g fa
  have := excess_le_of_slopes ((neutral_perm g).2 (h.neutral cn)) ⟨(subbundle_perm_iff g).2 s.1, (subbundle_perm_iff g).2 s.2, (perm g).mono s.3⟩ (μ := μ)
    (by simpa using (h0_perm g (isSubbundlePair_bot s.1) μ).trans_le z) (ne y) (ne y') (ne k)
    (by rw [← h.emb.map_perm g fn, ← h.emb.map_inf gn (F y)]; exact h.emb.mono (F k) (Class.inf _ gn (F y)) l)
    (h.emb.map_perm g fa ▸ h.on ga a) (h.emb.map_perm g fn ▸ h.on gn n) (h.on (F y) o) (h.on (F y') o') (w - μ)
  have _ := exc_nonneg Y Y'; have r' := r.trans_le (excess_le_rk₂ ..)
  grw [h0_perm g s, ← h.emb.map_perm g fa, ← h.emb.map_sup ga (F y'), h.emb.exc_apply_apply (F k) (F y'), h.emb.exc_apply_apply (F y) (F y'),
    h.emb.exc_apply_apply (F k) (Class.sup _ ga (F y')), t] at this
  rw [(perm g).rk_eq, (perm g).excess_hom_eq]
  rw [sub_add_cancel, eq_div_of_mul_eq r.ne' e.symm] at this
  field_simp at this ⊢; linarith

theorem rank_cell {α : Profile _} (l : α.mass ≤ T.width) : exc (T.K 0) (T.K (α.about (V.pt i))) = T.unit * α.mass := by
  rw [excess_of_ge₂ (T.K_le _), T.rk_K_of_le (by simpa using α.mass_nonneg.trans l), T.rk_K_of_le (by simpa)]; simp; ring

theorem eventually_few_cell_mul (m : T ∈ V.frames i) (w : 0 < T.width) (y : V.Fixed Y) (o : Y.Over V.const (V.fieldOn {i})) (p : 0 < ε) :
    ∀ᶠ α : Profile _ in thin _, HasSmallMeanMultiplicity V.const (V.cell i T α * Y) ((T.width + (V.var i).degree Y) / α.mass) ε := by
  have := (V.curve i).rich
  obtain ⟨N, A, S, -, d, n, a, rfl⟩ := Y.exists_off T.countable
  replace n : On T.sitesᶜ N := by sites
  replace a : On T.sitesᶜ A := by sites
  obtain ⟨c, -, r, b⟩ := V.fixed_sys.1 y
  have m' := V.frames_subset i m; have dom := V.dom_iff.2 ⟨b.1, Class.inf _ n a⟩; have u := T.unit_pos
  filter_upwards [((V.var i).tendsto_jets_Γ m' dom).eventually_le_const (mul_pos p r), thin_mass_pos, tendsto_mass_thin.eventually_le_const w] with α j pos le
  rw [Product.cell, sys_mul (T.on_K _) (T.on_K _) n a, few_sys_iff_exists_excess_le, excess_inf_sup_of_on_compl₂ (T.on_K _) (T.on_K _) n a, rank_cell le]
  have l : (V.var i).Γ T (N ⊓ A) ≤ T.K 0 ⊓ N := ((V.var i).Γ_mono T inf_le_left).trans (by
    rw [(V.var i).Γ_const m' (V.const_le_var i c) n]; simp)
  refine ⟨_, by simpa using V.fieldOn_Γ m (Class.inf _ (V.const_le_fieldOn _ c) (Sys.over_sys.1 o).2.1) dom.2, l, ?_, ?_⟩
  · grw [excess_of_ge₂ l, (V.var i).rk_Γ m' dom, sub_le_comm.1 ((V.var i).le_ht ((V.finiteHeight_iff₂.1 b).2 i) T.width) |>.ge, Curve.Var.degree_sys,
      Indep.rk_inf (by sites [T.on_K 0]), T.rk_K_of_le (by simpa using w.le)]
    field_simp; simp [excess_eq_rank_sub_rank_inf₂]; linarith
  · rw [Frame.jets, div_div, div_le_iff₀ (by positivity)] at j
    exact ((excess_mono₃ le_rfl (by simp [Frame.mark, inf_assoc]; exact le_sup_of_le_right (inf_le_of_right_le inf_le_left))).trans j).trans_eq (by ring)

variable (V) in
structure Sharp (i : ι) (E : Sys Ω) (w m ε : ℝ) : Prop where
  «over» : E.Over V.const (V.fieldOn {i})
  size : E.size / E.rank = m
  even : (V.height i).Even E w (w * ε) ε
  stable : Stable (V.fieldOn {i}ᶜ) E ε
  existsSmallMeanMultiplicity : ∃ (Y : Sys Ω) (t : ℝ), 0 < t ∧ Y.Over V.const (V.fieldOn {i}) ∧ (V.height i).Even Y (w * t) (w * ε) ε ∧ HasSmallMeanMultiplicity V.const (E * Y) ((1 + ε) * (t * m)) ε

theorem sharp_cell [Fintype ι] (f : V.Hom V' e c) (m : T ∈ V.frames i) (w : 0 < T.width) (p : 0 < ε) :
    ∀ᶠ α : Profile _ in thin _, Sharp V' (e i) (f.sys (V.cell i T α)) (c i * T.width) (T.width / α.mass) ε := by
  obtain ⟨Y, -, y, -⟩ := V.exists_box (a := fun _ => T.width * (2 / ε)) (ε := min (min (T.width * ε) ε) T.width) ∅ ∅ (fun _ => by positivity) (by positivity)
  have y := y i; have c0 := f.pos i; have u := T.unit_pos
  have up {X : Sys Ω} (x : X.Over V.const (V.fieldOn {i})) := x.mono le_rfl (V.fieldOn_le _)
  filter_upwards [Product.eventually_even_cell m w (lt_min (mul_pos w p) p), Product.eventually_ht_cell m w (half_pos (mul_pos w p)),
    eventually_few_cell_mul m w y.fixed y.over p, thin_mass_pos, tendsto_mass_thin.eventually_le_const w,
    tendsto_mass_thin.eventually_le_const (half_pos (mul_pos w p))] with α ⟨o, ev⟩ top few pos le le'
  have r : rk (T.K 0) = T.unit * T.width := by simp [Frame.rk_K, w.le]
  refine ⟨by simpa using f.overOn o, ?_, mul_assoc (c i) .. ▸ f.even (up o) (ev.mono inf_le_left inf_le_right), ?_, f.sys (Y i), 2 / ε, by positivity,
    by simpa using f.overOn y.over, by simp only [mul_assoc]; exact f.even (up y.over) (y.even.mono (by simp) (by simp)), ?_⟩
  · rw [f.size_sys (up o), f.rank_sys (up o), Product.cell, Sys.size_sys, Sys.rank_sys, rank_cell le, r]; field_simp
  · obtain ⟨ψ, s, h⟩ := f.exists_stretches i
    obtain ⟨n, a, -⟩ := Sys.over_sys.1 (up o)
    have o := f.over_sys (up o); have v := V.isVar i; have n' := V.const_le n
    have q : IsSubbundlePair _ _ := ⟨bundle_emb_cell m α, ((V.height i).neutral n).1, (V.height i).emb.mono a n' (T.K_le _)⟩
    rw [Product.cell, f.sys_sys n' a] at o ⊢
    refine stable_of_slopes (μ := c i * α.mass) (w := c i * T.width) o (h _ a ▸ h _ n' ▸ s.subquotient_map₂ q) ?_ (by positivity) ?_ ?_
    · grw [← h _ a, s.h0_eq _ q.1, h0_cell m α le_rfl, mul_zero]
    · rw [f.emb.rk_eq n', f.emb.exc_apply_apply n' a, rank_cell le, r]; ring
    rw [← h _ a, ← h _ n', ← mul_sub, ← mul_neg, f.emb.rk_eq n', r, mul_assoc, mul_left_comm]
    grw [s.h0_le q]; gcongr
    refine h0_le q fun B b l l' => ?_
    obtain ⟨B, x, rfl⟩ := v.surjective B
    rw [(V.height i).emb.le_iff ‹_› ‹_›] at l l'
    rw [v.ht_eq a, v.ht_eq x, (V.height i).emb.rk_eq a, (V.height i).emb.rk_eq x]
    have := rank_cell (V := V) le; rw [excess_of_ge₂ (T.K_le _)] at this
    nlinarith [top B ((v.bdl_iff x).1 b) l l', rk_mono l', mul_pos u pos]
  · rw [← f.sys_mul (up o) (up y.over)]
    refine HasSmallMeanMultiplicity.map ?_ f.emb V.const_le (fun _ => f.const) (up (o.mul y.over))
    obtain ⟨X, z, N, A, e, C, J, h1, h2, h3, h4, h5, h6⟩ := few
    refine ⟨X, z, N, A, e, C, J, h1, h2, h3, h4, h5.trans (mul_le_mul_of_nonneg_right ?_ (exc_nonneg ..)), h6⟩
    have := (le_of_abs_le y.degree).trans inf_le_right
    field_simp at this ⊢; linarith

variable {s : Finset ι} {E : ι → Sys Ω} {w m : ι → ℝ}

theorem Sharp.prod (h : ∀ i ∈ s, Sharp V i (E i) (w i) (m i) ε) : (∏ i ∈ s, E i).Over V.const (V.fieldOn s) ∧
    (∏ i ∈ s, E i).size / (∏ i ∈ s, E i).rank = ∏ i ∈ s, m i ∧ Stable (V.fieldOn (↑s)ᶜ) (∏ i ∈ s, E i) (s.card * ε) := by
  classical
  refine ⟨.prod fun i k => (h i k).over.mono le_rfl (V.fieldOn_mono (by simpa)), ?_⟩
  induction s using Finset.induction with
  | empty => simpa using Stable.one
  | insert i s n ih =>
    obtain ⟨a, h⟩ := Finset.forall_mem_insert .. |>.1 h
    simp only [Finset.prod_insert n, Finset.card_insert_of_notMem n, Sys.size_mul, Sys.rank_mul, mul_div_mul_comm, a.size, (ih h).1, true_and]
    exact ((a.stable.mono (V.fieldOn_mono (by simp)) le_rfl).mul (ih h).2 (V.fieldOn_mono (by simp))
      (a.over.mono (V.const_le_fieldOn _) (V.fieldOn_mono (by simpa))) (.prod fun j k => (h j k).over.mono (V.const_le_fieldOn _) le_top)).mono le_rfl (by push_cast; linarith)

theorem HasSmallMeanMultiplicity.prod {k F : SubField Ω} (h : ∀ i, HasSmallMeanMultiplicity k (E i) (m i) ε) (o : ∀ i, (E i).Over k F) : HasSmallMeanMultiplicity k (∏ i ∈ s, E i) (∏ i ∈ s, m i) (s.card * ε) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasSmallMeanMultiplicity.one
  | insert i s n ih => simpa [n, add_mul, add_comm] using (h i).mul ih (o i) (.prod fun i _ => o i)

end Invariance
end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓥 : Products Ω ι}

theorem Invariance.isPad_of_sharp {E : ∀ n, ι → Sys (Ω n)} {a : ι → ℝ} {m : I → ι → ℝ} {κ δ : I → ℝ} (p : ∀ i, 0 < a i) (k : ∀ n, 0 < κ n)
    (h : ∀ n i, Sharp (𝓥.term n) i (E n i) (a i * 𝓥.unit n) (m n i) (δ n)) (e : ∀ n, ∏ i, m n i = (∏ i, a i) * κ n) (d : Tendsto δ 𝓥.𝒰 (𝓝 0)) :
    𝓥.out.IsPad (fun n => ∏ i, E n i) κ a := by
  have small ε (z : 0 < ε) : ∀ᶠ n in 𝓥.𝒰, ∀ (Y : ι → Sys (Ω n)) (w : ι → ℝ), (∀ i, (Y i).Over (𝓥.term n).const ((𝓥.term n).fieldOn {i})) →
      (∀ i, ((𝓥.term n).height i).Even (Y i) (w i) (a i * 𝓥.unit n * δ n) (δ n)) → Height.IsBox (𝓥.term n).height Y w (ε * 𝓥.unit n) ε := by
    filter_upwards [d.eventually_le_const z, eventually_all.2 fun i => (d.const_mul (a i)).eventually_le_const (u := ε) (by simpa)] with n l l' Y w o h
    have u := 𝓥.unit_pos n
    exact ⟨fun i => (o i).mono le_rfl (Product.fieldOn_le ..), fun i => (h i).mono (by nlinarith [l' i]) l,
      fun ne => Product.even_of_const ((o _).mono le_rfl (Product.fieldOn_mono _ (by simpa using ne))) (by positivity) z.le⟩
  have box : 𝓥.out.Box (fun n => ∏ i, E n i) a := fun ε z => (small ε z).mono fun n s => ⟨_, s _ _ (fun i => (h n i).over) fun i => (h n i).even, rfl⟩
  have A : 0 < ∏ i, a i := Finset.prod_pos fun i _ => p i
  have full : 𝓥.out.hullIn (fun n => ∏ i, E n i) κ (∏ i, a i) = ∏ i, a i := by
    refine (Varieties.hullIn_le box.even.over k A.le).antisymm (le_of_tendsto_of_tendsto' (f := fun n => (1 - Fintype.card ι * δ n) * ∏ i, a i)
      (by simpa using ((d.const_mul (Fintype.card ι : ℝ)).const_sub 1).mul_const _) (Varieties.tendsto_hullIn box.even.over k A.le) fun n => ?_)
    obtain ⟨o, r, s⟩ := Sharp.prod (s := .univ) fun i _ => h n i
    exact (le_div_iff₀ (k n)).2 (by simpa [r, e, mul_assoc] using! (s.mono (Product.const_le_fieldOn ..) le_rfl).le_hull o)
  refine ⟨p, k, box, full, mul_one (fun n => ∏ i, E n i) ▸ Varieties.absorbed_of_mean box p k full .one fun Λ l ε z => ?_⟩
  filter_upwards [small ε z, (((d.const_add 1).pow (Fintype.card ι)).add ((d.const_mul (Fintype.card ι : ℝ)).const_mul Λ)).eventually_le_const
    (u := 1 + ε) (by simpa)] with n s le
  choose Y t pos o ev few using fun i => (h n i).existsSmallMeanMultiplicity
  have B : 0 < κ n * ∏ i, a i * t i := mul_pos (k n) (Finset.prod_pos fun i _ => mul_pos (p i) (pos i))
  refine ⟨Y, fun i => a i * t i, fun i => mul_pos (p i) (pos i), s _ _ o fun i => mul_right_comm (a i) _ (t i) ▸ ev i, ?_⟩
  rw [Pi.one_apply, mul_one, ← Finset.prod_mul_distrib]
  refine ((HasSmallMeanMultiplicity.prod few fun i => ((h n i).over.mul (o i)).top).hull_le (.prod fun i _ => ((h n i).over.mul (o i)).top) (by positivity)).trans ?_
  grw [← le]; simp [Finset.prod_mul_distrib, e]; linarith

end Maass
