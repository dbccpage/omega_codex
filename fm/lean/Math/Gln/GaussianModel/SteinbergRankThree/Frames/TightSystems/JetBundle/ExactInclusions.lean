import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.Hall
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Basic

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α β ψ : Profile G} {N A : Ω.Sub ι} {σ τ : ℝ}

theorem inf_le_jets (m : T ∈ v.frames) (f : S.Fits T E) (n : v.const N) (o : On T.sitesᶜ N) : N ⊓ T.space.pow ι ≤ v.jets T E N :=
  v.jets_const m f n o ▸ le_sup_right

theorem inf_jets_inf (m : T ∈ v.frames) (f : S.Fits T E) (n : v.const N) (o : On T.sitesᶜ N) (a : v.dom T A) :
    N ⊓ v.jets T E (N ⊓ A) = N ⊓ v.jets T E A := by
  have := v.inf_le_jets m f n o
  have := v.jets_le T E A
  rw [v.jets_inf m f (v.dom_const n o) a]
  order

theorem minimises_shade (m : T ∈ v.frames) (f : S.Fits T E) (z : E ≠ 0) (a : v.dom T A) (n : v.const N) (o : On T.sitesᶜ N) (l : A ≤ N) (τ) :
    IsEnergyMinimisingPair.IsExcessMinimiser₂ T.sites T.space (T.unit * E.area * τ) N (v.jets T E A) (N ⊓ v.shade E τ A) := by
  have e := f.isCell z
  have s := Class.inf _ o (v.on_shade e a.1 a.2 τ)
  refine ⟨T.on_space, inf_le_left, s, fun {Y} y oY => ?_⟩
  rw [v.excess_jets_eq_acts m f a s, v.excess_jets_eq_acts m f a oY, mul_assoc _ τ, mul_assoc _ τ, ← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (mul_pos T.unit_pos e.pos).le
  obtain t | t := lt_or_ge τ 1
  · rw [inf_eq_right.2 (v.shade_le_const e a.1 n l t)]
    linarith [v.shade_max e a.1 τ Y]
  · have := v.acts_le_add e a.1 a.1 N Y
    rw [excess_self₃, excess_of_ge₂ y] at this
    rw [v.shade_of_one_le e a.1 t, inf_top_eq]
    nlinarith [rk_mono y]

theorem minimises_jets_shade (m : T ∈ v.frames) (m' : T' ∈ v.frames) (f : S.Fits T E) (f' : S.Fits T' E') (z : E ≠ 0) (d : Disjoint T.sites T'.sites)
    (a : v.dom T A) (a' : On T'.sitesᶜ A) (n : v.const N) (o : On (T.sites ∪ T'.sites)ᶜ N) (l : A ≤ N) (t : τ ∈ Set.Icc 0 1) :
    IsEnergyMinimisingPair.IsExcessMinimiser₂ T.sites T.space (T.unit * E.area * τ) (N ⊓ T'.space.pow ι) (v.jets T' E' (v.jets T E A)) (N ⊓ v.jets T' E' (v.shade E τ A)) := by
  have e := f.isCell z
  have p := (mul_pos T.unit_pos e.pos).le
  have o' : On T'.sitesᶜ N := by sites
  have s : v.dom T' (v.shade E τ A) := ⟨v.field_shade e a.1 τ, v.on_shade e a.1 a' τ⟩
  rw [← v.inf_jets_inf m' f' n o' s]
  exact (v.minimises_shade m f z a n (by sites) l τ).jets m' f' T.countable d (v.const_space m) n o (v.dom_jets m f a d.symm a')
    (Class.inf _ (v.dom_const n o') s) (mul_nonneg p t.1) ((mul_le_of_le_one_right p t.2).trans (S.exc_K f v.pt ▸ excess_le_rk₂ ..))

theorem le_shade_of_forall_gt (e : S.IsCell E) (a : v.field A) (h : ∀ σ ∈ Set.Ioo τ 1, N ≤ v.shade E σ A) : N ≤ v.shade E τ A := by
  obtain t | t := lt_or_ge τ 1
  · exact ge_of_tendsto ((v.tendsto_shade e a τ).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)) (eventually_of_mem (Ioo_mem_nhdsGT t) h)
  · simp [v.shade_of_one_le e a t]

theorem shade_le_shade_of_le (e : S.IsCell E) (e' : S.IsCell E') (l : E ≤ E') (a : v.field A) (t : E'.area * σ ≤ E.area * τ) :
    v.shade E' σ A ≤ v.shade E τ A := by
  obtain ⟨T, m, f, a⟩ := (v.fresh_mem.and <| (v.fresh_fits e'.small).and (v.fresh_dom a)).exists
  refine v.le_shade_of_forall_gt e a.1 fun ρ r => ?_
  simpa using (v.minimises_shade m f e'.ne_zero a (Class.top _) (Class.top _) le_top σ).mono
    (v.minimises_shade m (f.mono l) e.ne_zero a (Class.top _) (Class.top _) le_top ρ) le_rfl
    (inf_le_of_right_le (v.jets_of_le m f a l ▸ le_sup_left))
    (by linarith [mul_lt_mul_of_pos_left (t.trans_lt (mul_lt_mul_of_pos_left r.1 e.pos)) T.unit_pos])

theorem acts_shade_shade (e : S.IsCell E) (e' : S.IsCell E') (c : S.IsCell α) (i : Margin E α E') (a : v.field A)
    (s : σ < 1) (r : τ ∈ Set.Icc 0 1) (t : E'.area * σ < E.area * τ) : v.acts α (v.shade E' σ A) (v.shade E τ A) = 0 := by
  obtain ⟨T, m, f, f', a⟩ := (v.fresh_mem.and <| (v.fresh_fits e.small).and <| (v.fresh_fits e'.small).and (v.fresh_dom a)).exists
  obtain ⟨T', m', g, d, o⟩ := (v.fresh_mem.and <| (v.fresh_fits c.small).and <| (v.fresh_disjoint T.countable).and (v.fresh_off A)).exists
  have n : v.const (T'.space.pow ι) := Class.pow _ (v.const_space m')
  have n' : v.dom T (T'.space.pow ι) := v.dom_const n (Class.pow _ (On.compl T'.on_space d.symm))
  have j := (v.vanishes_jets m f' f i a).le_jets m' g (v.dom_jets m f a d o).2
  have k := v.jets_mono m f' (Class.inf _ a n') a inf_le_left
  have h := (v.minimises_shade m f' e'.ne_zero (Class.inf _ a n') n n'.2 inf_le_right σ).mono
    (v.minimises_jets_shade m m' f g e.ne_zero d.symm a o (Class.top _) (Class.top _) le_top r) (by simp) (by grw [← j, k]; order)
    (by linarith [mul_lt_mul_of_pos_left t T.unit_pos])
  rw [v.shade_inf_pow e' a.1 (v.const_space m') (Frame.off_indep_space o) s] at h
  rw [v.acts_eq m' g ⟨v.field_shade e a.1 τ, v.on_shade e a.1 o τ⟩ (v.on_shade e' a.1 o σ), excess_eq_zero₂.2 (by simpa using h), zero_div]

theorem jets_shade_le (m : T ∈ v.frames) (f : S.Fits T E') (g : S.Fits T α) (c : S.IsCell α.star) (e : S.IsCell E) (i : Margin α E E')
    (a : v.dom T A) (n : v.const N) (o : On T.sitesᶜ N) (l : A ≤ N) (s : σ ∈ Set.Icc 0 1) (t : α.area * σ ≤ E.area * τ) :
    N ⊓ v.jets T E' (v.shade α.star σ A) ≤ v.shade E τ (N ⊓ T.space.pow ι ⊓ (A ⊔ (T.K v.pt α).pow ι)) := by
  obtain ⟨T', m', f', g', c', d, a', o'⟩ := (v.fresh_mem.and <| (v.fresh_fits e.small).and <| (v.fresh_fits g.small).and <|
    (v.fresh_fits c.small).and <| (v.fresh_disjoint T.countable).and <| (v.fresh_dom a.1).and (v.fresh_off N)).exists
  have q : v.const (N ⊓ T.space.pow ι) := Class.inf _ n (Class.pow _ (v.const_space m))
  have q' : v.dom T' (N ⊓ T.space.pow ι) := v.dom_const q (by sites [T.on_space])
  have b : v.dom T' (A ⊔ (T.K v.pt α).pow ι) := Class.sup _ a' (Class.pow _ (v.dom_K m d α))
  refine v.le_shade_of_forall_gt e (Class.inf _ q' b).1 fun ρ r => le_trans ?_ (inf_le_right (a := N ⊓ T.space.pow ι))
  refine (v.minimises_jets_shade m' m c' f c.ne_zero d a' a.2 n (by sites) l s).mono
    (v.minimises_shade m' f' e.ne_zero (Class.inf _ q' b) q q'.2 inf_le_left ρ) le_rfl ?_ ?_
  · have j := v.jets_jets_le m' m a' a.2 (α := α.star) ⟨⟨f', c', by simpa⟩, ⟨f, g.star c.small, by simpa⟩, by simpa, d.symm⟩
    have k := v.inf_le_jets m' f' q q'.2
    simp only [Divisor.star_star] at j
    grw [v.jets_inf m' f' q' b, ← j, ← k]
    order
  · rw [α.area_star]
    linarith [mul_lt_mul_of_pos_left (t.trans_lt (mul_lt_mul_of_pos_left r.1 e.pos)) T'.unit_pos]

end SteinbergRankThree.Surface.Var
