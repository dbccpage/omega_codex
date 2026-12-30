import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SkodaComplex

noncomputable section

namespace SteinbergForms.Variety.Like

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function SteinbergForms.Frame Scalar

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' V E I : Type} [MulAction G P] [MulAction G P'] [Fintype E]
  {S : Variety Ω G P} {S' : Variety Ω' G P'} {T : V → Frame Ω G P} {T' : V → Frame Ω' G P'} {t u : Width} {η c : ℝ} {F : Twigs G V E I}

theorem load_scale (F : Forest G V E) (p : t.Pos) (v) : { F with cell := (t • F.cell ·) }.load v = t * F.load v := by
  simp only [Forest.load, Cell.peak_scale p, mul_sum]

theorem le_scale (p : t.Pos) {a b : Width} (l : a ≤ c • b) : t * a ≤ c • (t * b) := mul_smul_comm c t b ▸ mul_le_mul_of_nonneg_left l p.le

omit [Complete Ω] [Complete Ω'] [Fintype E] in
theorem unit_scale [Fintype V] (d : Pairwise fun u v => Disjoint (T u).sites (T v).sites) (d' : Pairwise fun u v => Disjoint (T' u).sites (T' v).sites)
    (p : t.Pos) (w : ∀ v, (T v).width = t * (T' v).width) (c) : c * (F.withCells (t • F.cell ·)).unit T (t * u) = c * F.unit T' u / rk (joint T') * rk (joint T) := by
  simp only [Twigs.unit, Frame.rk_joint d, Frame.rk_joint d', w, G.vol_mul, Cell.area_scale p, mul_div_mul_left _ _ (G.vol_pos p).ne']
  have a := prod_pos (s := univ) fun v _ => (T' v).unit_pos; have b := prod_pos (s := univ) fun v _ => G.vol_pos (T' v).width_pos
  simp only [prod_mul_distrib]; field_simp

variable (h : S'.Like S)
include h

theorem small {ψ} (s : S'.Small ψ) (t : Width) : S.Small (t • ψ) := s.imp fun _ => .imp fun _ =>
  .imp (fun k u m => h.nhd_eq ▸ k u (Cell.supp_scale_subset t ψ m)) fun k u m => h.nhd_eq ▸ k u (Cell.supp_scale_subset t ψ m)

theorem wide {F : Forest G V E} (k : F.Wide S'.toFrames T') (p : t.Pos) (f : S.IsFamily T) (w : ∀ v, (T v).width = t * (T' v).width) :
    { F with cell := (t • F.cell ·) }.Wide S.toFrames T :=
  ⟨f, fun e => h.small (k.small e) t, fun v => by rw [load_scale F p, w, p.smul_mul_le, ← h.bound_eq]; exact k.wide v⟩

theorem fits (k : F.Fits S'.toFrames T' η u) (p : t.Pos) (f : S.IsFamily T) (w : ∀ v, (T v).width = t * (T' v).width) :
    (F.withCells (t • F.cell ·)).Fits S.toFrames T η (t * u) :=
  ⟨h.wide k.1 p f w, fun v => w v ▸ mul_le_mul_of_nonneg_left (k.width_le v) p.le, fun m => (Cell.supp_scale_subset ..).trans (h.nhd_eq ▸ k.supp m),
    fun m => by simpa only [w, Cell.peak_scale p] using (k.peak_le m).imp (le_scale p) (le_scale p)⟩

theorem slides (s : S.Slides) : S'.Slides where
  distrib {V E _ _ _ _ _ _ F T c c'} w a b := by
    obtain ⟨J, M, -⟩ := h.exists_mirror w.1
    have par {c} (l : c ≤ F.cell) : M.Parallel (fun j => { F with cell := (M.scale j • F.cell ·) }.monomial (M.frame j) (M.scale j • c ·)) (F.monomial T c) :=
      M.inf (M.finsetInf fun _ _ => M.space _) <| M.finsetInf fun e _ =>
        have := smul_le_smul_of_nonneg_left (Cell.peak_mono (l e)) S'.bound_pos.le
        M.D (F.edge_source_ne_target e) (this.trans (w.peak_le e).1) (this.trans (w.peak_le e).2)
    exact M.le (fun j => s.distrib (h.wide w (M.pos j) (M.isFamily j) (M.width j)) (fun x e => Cell.scale_mono _ (a x e)) fun x e => Cell.scale_mono _ (b x e))
      (inf_le_of_left_le (Finset.sup_le fun _ _ => inf_le_of_left_le (Lin.Sub.pow_unit _).ge))
      (M.inf (M.finsetSup fun x _ => par (a x)) (M.finsetSup fun x _ => par (b x)))
      (M.finsetSup fun x _ => by simpa only [Pi.sup_apply, Cell.scale_sup] using! par (sup_le (a x.1) (b x.2)))
  slide {T α φ ψ} f a b w v m := by
    obtain ⟨J, M, -⟩ := h.exists_mirror f
    have le {a b : Width} (l : a ≤ b) := smul_le_smul_of_nonneg_left l S'.bound_pos.le
    refine M.le (fun j => s.slide (M.isFamily j) (h.small a _) (h.small b _) (fun i => ?_) (fun i n => h.bound_eq ▸ M.smul_peak_le j i (v i n))
      (m.scale (M.scale j))) (by simp [joint, Fin.forall_fin_succ, inf_le_of_left_le]) (M.inf (M.D (by decide) (v 0 (by decide)) (v 2 (by decide))) (M.space 1))
      (M.sup (M.D (by decide) (w 0) ((le (le_add_of_nonneg_right φ.peak_nonneg)).trans (w 1)))
        (M.D (by decide) ((le (le_add_of_nonneg_left α.peak_nonneg)).trans (w 1)) (w 2)))
    rw [M.width, ← h.bound_eq]; convert (M.pos j).smul_mul_le.2 (w i) using 2; fin_cases i <;> simp [Cell.peak_scale (M.pos j), mul_add]
  mul_le {T α β ψ A C} f a b c w l m := by
    obtain ⟨J, M, -⟩ := h.exists_mirror f
    have le {a b : Width} (l : a ≤ b) := smul_le_smul_of_nonneg_left l S'.bound_pos.le
    have par {B} (l : B ≤ C) := M.D (i := 0) (k := 2) (by decide) ((le (le_add_of_nonneg_of_le α.peak_nonneg (Cell.peak_mono l))).trans (w 0))
      ((le (le_add_of_nonneg_of_le β.peak_nonneg (Cell.peak_mono l))).trans (w 2))
    refine M.le (fun j => s.mul_le (ψ := M.scale j • ψ) (M.isFamily j) (h.small a (M.scale j)) (h.small b (M.scale j)) (h.small c (M.scale j)) (fun i => ?_)
      (Cell.scale_mono _ l) ?_) (by simp [joint, Fin.forall_fin_succ, inf_le_of_left_le, inf_le_of_right_le])
      (M.inf (par l) (M.D (by decide) ((le le_sup_right).trans (w 1)) ((le le_sup_right).trans (w 3))))
      (M.sup (M.sup (M.D (by decide) ((le (le_add_of_nonneg_right C.peak_nonneg)).trans (w 0)) ((le le_sup_left).trans (w 1)))
        (M.D (by decide) ((le (le_add_of_nonneg_right C.peak_nonneg)).trans (w 2)) ((le le_sup_left).trans (w 3)))) (par le_rfl))
    · have e (a b : Width) : M.scale j * (a ⊔ b) = M.scale j * a ⊔ M.scale j * b := funext fun i => mul_max_of_nonneg _ _ (M.pos j i).le
      rw [M.width, ← h.bound_eq]; convert (M.pos j).smul_mul_le.2 (w i) using 2; fin_cases i <;> simp [Cell.peak_scale (M.pos j), mul_add, e]
    have onto (a : Width) : ∃ b, M.scale j * b = a := ⟨a / M.scale j, funext fun i => mul_div_cancel₀ _ (M.pos j i).ne'⟩
    intro u c v a w b
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, c, rfl⟩ := And.intro (onto a) (And.intro (onto b) (onto c))
    simpa only [← Cell.scale_sub (M.pos j), ← mul_add, Cell.mul_mem_scale (M.pos j)] using m u c v a w b

theorem torsionFree [IsAddTorsionFree Ω.M] : IsAddTorsionFree Ω'.M := ⟨fun n z x y e => by
  obtain ⟨J, M, -⟩ := h.exists_mirror (U := Empty.elim) ⟨nofun, nofun⟩
  have := M.le (X := fun _ => ker (.of (fun v (_ : Unit) => n • v ()) (by simp))) (X' := fun _ => ⊥) (by simp [SetLike.le_def, funext_iff, z, Unique.forall_iff])
    (by simp [joint]) (M.comap _ M.bot) M.bot (x := fun _ => x - y) (by simpa [Mat.app, funext_iff, smul_sub, sub_eq_zero] using e)
  simpa [funext_iff, sub_eq_zero] using this⟩

variable [IsRich Ω] [IsRich Ω']

theorem cohLe [IsAddTorsionFree Ω.M] [Fintype V] [Fintype I] [LinearOrder I] {ρ p} (f : F.Fits S'.toFrames T' η u)
    (k : ∀ (t : Width) T, t.Pos → (∀ v, (T v).width = t * (T' v).width) → letI F := F.withCells (t • F.cell ·)
      F.Fits S.toFrames T η (t * u) → F.CohLe T ρ p (c * F.unit T (t * u))) : F.CohLe T' ρ p (c * F.unit T' u) :=
  div_mul_cancel₀ (c * F.unit T' u) (rk_joint_pos f.sites).ne' ▸ .of_like h f.1.1 f.1.peak_le fun t T p d w =>
    unit_scale d.sites f.sites p w c ▸ k t T p w (h.fits f p d w)

theorem skoda [IsAddTorsionFree Ω.M] (s : S.Slides) (k : S.Skoda) : S'.Skoda := fun O o => (k _ (inter_mem o S.nhd_mem)).imp fun X ⟨l, k⟩ => by
  rw [Set.subset_inter_iff] at l
  refine ⟨l.1, fun I _ _ n ε e => (k I n ε e).mono fun m k => ?_⟩
  filter_upwards [k, X.eventually_steps m n] with W k st
  filter_upwards [k, st] with η k st V E _ _ F D T' τ a b cV f d le hi j lt
  have ab (j) : (![b, a] j).getD 0 ≤ b.getD a := by fin_cases j; exacts [by cases b <;> simp, le]
  rw [← div_mul_cancel₀ (ε * _) (rk_joint_pos f.sites).ne']
  refine .of_like h f.1 d le (fun j => st (h.slides s) (h.nhd_eq ▸ l.2) f d _ (ab j)) fun t T p fam w => ?_
  have f' := mul_smul_comm (n : ℝ) t τ ▸ h.fits f p fam w
  have d' : D.Fits S.toFrames (F.withCells (t • F.cell ·)) T W (t * τ) (b.getD a) := ⟨p.mul d.pos, d.ne, fun o => (d.root o).imp_right fun l => by
    rwa [load_scale F.toForest p, ← mul_smul_comm, ← mul_add, w, p.smul_mul_le, ← h.bound_eq], fun m => (Cell.supp_scale_subset ..).trans (d.supp m), d.pair,
    fun m => by rw [← mul_smul_comm, w, p.smul_mul_le, ← h.bound_eq]; exact d.wide m⟩
  rw [Cell.scale_scale p, Cell.scale_scale p, ← unit_scale fam.sites f.sites p w]
  exact ⟨d', fun j => st s l.2 f' d' _ (ab j), k V E _ D T _ a b cV f' d' le hi j lt⟩

theorem scalars (s : S.Scalars) : S'.Scalars := have := s.torsionFree; {
  toSlides := h.slides s.toSlides
  torsionFree := h.torsionFree
  regular n ε e := (s.regular n ε e).mono fun η k V E I _ _ _ _ F T u a b f => h.cohLe f fun _ _ _ _ => k _ _ _ _ _ _ a b
  positive n v z ε e := (s.positive n v z ε e).mono fun η k V E I _ _ _ _ _ F T' u o b δ cV f star all one l d narrow thick sum => h.cohLe f fun t T p w f => by
    have e (i) : (F.withCells (t • F.cell ·)).width T i = t * F.width T' i := by simp [Twigs.width, w, mul_sum]
    simpa only [Cell.area_scale p, G.vol_mul, mul_div_mul_left _ _ (G.vol_pos p).ne'] using
      k _ _ _ _ _ _ o b δ cV f (by simpa [Cell.supp_scale p, h.nhd_eq] using star) all one l d (fun i m => e i ▸ le_scale p (narrow i m))
        (by simpa only [Cell.peak_scale p, ← mul_sum, mul_smul_comm, h.bound_eq] using le_scale p thick) (by
          simp only [e, w, ← mul_sum, ← mul_smul_comm, ← mul_add]; exact sum.imp (mul_le_mul_of_nonneg_left · p.le) (mul_le_mul_of_nonneg_left · p.le))
  negative n c l := (s.negative n c (h.bound_eq ▸ l)).imp fun C k ε e => (k ε e).mono fun m k => k.mono fun η k V E _ _ F T' u o cV f top star fan j =>
    h.cohLe f fun t T p w f => k _ _ _ _ _ o cV f top star (fun i => (fan i).imp fun e => .imp_right (.imp_right fun r => by rw [w, r, mul_smul_comm])) j
  skoda := h.skoda s.toSlides s.skoda }

end SteinbergForms.Variety.Like
