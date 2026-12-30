import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Embeddings.LargerGroupEmbedding
import Gln.GaussianModel.SteinbergForms.Definite.ClassCount.RankBound
import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.BundleCombinations
import Gln.GaussianModel.SteinbergForms.Descent.Classes.Representation

noncomputable section
namespace SteinbergForms.Definite.Wang.FrameExtension
open GaussianFoundations GaussianFoundations.Galois Maass Filter MeasureTheory SteinbergForms.Variety Ground Cyc Minors

variable {Ω N : Lin} [Tensor Ω] [Complete Ω] [Tensor N] [Complete N] [IsRich N] {H G : DimGroup} {P Q J ι : Type} [MulAction H P] [MulAction G Q] [Fintype ι]
  [Fintype J] {S : SteinbergForms.Variety Ω H P} (f : OpenHom H G) {F : S.Ground} {V : SteinbergForms.Variety N G Q} {j : PartialFieldEmb F.const N} {v : ℝ} {e : H → ℝ}

def translates (t : J → G) (e : H → ℝ) (g : G) : ℝ := ∑ i, Function.extend f e 0 (g * t i)

theorem integrable_extend (int : Integrable e) : Integrable (Function.extend f e 0) := by
  have k := f.isOpenEmbedding.measurableEmbedding
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := .range f) ?_ fun _ n => Function.extend_apply' _ _ _ n
  rw [IntegrableOn, ← k.map_comap, f.comap_volume, k.integrable_map_iff]
  exact int.congr (.of_forall fun _ => (k.injective.extend_apply ..).symm)

theorem integrable_translates (int : Integrable e) (t : J → G) : Integrable (translates f t e) :=
  integrable_finsetSum _ fun _ _ => (integrable_extend f int).comp_mul_right _

theorem integral_extend (χ : G → ℝ) (t) : ∫ g, Function.extend f e 0 (g * t) * χ g = ∫ u, e u * χ (f u * t⁻¹) := by
  have k := f.isOpenEmbedding.measurableEmbedding
  rw [← integral_mul_right_eq_self _ t⁻¹]; simp only [inv_mul_cancel_right]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := .range f) fun g n => mul_eq_zero_of_left (Function.extend_apply' (f := f) e 0 g n) _, ← k.map_comap,
    f.comap_volume, k.integral_map]
  exact integral_congr_ae (.of_forall fun _ => congrArg (· * _) (k.injective.extend_apply ..))

def tuple (T : Tuple N G Q ι) : Tuple N H (f.Points Q) ι := ⟨fun i => f.frame (T.frame i), T.disjoint⟩

variable {f}

theorem isBundle_push {n} {T : Tuple N G Q ι} {ψ X} (b : (Sheaf.mk (tuple f T) ψ X).IsBundle (f.variety V n).ground v) :
    (Sheaf.mk T (f.push <| ψ ·) X).IsBundle V.ground v := by
  classical
  have mem {T} : f.frame T ∈ (f.variety V n).frames ↔ T ∈ V.frames := f.frame_injective.mem_set_image
  have fits {T ψ} (h : (f.variety V n).Fits (f.frame T) ψ) := (f.fits_iff n (mem.1 h.mem)).1 h
  have within {T : Tuple N G Q ι} (h : (tuple f T).Within (f.variety V n).ground v) : T.Within V.ground v := ⟨fun i => mem.1 (h.mem i), h.width⟩
  have lift {M : Tuple _ _ _ ι} (h : M.Within (f.variety V n).ground v) : ∃ T, tuple f T = M := by
    choose T _ e using h.mem
    obtain ⟨_, d⟩ := M; obtain rfl := funext e; exact ⟨⟨T, d⟩, rfl⟩
  have null (M) : (Sheaf.mk T (f.push <| ψ ·) X).null M id 1 = (Sheaf.mk (tuple f T) ψ X).null (tuple f M) id 1 := by
    simp only [Sheaf.null_id, ← f.frame_D]; rfl
  have pull {T ψ} (h : V.Fits T ψ) : f.push (f.pull ψ) = ψ ∧ (f.variety V n).Fits (f.frame T) (f.pull ψ) :=
    have e := f.push_pull (ψ := ψ) fun _ _ m => n (h.small (Cell.mem_supp m)); ⟨e, (f.fits_iff n h.mem).2 (e.symm ▸ h)⟩
  refine ⟨within b.within, fun i => fits (b.fits i), trivial, fun ε p cells => ?_, fun i a => by rw [f.peak_push]; exact b.spare i a⟩
  obtain ⟨s⟩ := b.split ε p (cells.image f.pull)
  obtain ⟨_, _, C, C', φ, p, U, apart, lies, w, fit, const, pos, le, onto, into, fixes, x, y⟩ := s
  obtain ⟨M, rfl⟩ := lift w.1; obtain ⟨M', rfl⟩ := lift w.2
  exact ⟨M, M', C, C', φ, p, U, ⟨apart.1, apart.2⟩, lies, w.imp within within, fun i => (fit i).imp fits fits, const, pos, le, onto, null M' ▸ into, null M ▸ fixes,
    fun i z _ m a b => (pull a).1 ▸ x i (f.pt.symm z) _ (Finset.mem_image_of_mem _ m) (pull a).2 (pull b).2,
    fun i z _ m a b => (pull a).1 ▸ y i (f.pt.symm z) _ (Finset.mem_image_of_mem _ m) (pull a).2 (pull b).2⟩

variable (V) in
abbrev itself : V.ground.Over (.refl _) := ⟨N, Q, V, V.ground, .id N, .refl _, .refl V, le_antisymm (fun _ _ X _ => ⟨X, trivial, rfl⟩) le_top, fun _ => rfl⟩

variable [IsRich Ω] [S.Smooth]

namespace Into
variable (g : Into f F V j) {y z : Cyc N F}

@[simps] def cyc (y : Cyc N F) : Cyc N V.ground := ⟨g.frame y.frame, f.push y.cell, y.rel, g.mem y.mem⟩

variable [V.Smooth]

theorem isBundle (b : y.IsBundle j v) : (g.cyc y).IsBundle (.refl _) (size H Unit v) :=
  ⟨itself V, isBundle_push (f := f) (n := g.small) (T := ⟨fun _ => g.frame y.frame, _⟩) (ψ := fun _ => y.cell) (b.sheaf
    ⟨N, _, _, _, .id N, g.hom, g.hom.like_of_smooth g.bound_eq g.nhd_eq, (itself V).const_eq, fun _ => rfl⟩)⟩

theorem poly_eq {x : Cyc N F} {t} (a : x.IsBundle j v) (b : y.IsBundle j v) (c : z.IsBundle j v) (turn : g.frame x.frame = (g.frame y.frame).translate t)
    (cell : t • f.push x.cell = (f.push y.cell).about t) (rel : x.rel = y.rel) (R : F.Over j) (u) :
    poly R x z u = poly (itself V) (g.cyc y) (g.cyc z) (f u * t⁻¹) := by
  obtain ⟨U, n, p⟩ := b.exists_valid; obtain ⟨s, W, k, d, q⟩ := c.exists_apart n
  have st : x.frame.sites = y.frame.sites := by rw [← g.sites_eq x.mem, turn]; exact g.sites_eq y.mem
  have un : x.frame.unit = y.frame.unit := by rw [← g.unit_eq x.mem, turn]; exact g.unit_eq y.mem
  have o : x.Valid U := ⟨a.fits, st ▸ p.sites, rel ▸ p.on⟩
  have valid {y U} (b : Cyc.IsBundle j y v) (p : y.Valid U) : (g.cyc y).Valid U := ⟨(g.isBundle b).fits, (g.sites_eq y.mem).trans_subset p.sites, p.on⟩
  rw [← poly_move R s, ← poly_move (itself V) s, show (g.cyc z).move s = g.cyc (z.move s) from Cyc.ext (g.frame_move z.mem s).symm rfl rfl]
  replace c := c.move s; generalize z.move s = z at c q
  refine Cyc.poly_ext F (width H v ⊔ width G (size H Unit v)) (n.union k) fun M l => ?_
  have w : Cyc.Wide F M _ _ := ⟨l.mem, fun a => le_of_max_le_left (l.le a), l.off⟩
  have := (g.isBundle b).number_eq (g := f u * t⁻¹) (g.isBundle c) (itself V) (valid b p) (valid c q) d (M := (g.frame M).translate t⁻¹)
    ⟨V.translate_mem (g.mem w.mem) _, fun a => by simpa [g.width_eq w.mem] using le_of_max_le_right (l.le a), by simpa [g.sites_eq w.mem] using w.off⟩
  rw [SteinbergForms.Frame.translate_width, g.width_eq w.mem] at this
  rw [← a.number_eq c R o q d w, ← this]
  have r := a.root w Set.subset_union_left; have r' := c.root w Set.subset_union_right
  have D := g.map_D w.mem x.mem (r.off.mono_left o.sites).symm r.fits o.fits
  have D' := g.map_D (F.translate_mem w.mem u⁻¹) z.mem (r'.off.mono_left q.sites).symm ⟨S.translate_mem r'.fits.mem _, r'.fits.small, r'.fits.wide⟩ q.fits
  rw [turn, SteinbergForms.Frame.D_translate_right, cell, ← inv_inv t, ← SteinbergForms.Frame.D_translate_left] at D
  simp [Cyc.number, Cyc.Term.pairing, Cyc.Term.null, Cyc.Term.top, Cyc.term, un, D, D', rel, g.map_space, g.unit_eq, g.frame_translate, Cyc.mem, w.mem, turn]

end Into

theorem Twisted.det_eq_zero {τ : J → Scaling H} {σ : ∀ i, F.Hom F (τ i)} {t : J → G} {r R} {c : Equiv.Perm (Fin (r + 1)) → ℝ}
    (h : Twisted f j (σ · |>.frame) t (translates f t e) (crossing c)) (acts : Count.Acts (R + 1) c) (int : Integrable e)
    (cell : ∀ i ψ, t i • f.push ((τ i).app ψ) = (f.push ψ).about (t i)) {y z : Fin (R + 1) → Cyc N F} (a : ∀ i k, ((y k).sym (σ i) (.id N)).IsBundle j v)
    (b : ∀ k, (y k).IsBundle j v) (d : ∀ k, (z k).IsBundle j v) : (∑ i, gram j e (fun k => (y k).sym (σ i) (.id N)) z).det = 0 := by
  obtain ⟨Q, _, V, g, _, h, turn⟩ := h
  have k := Cyc.agrees (j := .refl V.ground.const) (udiag (pure 0 : Ultrafilter ℕ) N)
  refine .trans (congrArg _ (Matrix.ext fun p q => ?_)) (acts.flatRankLe (F := V.ground) (i := .id N) (j := .refl _) ⟨Q, _, V, .refl _, ‹_›, rfl, rfl, h, fun _ => rfl⟩
    (integrable_translates f int t) (SteinbergRankThree.Descent.flatExt_udiag N (pure 0 : Ultrafilter ℕ)) _ _ _ (fun p => (g.isBundle (b p)).map k) fun q => (g.isBundle (d q)).map k)
  have b' := g.isBundle (b p); have d' := g.isBundle (d q)
  obtain ⟨O⟩ : Nonempty (F.Over j) := inferInstance
  simp only [Matrix.sum_apply, gram, Matrix.of_apply, b'.pair_map d' k, b'.pair_eq_integral d' (itself V), translates, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => by exact Lifting.Field.integrable_euler ((integrable_extend f int).comp_mul_right (t i)) (b'.box d' (itself V))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(a i p).pair_eq_integral (d q) O, integral_extend]
  simp only [g.poly_eq (a i p) (b p) (d q) (turn i _ (y p).mem).2 (cell ..) rfl]

end SteinbergForms.Definite.Wang.FrameExtension
