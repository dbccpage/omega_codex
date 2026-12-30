import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Pullback
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FormTransport
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.LimitTerms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.RingStructure
noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Cover Twigs
open Filling.Divisor (poles deg)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor K] [ValuedField K] {G : DimGroup} {P : Type} [MulAction G P]
  {S : Variety Ω G P} {v : S.Var} {B : SteinbergForms.Frame Ω G P} {ψ : Cell G} {κ : Width} {w : ℝ}

structure Covering (v : S.Var) (Y : Fibre n K) where
  {Γ Q : Type}
  [group : Group Γ]
  [action : MulAction G Q]
  {T : Y.Toric Γ}
  {V : Variety K G Q}
  [generating : V.Generating]
  {var : V.Var}
  φ : Mapped T var
  ergodic : T.Ergodic
  hom : v.toGround.Hom var.toGround
  onto : var.const = hom.emb.range
  frames : var.frames ⊆ hom.frame '' v.frames
  fits {T ψ} : T ∈ v.frames → S.Fits T ψ → V.Fits (hom.frame T) ψ

namespace Covering
attribute [instance] group action generating
variable {Y : Fibre n K} (C : Covering v Y)

instance : Unbounded (hyperfilter ℕ : Filter ℕ) := .of_le_atTop Nat.hyperfilter_le_atTop

variable (κ) in
def Stretch : Prop := ∀ {𝒜} (h : C.var.IsForms (hyperfilter ℕ) 𝒜), (C.φ.host h C.ergodic).Stretch κ

variable (B ψ) in
def parts (rel : Ω.Sub Unit) (o : Option Unit) (y : Y.Pt) : K.Sub Unit := o.elim (C.hom.emb (B.space ⊓ rel)) fun _ => (C.hom.frame B).K (C.φ.pt y) ψ

variable [S.Smooth] {free : (hyperfilter ℕ : Filter ℕ) ≤ atTop}

theorem push_mem (x) : push (onStage C.hom free) x ∈ opsIn (hyperfilter ℕ) C.var.field :=
  have ⟨_, m, e⟩ := exists_terms free x
  ⟨_, inferInstance, fun i => (onField_mem C.hom (m i)).1, (onStage_eq C.hom free m e).symm⟩

variable (free) in
def ring : Op (stageOf v free).K →+* Frac Y (hyperfilter ℕ) := (C.φ.dominant.hom _).comp ((push (onStage C.hom free)).codRestrict _ C.push_mem)

theorem hasKernel {x} {π : Op Ω} {A} (γ) (m : v.field π.graph) (idem : π * π = π) (e : (stageOf v free).up x = limOp _ fun _ => 1 - π)
    (h : ∀ y, C.φ.emb y (C.var.act (C.φ.act γ)⁻¹ (onField C.hom π.range)) = A y) : HasKernel (Frac.move C.T (fun _ => γ) (C.ring free x)) A := by
  let σ (y) : PartialFieldEmb v.field K := (C.φ.emb y).comp ((C.var.act (C.φ.act γ)⁻¹).comp (onField C.hom) fun _ _ _ k => (onField_mem C.hom k).1)
    fun _ _ _ k => C.var.act.mem _ (onField_mem C.hom k).1
  have k : v.field.HasMap (asMap (1 - π)) := hasMap_mat fun _ _ => op_sub op_one m
  have g : (1 - π).graph = (asMap (1 - π)).graph := Lin.Sub.rel_ext (by simp [unit_fun_eq])
  obtain ⟨f, graph, eq⟩ := C.φ.move_pull (fun _ => γ) (fun _ => (onField_mem C.hom k).1) (onStage_eq C.hom free (x := x) (fun _ => k) (by rw [e, ← g]; exact graph_limOp _)).symm
  refine hasKernel_of_graph (g := fun y => (σ y).onMap (asMap (1 - π))) ?_ (.of_forall fun y => ?_)
  · simp only [PHom.graph_onMap _ k]
    erw [eq]
    exact C.φ.dominant.hasGraph (fun _ => C.var.act.mem _ (onField_mem C.hom k).1) graph.symm
  have z : π.range = (asMap (1 - π)).ker := by
    ext z; simp only [Op.mem_range, Lin.Map.mem_preimage, Lin.Sub.mem_bot, unit_fun_eq, mat_apply]
    exact ⟨fun ⟨t, e⟩ => by simpa [← e, sub_eq_zero] using congr($idem.symm t), fun e => ⟨z (), Eq.symm (by simpa [sub_eq_zero] using e)⟩⟩
  rw [← show σ y π.range = _ from h y, z, (σ y).map_preimage k (Class.bot _), (σ y).map_bot]

def pullback {R : (stageOf v free).Roots} (𝒜 : R.base.Forms) (g : ℕ → C.Γ × SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])) :
    Pullback 𝒜.toLines (C.φ.data (isForms_push C.hom C.fits free C.onto C.frames 𝒜)) :=
  letI h := isForms_push C.hom C.fits free C.onto C.frames 𝒜
  have k := (h.translate.choose_spec.2.2 fun i => (C.φ.act (g i))⁻¹).1
  { ring := (Frac.move C.T g).comp (C.ring free)
    line := C.φ.line h g
    norm x := (Frac.norm_move ..).trans ((C.φ.dominant.norm_pull (C.push_mem x)).trans (norm_push ..))
    lies {S x} o := (show Lies S (push (onStage C.hom free) x) from Op.lies_iff.2 (by simpa using o)).of fun s e =>
      (Frac.move_smul ..).symm.trans (congrArg _ ((C.φ.dominant.pull_smul s (C.push_mem x)).symm.trans (congrArg _ e)))
    lies_line L := ⟨_, le_rfl, 𝒜.countable L, fun _ e => 𝒜.smul_eq fun s m => e s ((k L).2.2.1.le m)⟩
    isLine := (k _).1
    width L _ := congrFun (k L).2.1 _
    hom_iff {L L' f} := by
      refine ⟨fun m => ?_, fun ⟨x, m, e⟩ => e ▸ C.φ.move_hom h g ((C.φ.mem_hom h).2 ⟨_, ⟨x, m, rfl⟩, rfl⟩)⟩
      have := C.φ.move_hom h g⁻¹ m
      erw [← C.φ.mul_line, ← C.φ.mul_line, inv_mul_cancel, C.φ.one_line, C.φ.one_line] at this
      obtain ⟨_, ⟨x, m, rfl⟩, e⟩ := (C.φ.mem_hom h).1 this
      exact ⟨x, m, (congrArg (Frac.move C.T g) e).trans (by simp [← Frac.mul_move])⟩ }

end Covering

variable {Λ ι : Type} [Fintype ι] {l : Filter Λ} [Unbounded l] {K : Λ → Lin} [∀ j, Tensor (K j)] [∀ j, ValuedField (K j)] {Y : ∀ j, Fibre n (K j)} (C : ∀ j, Covering v (Y j))

omit [IsRich Ω] in
theorem splitter_of_atoms {𝒜 : ∀ j, _} (h : ∀ j, (C j).var.IsForms (hyperfilter ℕ) (𝒜 j)) {a : ∀ j, Frac (Y j) (hyperfilter ℕ)} {c : ι → ∀ j, Frac (Y j) (hyperfilter ℕ)} {r}
    (pos : 0 ≤ κ) (k : ∀ ε > 0, ∀ᶠ j in l, Nonempty (Atoms ((C j).φ.host (h j) (C j).ergodic) r w ε κ (a j) (c · j))) : Splitter l a 1 c (poles n ((w + 2) • κ)) := by
  obtain ⟨ε, t, k⟩ := exists_errors k fun j => ⟨0, 0, 0, 0, 0, by simp, by simp, by simp, fun _ => by constructor <;> simp⟩
  have X (j) := (k j).2.some
  have lim : Tendsto (fun j => deg (poles n (ε j • κ))) l (𝓝 0) := by simpa only [map_smul, zero_smul] using t.smul_const (deg (poles n κ))
  have full {x : ∀ j, Frac (Y j) (hyperfilter ℕ)} (h : ∀ j, 1 - ε j ≤ ‖x j‖) : Tends l 1 x :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using t.const_sub 1) tendsto_const_nhds h fun _ => Frac.norm_le_one _
  have null {x : ∀ j, Frac (Y j) (hyperfilter ℕ)} (h : ∀ j, ‖x j‖ ≤ ε j) : Tends l 0 x := squeeze_zero (fun _ => norm_nonneg _) h t
  refine .cancel (y := ∑ i, (X · |>.x i) * (X · |>.z i)) lim (fun j => (map_zero (poles n)).ge.trans (poles_mono (smul_nonneg (k j).1.le pos)))
    (full fun j => by simpa using (X j).sum.2.2) (fun j => by rw [Finset.sum_apply]; exact (X j).sum.2.1) (funext fun j => by simpa using (X j).sum.1.eq) (.sum fun i => ?_)
  rw [add_smul, map_add, ofNat_smul_eq_nsmul]
  refine .mul (fun j => ((X j).right i).1) (funext fun j => ((X j).right i).2) ⟨_, (X · |>.u i), fun o j => (X j).p i o, lim, full fun j => ((X j).nearly i).unit,
    fun j => ((X j).mem i).1, fun o j => by rw [← map_add]; exact ((X j).mem i).2 o, fun o => null fun j => ((X j).nearly i).into o, fun t z => ?_⟩
  convert ((null fun j => ((X j).nearly i).fixes).mul_right t).add (z.mul_left (X · |>.h i)) using 1
  ext j; simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply]; noncomm_ring

theorem Late.split_about [S.Smooth] {l₀ rel} (late : Late v.toGround w l₀ B ψ rel) (three : 2 < n) (pos : κ.Pos) (s : ∀ j, (C j).Stretch κ) {i : Λ → ℕ} (t : Tendsto i l l₀)
    (off : ∀ j, Disjoint B.sites (Y j).sites ∧ On (Y j).sitesᶜ (rel (i j))) (g : Λ → G) :
    Split l Y (fun j => (C j).parts B (ψ.about (g j)) (rel (i j))) ((n + 1) • (w + 4) • κ) := by
  have mem := late.within.mem ()
  have big := (B.width_pos 0).trans_le (late.within.width () 0).2
  have nn : 0 ≤ (w + 4) • κ := smul_nonneg (by positivity) (pos · |>.le)
  have const (i) := Class.inf _ (v.const_space mem) (late.const i)
  refine ⟨nsmul_nonneg nn _, fun j => ?_, fun k ε p => ?_⟩
  · obtain ⟨U, sub, c, o⟩ := (off j).2
    exact ⟨_, B.countable.union c, (off j).1.union_left (Set.subset_compl_iff_disjoint_right.1 sub), fun k y => k.rec
      ((C j).hom.emb.on (const _) (Class.inf _ (On.inl B.on_space) (On.inr ⟨U, le_rfl, c, o⟩))) fun _ => On.inl ((C j).hom.sites_eq mem ▸ SteinbergForms.Frame.on_K ..)⟩
  choose π proj using late.exists_projections
  choose a up using fun i o => Stage.exists_up (X := stageOf v Nat.hyperfilter_le_atTop) (z := limOp _ fun _ => 1 - π i o)
    ⟨_, inferInstance, fun _ => op_sub op_one ((proj i).field o), (graph_limOp _).symm⟩
  obtain ⟨R, 𝒜, r, h⟩ := late.exists_fractions proj up
  choose γ act using fun j => (C j).φ.onto (g j)⁻¹
  have eq (j i o y) : (C j).φ.emb y ((C j).var.act ((C j).φ.act (γ j))⁻¹ (onField (C j).hom (π i (some o)).range)) = (C j).parts B (ψ.about (g j)) (rel i) o y := by
    rw [act, inv_inv, (proj i).part, Tuple.space, Finset.univ_unique, Finset.inf_singleton]
    cases o
    · erw [onField_const _ (const i), (C j).var.act_const _ ((C j).hom.const (const i))]; exact (C j).φ.emb_const y ((C j).hom.const (const i))
    · erw [inf_eq_right.2 (B.K_le ..), onField_K _ mem, (C j).var.act_K _ ((C j).hom.mem mem), SteinbergForms.Frame.K_smul]
      exact (C j).φ.emb_K ((C j).φ.generic y) ((C j).hom.mem mem) _
  have range (i o) : v.field (π i o).range := range_mem ((proj i).field o)
  refine Splitter.splits (a := fun j => Frac.move (C j).T (fun _ => γ j) ((C j).ring _ (a (i j) none)))
    (c := fun o j => Frac.move (C j).T (fun _ => γ j) ((C j).ring _ (a (i j) (some o)))) ?_
    (fun j => (C j).hasKernel _ ((proj _).field _) ((proj _).idem _) (up ..) fun y => ?_) (fun j o => (C j).hasKernel _ ((proj _).field _) ((proj _).idem _) (up ..) (eq j _ o)) p
  swap
  · rw [(proj _).sum, PHom.map_sup _ (range _ _) (range _ _), PHom.map_sup _ (onField_mem _ (range _ _)).1 (onField_mem _ (range _ _)).1,
      PHom.map_sup _ ((C j).var.act.mem _ (onField_mem _ (range _ _)).1) ((C j).var.act.mem _ (onField_mem _ (range _ _)).1)]
    erw [eq, eq]
    simp [total, Finset.sup_univ_eq_iSup, iSup_option]
  let x (b : SL(n, ℚ_[SteinbergRankThree.Datum.ℓ])) (o j) := Frac.move (C j).T (fun _ => (1, b) * γ j) ((C j).ring _ (a (i j) o))
  have key := corner_of_flag (P := fun D => ∀ b, Splitter l (x b none) 1 (x b <| some ·) D) three nn (fun _ _ le h b => (h b).mono le)
    (fun b D h c => .move (C · |>.T) b (by simpa [x, ← Frac.mul_move, Pi.mul_def, ← mul_assoc] using h (b⁻¹ * c))) (fun b D w h c => .basis (C · |>.T) b w (nn _) (h · c))
    (fun b => ?_) k 1
  · simpa only [x, Prod.mk_one_one, one_mul] using key
  rw [show w + 4 = w + 1 + 1 + 2 by ring]
  exact splitter_of_atoms C (r := r) (fun j => isForms_push (C j).hom (C j).fits _ (C j).onto (C j).frames 𝒜) (pos · |>.le) fun ε p =>
    (t.eventually (h ε p)).mono fun j ⟨X⟩ => X.nonempty_atoms ((C j).pullback 𝒜 fun _ => (1, b) * γ j) (s j _) pos (by positivity)

theorem Late.split_on [S.Smooth] {l₀ rel} (late : Late v.toGround w l₀ B ψ rel) (three : 2 < n) (pos : κ.Pos) (s : ∀ j, (C j).Stretch κ) {i : Λ → ℕ} (t : Tendsto i l l₀)
    (off : ∀ j, Disjoint B.sites (Y j).sites ∧ On (Y j).sitesᶜ (rel (i j))) : Split l Y (fun j => (C j).parts B ψ (rel (i j))) ((n + 1) • (w + 4) • κ) := by
  simpa using late.split_about C three pos s t off 1

end SteinbergForms.Sections
