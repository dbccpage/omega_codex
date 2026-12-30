import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.SectionsAndValues
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Points
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Piece

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Spot
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U ι κ : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] [Finite κ] {σ : Spot c U} {A B : L.Sub ι} {X Y : ℕ → L.Sub ι} {s t : Finset ℕ} {T : Set Site}

theorem has_lo (σ : Spot c U) : σ.Has σ.P.lo := ⟨σ.P.fin_lo.1, σ.on_lo⟩
theorem has_hi (σ : Spot c U) : σ.Has σ.P.hi := ⟨σ.P.fin_hi.1, σ.on_hi⟩
theorem has_bot (σ : Spot c U) : σ.Has (σ.P.bot : L.Sub ι) := ⟨σ.P.has_bot, Class.pow _ σ.on_lo⟩
theorem has_top (σ : Spot c U) : σ.Has (σ.P.top : L.Sub ι) := ⟨σ.P.has_top, Class.pow _ σ.on_hi⟩
protected theorem Has.inf (h : σ.Has A) (h' : σ.Has B) : σ.Has (A ⊓ B) := ⟨h.1.inf h'.1, Class.inf _ h.2 h'.2⟩
protected theorem Has.sup (h : σ.Has A) (h' : σ.Has B) : σ.Has (A ⊔ B) := ⟨h.1.sup h'.1, Class.sup _ h.2 h'.2⟩
protected theorem Has.pow {Q : L.Sub Unit} (h : σ.Has Q) : σ.Has (Q.pow ι) := ⟨h.1.pow, Class.pow _ h.2⟩
theorem Has.moves (h : σ.Has A) : σ.P.vars.Mov A := Vars.moving_of_subsheaf h.sh

abbrev residue (σ : Spot c U) (k : ℕ) : L.Sub Unit := σ.grid.val k σ.pole.B

theorem on_residue (o : On T σ.pole.B) (k) : On T (σ.residue k) := σ.grid.y.on (c.on_tr _ o)

@[simp] theorem rk_residue (σ : Spot c U) (k) : rk (σ.residue k) = 2⁻¹ :=
  (σ.grid.y.emb.rk_eq (σ.grid.y.dom_tr _ σ.dom)).trans (((c.tr _).rk_eq σ.pole.alg).trans σ.pole.rk_eq)

variable [c.spectrum.Growth]

theorem coef_residue (σ : Spot c U) (k) : σ.wide.Coef (σ.residue k) :=
  ⟨σ.grid.y.const _, On.mono (on_residue σ.pole_off k) (Set.compl_subset_compl.2 σ.subset)⟩

theorem fits_list (σ : Spot c U) (k) : σ.P.vars.Fits (Grid.list k σ.D) := σ.lifts.fits.list k
theorem wide_list (σ : Spot c U) (k) : (σ.fits_list k).wide = σ.wide := σ.lifts.fits.wide_shift _

theorem on_wide (σ : Spot c U) : On σ.S σ.wide.amb := Class.finsetInf _ fun F m => F.on_T ((σ.P.vars.sites_subset m).trans σ.subset)
theorem off_wide (σ : Spot c U) : On σ.F.sitesᶜ σ.wide.amb := On.mono σ.on_wide σ.disjoint.subset_compl_right

namespace Has
variable (h : σ.Has A) (k : ℕ)
include h

theorem sh_tr : σ.wide.SubsheafClass (σ.tr k A) := σ.wide_list k ▸ (σ.fits_list k).sh_tr σ.good.general h.sh
theorem on_tr : On σ.S (σ.tr k A) := (σ.fits_list k).on_tr σ.good.general h.moves σ.subset h.on
theorem indep_tr : Indep (σ.tr k A) (σ.residue k) := ⟨_, h.on_tr k, on_residue σ.pole_off k⟩

theorem tr_le : σ.tr k A ≤ σ.wide.amb.pow ι := by
  have a := Vars.moving_of_subsheaf σ.P.vars.subsheaf_ambient
  refine ((σ.tr k).mono h.moves (Class.pow _ a) h.le_ambient_pow).trans ?_
  rw [(σ.tr k).map_pow a, ← σ.wide_list k]
  exact pow_mono ((σ.fits_list k).translate_ambient_le_wide σ.good.general)

theorem le_tr : σ.tr k σ.P.bot ≤ σ.tr k A := (σ.tr k).mono σ.has_bot.moves h.moves h.bot_le
theorem sh_val : σ.wide.SubsheafClass (σ.val k A) := Class.sup _ (σ.has_bot.sh_tr k) (Class.inf _ (h.sh_tr k) (Class.pow _ (Vars.sh_of_coef (σ.coef_residue k))))
theorem val_le : σ.val k A ≤ σ.wide.amb.pow ι := (sup_le (h.le_tr k) inf_le_left).trans (h.tr_le k)

theorem on_val (l : σ.S ⊆ T) (o : On T σ.pole.B) : On T (σ.val k A) :=
  Class.sup _ (On.mono (σ.has_bot.on_tr k) l) (Class.inf _ (On.mono (h.on_tr k) l) (Class.pow _ (on_residue o k)))

theorem off_val : On σ.F.sitesᶜ (σ.val k A) := h.on_val k σ.disjoint.subset_compl_right σ.pole_on
theorem val_mono (h' : σ.Has B) (l : A ≤ B) : σ.val k A ≤ σ.val k B := sup_le_sup_left (inf_le_inf_right _ ((σ.tr k).mono h.moves h'.moves l)) _

theorem fin_tr {v} (f : σ.P.vars.Fin v A) : σ.wide.Fin v (σ.tr k A) :=
  σ.wide_list k ▸ (((σ.fits_list k).agree σ.good.general v).fin ⟨h.sh, h.le_ambient_pow⟩).2 f

theorem fin_val {v} (b : σ.P.vars.Fin v σ.P.lo) (f : σ.P.vars.Fin v A) : σ.wide.Fin v (σ.val k A) :=
  Class.sup _ (σ.has_bot.fin_tr k (Class.pow _ b)) (Class.inf _ (h.fin_tr k f) (Class.pow _ (Vars.fin_of_coef (σ.coef_residue k))))

theorem point_eq : σ.point k A = σ.vars.amb.pow ι ⊓ ((σ.grid.J k σ.F).pow ι ⊔ σ.val k A) := by
  have e : (σ.grid.J k σ.F ⊓ σ.vars.amb).pow ι = (σ.grid.J k σ.F ⊓ σ.F.T σ.w).pow ι ⊓ σ.wide.amb.pow ι := by
    rw [σ.new.newVars_ambient]; ext; simp [forall_and, and_assoc]
  rw [point, e, newVars_ambient_pow, inf_assoc, pow_inf_pow_sup (σ.F.on_T subset_rfl) (J := σ.grid.J k σ.F) (σ.F.on_value subset_rfl) (h.off_val k), sup_comm,
    ← sup_inf_assoc_of_le _ (inf_le_left.trans (h.val_le k)), sup_comm, inf_comm]

end Has

theorem values_le_ambient_pow : σ.values s X ≤ σ.vars.amb.pow ι := inf_le_left
theorem values_congr (e : ∀ k ∈ s, X k = Y k) : σ.values s X = σ.values s Y :=
  congrArg (σ.vars.amb.pow ι ⊓ ·) (Finset.inf_congr rfl fun k m => by rw [e k m])
theorem values_anti (l : t ⊆ s) : σ.values s X ≤ σ.values t X := inf_le_inf_left _ (Finset.inf_mono l)
theorem values_union : σ.values (s ∪ t) X = σ.values s X ⊓ σ.values t X := by rw [values, Finset.inf_union, inf_inf_distrib_left]; rfl

theorem values_mono (h : ∀ k, σ.Has (X k)) (h' : ∀ k, σ.Has (Y k)) (l : ∀ k ∈ s, X k ≤ Y k) : σ.values s X ≤ σ.values s Y :=
  inf_le_inf_left _ (Finset.inf_mono_fun fun k m => sup_le_sup_left (inf_le_inf_right _ ((h k).val_mono k (h' k) (l k m))) _)

theorem Φ_mono (h : σ.Has A) (h' : σ.Has B) (l : A ≤ B) : σ.Φ s A ≤ σ.Φ s B := values_mono (fun _ => h) (fun _ => h') fun _ _ => l

theorem values_eq (h : ∀ k, σ.Has (X k)) : σ.values s X = σ.vars.amb.pow ι ⊓ s.inf fun k => (σ.grid.J k σ.F).pow ι ⊔ σ.val k (X k) := by
  simp only [values, (h _).point_eq]; ext; simp +contextual [-Lin.Sub.mem_pow]

theorem sh_values (h : ∀ k, σ.Has (X k)) : σ.vars.SubsheafClass (σ.values s X) :=
  values_eq h ▸ sh_onGrid σ.good (fun k => (h k).off_val k) fun k => (h k).sh_val k

theorem on_values (h : ∀ k, σ.Has (X k)) (l : σ.S ⊆ T) (l' : σ.F.sites ⊆ T) (o : On T σ.pole.B) : On T (σ.values s X) :=
  values_eq h ▸ on_onGrid (n := σ.new) (σ.subset.trans l) l' fun k => (h k).on_val k l o

theorem fin_values {v} (h : ∀ k, σ.Has (X k)) (f : ∀ k, σ.P.vars.Fin (σ.P.probe v) (X k)) (φ) : σ.vars.Fin (Function.update (σ.P.probe v) σ.F φ) (σ.values s X) :=
  values_eq h ▸ fin_onGrid σ.good (fun k => (h k).off_val k) σ.lt_w (fun k => (h k).fin_val k (σ.P.subq v).1 (f k)) (fun k => (h k).val_le k) φ

theorem subquotient_values {v} (h : ∀ k, σ.Has (X k)) (h' : ∀ k, σ.Has (Y k)) (q : ∀ k, σ.P.vars.IsFiniteDegreeSubquotient (σ.P.probe v) (X k) (Y k)) (φ) :
    σ.vars.IsFiniteDegreeSubquotient (Function.update (σ.P.probe v) σ.F φ) (σ.values s X) (σ.values s Y) :=
  ⟨fin_values h (fun k => (q k).left) φ, fin_values h' (fun k => (q k).right) φ, values_mono h h' fun k _ => (q k).le, values_le_ambient_pow⟩

end GaussianFoundations.Points.Construction.Flat.Spot
