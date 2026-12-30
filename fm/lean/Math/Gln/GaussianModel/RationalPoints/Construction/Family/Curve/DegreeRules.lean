import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.IntegerVectorSections
import Gln.GaussianModel.RationalPoints.Construction.Peeling.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Fam
open Filter Topology Lin.Sub
open scoped ENNReal
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ β J J' : Type} [Finite ι] [Finite κ] [Finite β] [Finite J] [Finite J']
  {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L] (t : J → ℤ) (Y Y' : (Fam (J → M k) L).Sub ι)

@[simp] theorem height_const (N : L.Sub ι) : height t (const (J → M k) N) = 0 :=
  tendsto_nhds_unique (tendsto_height ..) <| tendsto_nhds_of_eventually_eq <| (eventually_gt_atTop 0).mono fun a pos => by
    have := (isBasis_sec (.single (0 : M k) a)).card_eq (by simpa)
    rw [Finsupp.degree_single, Nat.cast_inj] at this
    rw [count, Γ_const t (isBasis_sec _), Emb.rk_eq, Emb.rk_eq, rk_right, this]; simp

@[simp] theorem height_top : height t (⊤ : (Fam (J → M k) L).Sub ι) = 0 := by simpa using height_const (k := k) t (⊤ : L.Sub ι)
@[simp] theorem height_bot : height t (⊥ : (Fam (J → M k) L).Sub ι) = 0 := by simpa using height_const (k := k) t (⊥ : L.Sub ι)

theorem height_kfibre (f : Matrix κ ι k) (Y' : (Fam (J → M k) L).Sub κ) :
    height t (Y ⊓ Y'.scalarComap f) + height t (Y.scalarMap₂ f ⊔ Y') ≤ height t Y + height t Y' := by
  refine le_of_tendsto_of_tendsto ((tendsto_height ..).add (tendsto_height ..)) ((tendsto_height ..).add (tendsto_height ..)) ?_
  filter_upwards [eventually_gt_atTop 0] with a pos
  simp only [← ENNReal.ofReal_add (sub_nonneg.2 (count_le t _ pos)) (sub_nonneg.2 (count_le t _ pos))]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [count, Γ_inf, Sections_scalarComap]
  generalize secBasis (Finsupp.single (0 : M k) (a : ℤ)) = w
  have mono {ι} [Finite ι] {A B : (Fam (J → M k) L).Sub ι} (l : A ≤ B) : Γ t w A ≤ Γ t w B := by rw [← inf_eq_left, ← Γ_inf, inf_eq_left.2 l]
  have l : (Γ t w Y).scalarMap₂ (kroneckerOneLeft _ f) ⊔ Γ t w Y' ≤ Γ t w (Y.scalarMap₂ f ⊔ Y') :=
    sup_le (by rw [scalarMap_le_iff_le_scalarComap, ← Sections_scalarComap]; exact mono (scalarMap_le_iff_le_scalarComap.1 le_sup_left)) (mono le_sup_right)
  have e := excess_scalarMap_eq_excess_scalarComap f Y Y'
  have e' := excess_scalarMap_eq_excess_scalarComap (kroneckerOneLeft _ f) (Γ t w Y) (Γ t w Y')
  rw [exc, excess_eq_rank_sub_rank_inf₂] at e e'
  linear_combination a * e - e' + rk_mono l

theorem height_scalarMap_le (f : Matrix κ ι k) : height t (Y.scalarMap₂ f) ≤ height t Y := by simpa using le_add_self.trans (height_kfibre t Y f ⊥)
theorem height_kcomap_le (f : Matrix ι κ k) : height t (Y.scalarComap f) ≤ height t Y := by simpa using le_self_add.trans (height_kfibre t ⊤ f Y)

protected def Fin : Class (Fam (J → M k) L) where
  Mem Y := height t Y ≠ ⊤
  top := by simp
  inf {ι _ Y Y'} h h' := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h, h'⟩) <| by
    classical simpa using le_self_add.trans (height_kfibre t Y (1 : Matrix ι ι k) Y')
  map {_ _ _ _ f Y} h := ne_top_of_le_ne_top h (by simpa using height_scalarMap_le t Y (f.toK k))
  comap {_ _ _ _ f Y} h := ne_top_of_le_ne_top h (by simpa using height_kcomap_le t Y (f.toK k))

variable {t Y Y'}

theorem fin_iff : Fam.Fin t Y ↔ height t Y ≠ ⊤ := .rfl

theorem tendsto_count (h : Fam.Fin t Y) : Tendsto (fun a : ℕ => count t Y a - a * rk Y) atTop (𝓝 (Fam.deg t Y)) := by
  simpa only [defect_single, neg_sub] using! ((tame t Y).tendsto_defect_real h tendsto_degree_single).neg

theorem le_deg_iff {d : ℝ} : Fam.Fin t Y ∧ d ≤ Fam.deg t Y ↔ ∀ᶠ a : ℕ in atTop, d + a * rk Y ≤ count t Y a := by
  refine ⟨fun h => .of_forall fun a => le_sub_iff_add_le.1 (h.2.trans ((antitone_count t Y).le_of_tendsto (tendsto_count h.1) a)), fun h => ?_⟩
  have f : Fam.Fin t Y := ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := -d)) <|
    le_of_tendsto (tendsto_height t Y) (h.mono fun a l => ENNReal.ofReal_le_ofReal (by linarith))
  exact ⟨f, ge_of_tendsto (tendsto_count f) (h.mono fun _ => le_sub_iff_add_le.2)⟩

theorem deg_nonpos : Fam.deg t Y ≤ 0 := by simp [Fam.deg]
@[simp] theorem fin_const (N : L.Sub ι) : Fam.Fin t (const (J → M k) N) := by simp [fin_iff]
@[simp] theorem deg_const (N : L.Sub ι) : Fam.deg t (const (J → M k) N) = 0 := by simp [Fam.deg]
@[simp] theorem deg_top : Fam.deg t (⊤ : (Fam (J → M k) L).Sub ι) = 0 := by simp [Fam.deg]
@[simp] theorem deg_bot : Fam.deg t (⊥ : (Fam (J → M k) L).Sub ι) = 0 := by simp [Fam.deg]

theorem height_of_invariant (e : ∀ u, shift t u Y = Y) : height t Y = 0 := by
  refine tendsto_nhds_unique (tendsto_height ..) <| tendsto_nhds_of_eventually_eq <| (eventually_gt_atTop 0).mono fun a pos => ?_
  have := (isBasis_sec (.single (0 : M k) a)).card_eq (by simpa)
  rw [Finsupp.degree_single, Nat.cast_inj] at this
  simp only [count, Γ, e, Curve.sections_const (isBasis_sec _), rk_right, this]; simp

@[simp] theorem height_zero : height 0 Y = 0 :=
  height_of_invariant fun u => eq_iff.2 ((fibre_pull Y _ _).mono fun p e => e.trans (congrArg _ (by ext; simp [move])))

@[simp] theorem fin_zero : Fam.Fin 0 Y := by simp [fin_iff]
@[simp] theorem deg_zero : Fam.deg 0 Y = 0 := by simp [Fam.deg]

instance : (Fam.Fin t : Class (Fam (J → M k) L)).HasScalars k := ⟨fun a => by simpa using fin_const (k := k) (t := t) (scalar L a)⟩

theorem deg_kfibre (f : Matrix κ ι k) {Y' : (Fam (J → M k) L).Sub κ} (h : Fam.Fin t Y) (h' : Fam.Fin t Y') :
    Fam.deg t Y + Fam.deg t Y' ≤ Fam.deg t (Y ⊓ Y'.scalarComap f) + Fam.deg t (Y.scalarMap₂ f ⊔ Y') := by
  have := ENNReal.toReal_le_add (height_kfibre t Y f Y') h h'
  rw [ENNReal.toReal_add (fin_iff.1 (by in_class)) (fin_iff.1 (by in_class))] at this; simp only [Fam.deg]; linarith

theorem deg_super (h : Fam.Fin t Y) (h' : Fam.Fin t Y') : Fam.deg t Y + Fam.deg t Y' ≤ Fam.deg t (Y ⊔ Y') + Fam.deg t (Y ⊓ Y') := by
  classical simpa [add_comm] using deg_kfibre (1 : Matrix ι ι k) h h'

theorem deg_le_deg_scalarMap (f : Matrix κ ι k) (h : Fam.Fin t Y) : Fam.deg t Y ≤ Fam.deg t (Y.scalarMap₂ f) := neg_le_neg (ENNReal.toReal_mono h (height_scalarMap_le ..))
theorem le_deg_kcomap (f : Matrix ι κ k) (h : Fam.Fin t Y) : Fam.deg t Y ≤ Fam.deg t (Y.scalarComap f) := neg_le_neg (ENNReal.toReal_mono h (height_kcomap_le ..))

theorem height_kcomap {f : Matrix ι κ k} (l : Y ≤ scalarMap₂ f ⊤) : height t (Y.scalarComap f) = height t Y :=
  (height_kcomap_le ..).antisymm (by simpa [scalarMap_scalarComap, l] using height_scalarMap_le t (Y.scalarComap f) f)

theorem deg_kcomap {f : Matrix ι κ k} (_ : Fam.Fin t Y) (l : Y ≤ scalarMap₂ f ⊤) : Fam.deg t (Y.scalarComap f) = Fam.deg t Y := by simp only [Fam.deg, height_kcomap l]

theorem deg_comap_pull {e : ι → κ} (i : e.Injective) : Fam.deg t (Y.comap (.pull e)) = Fam.deg t Y := by
  rw [Fam.deg, ← scalarComap_toK (k := k), height_kcomap fun x _ => mem_scalarMap.2 ⟨e.extend x 0, trivial, by simp [i.extend_apply]⟩, Fam.deg]

@[simp] theorem deg_reindex (e : ι ≃ κ) : Fam.deg t (Y.reindex e) = Fam.deg t Y := deg_comap_pull e.injective

theorem deg_prod {Y' : (Fam (J → M k) L).Sub κ} (h : Fam.Fin t Y) (h' : Fam.Fin t Y') : Fam.deg t (Y.prod Y') = Fam.deg t Y + Fam.deg t Y' := by
  have e : Fam.deg t (Y.comap (.fst (κ := κ))) = _ := deg_comap_pull Sum.inl_injective
  have e' : Fam.deg t (Y'.comap (.snd (ι := ι))) = _ := deg_comap_pull Sum.inr_injective
  have s := deg_super (Class.comap (f := .fst (κ := κ)) _ h) (Class.comap (f := .snd (ι := ι)) _ h')
  rw [e, e'] at s
  refine le_antisymm ?_ (s.trans (add_le_of_nonpos_left deg_nonpos))
  have a := deg_kfibre (Mat.fst.toK k) (Class.prod _ h h') (Class.bot _)
  have b := deg_le_deg_scalarMap (t := t) (Y := Y.prod Y' ⊓ ker .fst) (Mat.snd.toK k) (by in_class)
  have c : (Y.prod Y').map .fst = Y := le_antisymm (map_le_iff.2 inf_le_left) fun x m => mem_map.2 ⟨Sum.elim x 0, by simpa, by simp⟩
  have d : (Y.prod Y' ⊓ ker .fst).map .snd = Y' :=
    le_antisymm (map_le_iff.2 (inf_le_left.trans inf_le_right)) fun x m => mem_map.2 ⟨Sum.elim 0 x, by simpa [funext_iff], by simp⟩
  simp [c, d] at a b; linarith

theorem deg_pi {α : Type} [Fintype α] {Y : α → (Fam (J → M k) L).Sub ι} (h : ∀ a, Fam.Fin t (Y a)) : Fam.deg t (.pi Y) = ∑ a, Fam.deg t (Y a) := by
  revert Y
  refine Fintype.induction_empty_option (P := fun α _ => ∀ {Y : α → (Fam (J → M k) L).Sub ι}, (∀ a, Fam.Fin t (Y a)) →
    Fam.deg t (.pi Y) = ∑ a, Fam.deg t (Y a)) (fun α γ _ e ih Y h => ?_) (fun {Y} _ => ?_) (fun α _ ih Y h => ?_) α
  · let _ := Fintype.ofEquiv γ e.symm
    rw [← e.sum_comp, ← ih fun _ => h _, ← deg_reindex (e.prodCongr (.refl ι))]; congr 1; ext; simp [e.surjective.forall]
  · rw [show Lin.Sub.pi Y = ⊤ by ext; simp]; simp
  · rw [Fintype.sum_option, ← ih fun _ => h _, ← deg_prod (h _) (Class.pi _ fun _ => h _), ← deg_reindex (optionProdEquiv (α := α) (β := ι))]
    congr 1; ext; simp [Option.forall]

theorem deg_right (h : Fam.Fin t Y) : Fam.deg t (Y.right κ) = Nat.card κ * Fam.deg t Y := by
  have := Fintype.ofFinite κ
  simp [Lin.Sub.right, deg_pi fun _ : κ => h]

theorem deg_left (h : Fam.Fin t Y) : Fam.deg t (Y.left κ) = Nat.card κ * Fam.deg t Y := by
  rw [← deg_right h, ← deg_reindex (.prodComm ι κ)]; congr 1; ext; simp

theorem deg_le_cut (h : Fam.Fin t Y) {w : β → M k → k} {a} (b : IsBasis w a) (S) : Fam.deg t Y + a * rk Y ≤ rk (Curve.cut w S fun u => shift t u Y) := by
  have := (Curve.le_rk_sections b h).trans (rk_mono ((tame t Y).sections_le_cut (S := S) b.inSystem (by simp)))
  rw [genericRank_shift] at this; rw [Fam.deg, height]; linarith

theorem exists_cut_lt {d : ℝ} (h : Fam.Fin t Y → Fam.deg t Y < d) :
    ∃ (D : M k →₀ ℤ) (S : Finset (M k)), D.degree < S.card ∧ 0 < D.degree ∧ rk (Curve.cut (secBasis D) S fun u => shift t u Y) < d + D.degree * rk Y := by
  obtain ⟨a, l, pos⟩ := ((not_eventually.1 (le_deg_iff.not.1 fun o => (h o.1).not_ge o.2)).and_eventually (eventually_gt_atTop 0)).exists
  obtain ⟨S, m, large⟩ := exists_grids (k := k)
  obtain ⟨n, c, l⟩ := ((large.eventually_gt_atTop a).and
    (((continuous_rk.tendsto _).comp (tendsto_cut t Y (inSystem_sec _) m large)).eventually_lt_const (not_le.1 l))).exists
  exact ⟨.single 0 a, S n, by simpa, by simpa, by simpa using l⟩

variable (t)

theorem isClosed_deg (d : ℝ) : IsClosed {Y : (Fam (J → M k) L).Sub ι | Fam.Fin t Y ∧ d ≤ Fam.deg t Y} := by
  refine isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun Y n => ?_)
  obtain ⟨D, S, -, -, l⟩ := exists_cut_lt (t := t) (Y := Y) (d := d) (by simpa using n)
  have c : Continuous fun Y : (Fam (J → M k) L).Sub ι => Curve.cut (secBasis D) S fun u => shift t u Y := .finset_inf_apply fun _ _ => by fun_prop
  filter_upwards [(continuous_rk.comp c).continuousAt.eventually_lt (g := fun Y => d + D.degree * rk Y) (by fun_prop) l] with Y l h
  linarith [deg_le_cut h.1 (isBasis_sec D) S, h.2, show rk _ < _ from l]

variable (k L ι) in
@[simps] def toDeg : Peel.Deg ((Fam (J → M k) L).Sub ι) where
  C Y := Fam.Fin t Y
  d := Fam.deg t
  bot := Class.bot _
  d_bot := deg_bot
  sup := Class.sup _
  inf := Class.inf _
  super := deg_super
  bdd := ⟨0, fun _ _ => deg_nonpos⟩
  closed := isClosed_deg t

variable {t}

theorem height_pull {φ : (J' → M k) → J → M k} (s m) {t' : J' → ℤ} (e : ∀ u p, φ (move t' u p) = move t u (φ p)) :
    height t' (pull φ s m Y) = height t Y :=
  tendsto_nhds_unique (tendsto_height ..) (by simpa [count, ← pull_Γ Y s m e (inSystem_sec _)] using tendsto_height t Y)

theorem fin_pull {φ : (J' → M k) → J → M k} (s m) {t' : J' → ℤ} (e : ∀ u p, φ (move t' u p) = move t u (φ p)) :
    Fam.Fin t' (pull φ s m Y) ↔ Fam.Fin t Y := by simp only [fin_iff, height_pull s m e]

theorem deg_pull {φ : (J' → M k) → J → M k} (s m) {t' : J' → ℤ} (e : ∀ u p, φ (move t' u p) = move t u (φ p)) :
    Fam.deg t' (pull φ s m Y) = Fam.deg t Y := by simp only [Fam.deg, height_pull s m e]

@[simp] theorem height_shift (v u) : height t (shift v u Y) = height t Y := height_pull _ _ fun _ _ => funext fun _ => add_right_comm ..
@[simp] theorem fin_shift (v u) : Fam.Fin t (shift v u Y) ↔ Fam.Fin t Y := by simp [fin_iff]
@[simp] theorem deg_shift (v u) : Fam.deg t (shift v u Y) = Fam.deg t Y := by simp [Fam.deg]

end GaussianFoundations.Points.Construction.Fam
