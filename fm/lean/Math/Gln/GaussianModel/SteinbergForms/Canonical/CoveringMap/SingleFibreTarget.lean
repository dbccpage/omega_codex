import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChartsOnLimitFibres

noncomputable section
namespace SteinbergForms.Cover.Framed
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub Finset Canonical
open Cover.Lengths (Reads value)
variable [SteinbergRankThree.Datum] {n k : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {G : DimGroup} {P : Type} [MulAction G P] {Y : Fibre n K} {V : Variety K G P}
  {pt : Y.Pt → P} {T : Frame K G P} {ψ : Cell G} {D : Filling.Divisor n} {φ : K.Map Unit (Fin (Y.dim D))} {χ : Fin k → Cell G}
set_option linter.unusedSectionVars false
seal Finset.sup Finset.inf

abbrev stalk (T : Frame K G P) : Stalk K G P :=
  ⟨T.space, T.K, T.width, T.unit, T.sites, T.width_pos, T.unit_pos, T.countable, T.on_space, T.on_K, T.rk_space, T.K_le, fun x _ _ => T.K_anti x⟩

variable (Y V pt) in
abbrev stalks : Stalks K G P := ⟨stalk '' {T ∈ V.full.frames | Algebraic Y pt T}, V.bound, V.nhd⟩

theorem fits_full (m : T ∈ V.full.frames) (f : (stalks Y V pt).Fits (stalk T) ψ) : V.full.Fits T ψ := ⟨m, f.small, f.wide⟩

theorem star_full {N : Fin k → _} (m : T ∈ V.full.frames) (l : ∀ j, N j ∈ V.full.frames) (s : (stalks Y V pt).IsStar (stalk T) (stalk <| N ·) χ) : V.full.IsStar T N χ :=
  ⟨m, s.wide, fun j => fits_full (l j) (s.fits j), s.root, s.leaves⟩

theorem root_fits {N} (s : V.full.IsStar T N χ) (j) : V.full.Fits T (χ j) := ⟨s.mem, (s.fits j).small,
  le_trans (smul_le_smul_of_nonneg_left (single_le_sum (f := (χ · |>.peak)) (fun j _ => (χ j).peak_nonneg) (mem_univ j)) (zero_le_one.trans V.one_le_bound)) s.wide⟩

theorem star_sup {N} (s : V.full.IsStar T N χ) : Canonical.Star (stalks Y V pt) (stalk T) (stalk <| N ·) χ (univ.sup fun j => T.D (N j) (χ j)) :=
  ⟨Class.finsetSup _ fun j _ => On.mono (Frame.on_D ..) (Set.union_subset_union_right _ (Set.subset_iUnion_of_subset j le_rfl)), V.full.star_le s⟩

variable (V pt T φ) in
structure IsRead : Prop where
  mem : T ∈ V.full.frames
  algebraic : Algebraic Y pt T
  subset : Y.sites ⊆ T.sites
  jets (E) : letI ρ := (Y.gauss.jet D E).comp φ; On T.sites ρ.graph ∧ ∀ N ψ, Algebraic Y pt N → Disjoint T.sites N.sites → V.full.Fits T ψ → V.full.Fits N ψ →
    ρ.image (T.D N ψ) ≤ (value Y fun y => N.K (pt y) ψ).pow _

theorem hasJets_sup {A} {Γ : Fin k → _} (h : ∀ j, HasJets φ (Γ j) A) : HasJets φ (univ.sup Γ) A := fun E =>
  Lin.Map.image_le_iff.2 (Finset.sup_le fun j _ => Lin.Map.image_le_iff.1 (h j E))

namespace IsRead
variable (h : IsRead V pt T φ) {A : Y.Pt → K.Sub Unit} {B : K.Sub Unit}
include h

theorem reads {N} (s : V.full.IsStar T N χ) (alg : ∀ j, Algebraic Y pt (N j)) (t : Finset _) (ψ : Fin k → _) : ∃ B, Reads Y (fun y => t.sup fun j => (N j).K (pt y) (ψ j)) B :=
  ⟨_, (PairedFactors.Fam.finsetSup (U := .univ) fun j _ => ⟨(alg j).reads ((s.root j).mono_left h.subset) (ψ j), fun _ => on_univ _⟩).reads⟩

theorem diagonal {N} (r : Reads Y A B) (alg : Algebraic Y pt N) (d : Disjoint T.sites N.sites) (f : V.full.Fits T ψ) (f' : V.full.Fits N ψ) (l : ∀ y, N.K (pt y) ψ ≤ A y) :
    HasJets φ (T.D N ψ) A := fun E => ((h.jets E).2 N ψ alg d f f').trans (Lengths.pow_mono (((alg.reads (d.mono_left h.subset) ψ).mono r l).trans r.value_eq.ge))

theorem const {Γ} (r : Reads Y A B) (o : On T.sitesᶜ Γ) (l : ∀ y, Γ ≤ A y) : HasJets φ Γ A := fun E =>
  le_trans (Lin.Map.image_le_iff.2 (le_trans (by simp) (by
    simpa using (Twigs.preimage_sup_pow (A := ⊥) (On.indep_compl (h.jets E).1 o) .bot_left).ge : ((Y.gauss.jet D E).comp φ).preimage ⊥ ⊔ Γ ≤ _)))
    (Lengths.pow_mono (((Reads.const (On.mono o (Set.compl_subset_compl.2 h.subset))).mono r l).trans r.value_eq.ge))

end IsRead

variable (Y V pt) in
abbrev target (dim : G.m + 1 = n) : Target Y where
  G; P; pt; dim
  V := stalks Y V pt
  IsPack _ R φ := ∃ T, stalk T = R ∧ IsRead V pt T φ
  bound_pos := one_pos.trans_le V.one_le_bound
  nhd_mem := V.nhd_mem
  move_mem := by rintro _ ⟨T, m, rfl⟩ g; exact ⟨T.move g, ⟨V.full.move_mem m.1 g, m.2.copy g⟩, rfl⟩
  exc_K f := by obtain ⟨T, m, rfl⟩ := f.mem; exact V.full.exc_K (fits_full m.1 f)
  reads f d := by obtain ⟨T, m, rfl⟩ := f.mem; exact m.2.reads d _
  boxes s := by
    obtain ⟨T, m, rfl⟩ := s.mem
    choose B l e using (s.fits · |>.mem)
    obtain rfl := funext e
    exact ⟨_, star_sup (star_full m.1 (l · |>.1) s), fun y _ _ k => Finset.sup_le fun j m => (Frame.D_le_box _ _ _ (k j)).trans (sup_le_sup inf_le_left (le_sup_of_le m inf_le_right))⟩
  root := by
    rintro D _ φ k N χ ⟨T, rfl, h⟩ s
    choose B l e using (s.fits · |>.mem)
    obtain rfl := funext e
    replace s := star_full h.mem (l · |>.1) s
    obtain ⟨_, r⟩ := h.reads s (l · |>.2) univ χ
    exact ⟨_, star_sup s, hasJets_sup fun j => h.diagonal r (l j).2 (s.root j) (root_fits s j) (s.fits j) fun _ => le_sup_of_le (mem_univ j) le_rfl⟩
  both := by
    rintro D D' _ _ φ φ' k N g j χ d ⟨T, rfl, h⟩ ⟨T', rfl, h'⟩ s e small far
    obtain ⟨B, l, rfl, eq⟩ : ∃ B : Fin k → _, (∀ j, B j ∈ V.full.frames ∧ Algebraic Y pt (B j)) ∧ (stalk <| B ·) = N ∧ B j = T'.move g := by
      choose B l eq using (s.fits · |>.mem)
      exact ⟨Function.update B j (T'.move g), (Function.forall_update_iff B fun _ B => B ∈ V.full.frames ∧ Algebraic Y pt B).2
        ⟨⟨V.full.move_mem h'.mem g, h'.algebraic.copy g⟩, fun _ _ => l _⟩, funext ((Function.forall_update_iff B fun j B => stalk B = N j).2 ⟨e.symm, fun _ _ => eq _⟩), by simp⟩
    replace s := star_full h.mem (l · |>.1) s
    obtain ⟨_, r⟩ := h.reads s (l · |>.2) (univ.erase j) fun i => (χ i).lower (d i)
    have apart : Disjoint T'.sites (⇑g⁻¹ '' T.sites) := by rw [← Set.disjoint_image_iff g.injective]; simpa [eq] using (s.root j).symm
    have r₁ := r.sup ((h'.algebraic.copy g).reads (eq ▸ (s.root j).mono_left h.subset) (χ j))
    have r₂ := r.sup ((h.algebraic.copy g⁻¹).reads (apart.mono_left h'.subset) (χ j).star)
    refine ⟨_, star_sup s, hasJets_sup fun c => h.diagonal r₁ (l c).2 (s.root c) (root_fits s c) (s.fits c) fun y => ?_, ?_⟩
    · obtain rfl | ne := eq_or_ne c j
      exacts [eq ▸ le_sup_right, le_sup_of_le_left (le_sup_of_le (b := c) (by simpa) ((B c).K_anti _ (Cell.lower_le_self ..)))]
    simp only [GaussianFoundations.Hom.map_finsetSup, ← Frame.D_move]
    refine hasJets_sup fun c => ?_
    obtain rfl | ne := eq_or_ne c j
    · rw [eq, Frame.move_move, inv_mul_cancel, Frame.move_one, ← Frame.D_star]
      exact h'.diagonal r₂ (h.algebraic.copy _) apart ⟨h'.mem, small, by simpa [eq] using (s.fits c).wide⟩
        ⟨V.full.move_mem h.mem _, small, by simpa using (root_fits s c).wide⟩ fun _ => le_sup_right
    have off : Disjoint T'.sites (B c).sites := by
      rw [← Set.disjoint_image_iff g.injective, Set.EqOn.image_eq_self (s := (B c).sites) (far c ne).1]; simpa [eq] using s.leaves ne.symm
    rw [(B c).move_eq_self fun x m => Equiv.Perm.inv_eq_iff_eq.2 ((far c ne).1 x m).symm]
    exact h'.const r₂ (On.mono (Frame.on_D ..) (Set.union_subset apart.subset_compl_left off.subset_compl_left)) fun y =>
      (Frame.D_le_box _ _ (pt y) (far c ne).2).trans (sup_le (inf_le_left.trans le_sup_right) (le_sup_of_le_left (le_sup_of_le (b := c) (by simpa) inf_le_right)))

variable (F : Framed Y V pt) (dim : G.m + 1 = n)

theorem target_boxed {R N} (h : (target Y V pt dim).IsPack D R φ) (f : (stalks Y V pt).Fits R ψ) (f' : (stalks Y V pt).Fits N ψ) (d : Disjoint R.sites N.sites) :
    ∃ Γ, Canonical.Star (stalks Y V pt) R ![N] ![ψ] Γ ∧ (HasJets φ Γ fun y => N.K (pt y) ψ) ∧ ∀ y {α β}, InGraphs ψ α β → Γ ≤ R.K (pt y) α ⊔ N.K (pt y) β := by
  obtain ⟨T, rfl, h⟩ := h
  obtain ⟨N, l, rfl⟩ := f'.mem
  have s := star_sup (Y := Y) (pt := pt) (N := ![N]) (χ := ![ψ]) ⟨h.mem, by simpa using f.wide, by simpa using fits_full l.1 f', by simpa, Subsingleton.pairwise⟩
  exact ⟨T.D N ψ, ⟨by simpa using s.on, by simpa using s.le⟩, h.diagonal (l.2.reads (d.mono_left h.subset) ψ) l.2 d (fits_full h.mem f) (fits_full l.1 f') fun _ => le_rfl,
    fun _ _ _ k => (Frame.D_le_box _ _ _ k).trans (sup_le_sup inf_le_left inf_le_right)⟩

theorem packs {div : Width → Filling.Divisor n} (h : ∀ w : Width, w.Pos → (div w).Ample ∧ F.width (Filling.Divisor.deg (div w)) = w) : (target Y V pt dim).Packs div :=
    fun w pos U u => by
  obtain ⟨R, T, Q, φ, σ, is, sites, off, oQ, oφ, a, b, space, -, -, range, jets⟩ := Map.exists_pack F rfl (h w pos).1 (Y.countable.union u)
  rw [Set.disjoint_union_left] at off
  exact ⟨⟨stalk R, T, Q, φ, ⟨R, ⟨is.1, is.2.1⟩, rfl⟩, is.2.2.1.trans (h w pos).2, off.1, sites, oQ, oφ, a.onto.trans (congrArg _ range),
    show IsCompl R.space _ from space ▸ a.isCompl b, R, rfl, is.1, is.2.1, by simp [sites], jets⟩, off.2⟩

include F in
theorem carries (m : T ∈ V.frames) : (target Y V pt dim).Carries T T.space fun β y => T.K (pt y) β := by
  refine ⟨⟨stalk T, ⟨T, ⟨V.subset_full m, F.algebraic m⟩, rfl⟩, id, tendsto_id, rfl, rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩, fun ε p => ?_⟩
  obtain ⟨Ω, _, _, _, _, _, S', e, v, const, fr, -⟩ := V.exists_var
  have mem : e.frame T ∈ v.frames := fr ▸ e.mem m
  filter_upwards [Map.eventually_thin_lt_excess v mem p] with β h X l
  have k : v.const (e.emb X) := const ▸ ⟨X, trivial, rfl⟩
  have t := ((v.tendsto_excess₂ (v.values_const k) (v.values_K mem β)).comp (e.tendsto_generic.comp F.generic)).eventually_const_le (h _ (by simpa [e.space_eq m]) k)
  simpa [e.K_eq m, e.width_eq m, Function.comp_def] using Y.gauss.mean.mono_ae t (by fun_prop) (by simp only [Function.comp_def]; fun_prop)

end SteinbergForms.Cover.Framed
