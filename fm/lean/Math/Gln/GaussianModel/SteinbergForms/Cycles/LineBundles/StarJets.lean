import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles.StarSequenceAxioms

noncomputable section
namespace SteinbergForms.Twigs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Cell Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P J : Type} [MulAction G P] [Fintype J] [DecidableEq J] {S : Variety Ω G P} {T T' N : Frame Ω G P}
  {L : J → Frame Ω G P} {α : J → Cell G} {ψ φ φ' χ : Cell G} {x : P}

theorem exists_quotRank_image_le (f : S.Fits N φ) (f' : S.Fits T φ) (d : Disjoint N.sites (T.sites ∪ T'.sites)) (i : χ.Inside φ') (j : φ.Inside ψ) :
    ∃ c : ℝ, ∀ {μ : Type} [Finite μ] {g : Ω.Map μ Unit} {Q}, On N.sitesᶜ g.graph → On (N.sites ∪ T.sites)ᶜ Q →
      ∀ x, exc (g.image ((Q ⊓ T.K x ψ).pow μ)) (T'.K x χ) ≤ exc (g.image ((Q ⊓ N.D T φ).pow μ)) (N.D T' φ') / c := by
  obtain ⟨β, b, z, i, j⟩ := ((S.thin_fits f.mem).and (Cell.thin_ne_zero.and (i.inGraphs.and j.margin_right))).exists
  refine ⟨N.unit * β.area, fun {μ _ g Q} o q x => ?_⟩
  have k := S.le_D_sup (A := 0) f f' (by sites) b x (by simpa using j)
  have := N.on_space; have := T.on_K x ψ; have := N.on_K x β
  rw [N.K_zero, inf_comm] at k
  rw [le_div_iff₀' (mul_pos N.unit_pos (area_pos.2 z)), ← S.exc_K b x, ← excess_inf_sup_of_on_compl₂ N.on_space this (Class.HasMap.image o (by sites)) (by sites [T'.on_K x χ]),
    inf_comm, ← pow_unit N.space, ← image_inf_pow (by sites) (by sites), ← ShareLe.pow_inf, inf_assoc]
  grw [k, inf_le_left (a := N.K x β), Indep.inf_sup (by sites [N.on_D T φ]) (by sites), pow_sup, g.image_sup, inf_le_right (b := N.K x β),
    image_pow_le (Z := N.K x β) (by sites), excess_sup_le₂, pow_unit, excess_eq_zero₂.2 le_sup_left, add_zero]
  exact excess_mono₃ le_rfl ((N.D_le_box _ x i).trans (sup_le_sup inf_le_left inf_le_right))

theorem quotRank_le_of_layers {N Z : Ω.Sub Unit} {c : ℝ} (f : S.Fits T ψ) (o : On T.sitesᶜ N) (h : ∀ᶠ γ : Cell G in G.thin, ∀ u A C, S.Fits T C → C - A ≤ γ.about u →
    ∃ R, On T.sitesᶜ R ∧ exc N R ≤ c ∧ T.K x A ⊓ R ≤ Z ⊔ T.K x C ⊓ N) : exc (T.space ⊓ N) (Z ⊔ T.K x ψ ⊓ N) ≤ T.unit * ψ.area * c := by
  refine thin_layer_induction ψ.zero_le (p := fun C => exc _ (Z ⊔ T.K x C ⊓ N) ≤ T.unit * C.area * c) (by simp [T.K_zero, excess_eq_zero₂.2 le_sup_right]) ?_
  filter_upwards [h] with γ h A C u _ l k t ih
  obtain ⟨R, r, e, h⟩ := h u A C (f.mono k) t
  have := T.on_K x A; have := T.on_K x C
  have s : (T.K x C ⊔ R) ⊓ (T.K x A ⊓ N) ≤ Z ⊔ T.K x C ⊓ N := by
    rw [← inf_assoc, sup_inf_assoc_of_le _ (T.K_anti x l)]
    have := sup_pow_inf_le (U := T.sitesᶜ) (A := T.K x C) (by simpa) o r
    simp only [pow_unit] at this
    refine le_trans (b := (T.K x C ⊔ R ⊓ N) ⊓ T.K x A ⊓ N) (le_inf (le_inf (by grw [← this, inf_le_left (a := R)]) (inf_le_of_left_le (by simp [T.K_anti x l]))) inf_le_right) ?_
    rw [sup_inf_assoc_of_le _ (T.K_anti x l), sup_comm, sup_inf_assoc_of_le _ (by order)]
    exact sup_le (le_trans (by order) h) le_sup_right
  have := exc_nonneg N R; have := mul_nonneg T.unit_pos.le (sub_nonneg.2 (area_mono l))
  grw [excess_triangle₄ _ (Z ⊔ T.K x A ⊓ N), ih, excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, ← s, excess_inf_eq_of_le₂ le_rfl, excess_inf_sup_of_on_compl₂ (T.on_K ..) (T.on_K ..) o r,
    T.exc_le x l, e]
  linarith

theorem inf_le_of_le_D {A B C Q : Ω.Sub Unit} (h : A ⊓ B ≤ T.D T' φ ⊔ C ⊓ T'.space) (c : On T.sites C) (q : On (T.sites ∪ T'.sites)ᶜ Q) :
    A ⊓ (B ⊓ Q) ≤ T.D T' φ ⊓ Q ⊔ C ⊓ (T'.space ⊓ Q) := by
  grw [← inf_assoc, h, ← inf_assoc, ← pow_unit Q, sup_inf_pow (by sites [T.on_D T' φ]) (by sites [T'.on_space])]

variable (s : S.IsStar T L α)
include s

theorem on_rest {t : Finset J} {a} (n : a ∉ t) : On (T.sites ∪ (L a).sites)ᶜ (t.inf (L · |>.space)) :=
  Class.finsetInf _ fun b m => On.compl (L b).on_space ((s.root b).union_left (s.leaves (ne_of_mem_of_not_mem m n).symm))

theorem quotRank_root_le_prod (f : S.Fits T ψ) (x) (t : Finset J) :
    exc (T.space ⊓ t.inf (L · |>.space)) (t.inf (L · |>.space) ⊓ t.sup (fun a => T.D (L a) (α a)) ⊔ T.K x ψ ⊓ t.inf (L · |>.space)) ≤
      T.unit * ψ.area * ∏ a ∈ t, (L a).unit * (α a).area := by
  refine (le_of_forall_near (f := fun ε => T.unit * ψ.area * ∏ a ∈ t, (L a).unit * ((α a).area + ε)) (fun ε p => ?_) (by fun_prop)).trans_eq (by simp)
  choose φ i _ _ r using fun a => (α a).exists_outside univ_mem p
  refine quotRank_le_of_layers f (Class.finsetInf _ fun a _ => On.compl (L a).on_space (s.root a)) ?_
  filter_upwards [eventually_all.2 (i · |>.margin_right)] with γ m u A C c l
  refine ⟨t.sup (fun a => (L a).K (u • x) (φ a)) ⊓ t.inf (L · |>.space), Class.inf _ (Class.finsetSup _ fun a _ => On.compl (Frame.on_K ..) (s.root a))
    (Class.finsetInf _ fun a _ => On.compl (L a).on_space (s.root a)), ?_, ?_⟩
  · rw [excess_inf_eq_of_le₂ le_rfl, excess_prod₂ s.leaves (fun _ => Frame.on_space _) fun _ => Frame.on_K ..]; gcongr with a
    exacts [by simp, by have := (L a).unit_pos; grw [Frame.excess_space_le₂, r]]
  grw [sup_inf_inf (Z := fun a => (L a).K (u • x) (φ a)) (fun a b n => On.indep (L a).on_space (L b).on_space (s.leaves n))
    (fun a b => (eq_or_ne a b).imp (by rintro rfl; simp) fun n => On.indep (Frame.on_K ..) (L b).on_space (s.leaves n)), inf_comm (T.K x A), ← pow_unit (T.K x A),
    finsetSup_inf_pow fun a _ => (On.indep_compl (T.on_K ..) (Class.inf _ (On.compl (Frame.on_K ..) (s.root a))
      (Class.finsetInf _ fun a _ => On.compl (L a).on_space (s.root a)))).symm]
  refine Finset.sup_le fun a h => ?_
  have e : t.inf (L · |>.space) = (L a).space ⊓ (t.erase a).inf (L · |>.space) := by rw [← inf_insert (f := (L · |>.space)), insert_erase h]
  rw [e, (L a).K_smul, pow_unit, inf_comm _ (T.K x A)]
  refine le_trans (by gcongr; exact inf_le_right) ((inf_le_of_le_D (S.le_D_sup (fits_root s a) (s.fits a) (s.root a) c x (((m a).about u).mono le_rfl l le_rfl)) (T.on_K ..)
    (on_rest s (notMem_erase a t))).trans (sup_le_sup_right (le_inf (inf_le_inf_right _ (T.D_le_right ..)) (le_sup_of_le h inf_le_left)) _))

theorem excess_leaf_le {a} (f : S.Fits (L a) ψ) (f₁ : S.Fits (L a) (α a).star) (f₂ : S.Fits T φ) (i : (α a).star.Inside φ) (x) :
    exc (T.space ⊓ spaces L) (starRelations T L α ⊓ spaces L ⊔ (L a).K x ψ ⊓ (T.space ⊓ (univ.erase a).inf (L · |>.space))) ≤
      (L a).unit * ψ.area * (T.unit * φ.area * ∏ b ∈ univ.erase a, (L b).unit * (α b).area) := by
  have e : spaces L = (L a).space ⊓ (univ.erase a).inf (L · |>.space) := by rw [← inf_insert (f := (L · |>.space)), insert_erase (mem_univ a)]; rfl
  have o := on_rest s (notMem_erase a univ)
  have q : On (L a).sitesᶜ ((univ.erase a).sup fun a => T.D (L a) (α a)) :=
    Class.finsetSup _ fun b m => On.compl (T.on_D ..) ((s.root a).symm.union_right (s.leaves (ne_of_mem_erase m).symm))
  rw [e, inf_left_comm T.space]
  refine quotRank_le_of_layers f (by sites [T.on_space, s.root a]) ?_
  filter_upwards [i.margin_right] with γ m u A C c l
  have k := quotRank_root_le_prod s f₂ (u • x) (univ.erase a)
  have := T.on_K (u • x) φ; have := s.root a; have := (L a).on_K x A
  have e := inf_le_of_le_D (Q := (univ.erase a).inf (L · |>.space)) (S.le_D_sup f₁ (f₂.mono i.le) (s.root a).symm c x ((m.about u).mono le_rfl l le_rfl))
    (Frame.on_K ..) (by sites)
  have b : (univ.erase a).sup (fun a => T.D (L a) (α a)) ⊔ T.D (L a) (α a) ≤ starRelations T L α :=
    sup_le (sup_mono (subset_univ _)) (le_sup (f := fun a => T.D (L a) (α a)) (mem_univ a))
  generalize (univ.erase a).inf (L · |>.space) = N, (univ.erase a).sup (fun a => T.D (L a) (α a)) = D at *
  refine ⟨N ⊓ D ⊔ T.K (u • x) φ ⊓ N, by sites, k, ?_⟩
  grw [Indep.inf_sup (by sites) (by sites), T.K_smul, e, ← sup_assoc, Frame.D_star, ← b]
  exact sup_le_sup_right (by have := (L a).K_le x A; have := T.D_le_right (L a) (α a); order) _

end SteinbergForms.Twigs
