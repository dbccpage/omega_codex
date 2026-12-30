import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.EndAbsorption

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Filling
open Filling.Divisor (deg poles)
open Sections (Mapping Acting)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {S : Bool → Set Site} {q : Bool → ℕ}
  [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool} (A : ∀ c, Acting (S c) (q c) Y (Z c)) (μ : Mapping G Y)

set_option maxHeartbeats 2000000 in
theorem eventually_step : ∀ᶠ V in atTop, ∃ b ≥ (1 : ℝ), ∀ (B : ScaledJetEmbedding A) (c) {D D' C Γ v x δ} {M T T' : Frame K G μ.P} {α α'}, (∀ k, n ≤ deg D k) → B.Bears μ c V (D + poles n (μ.Φ M.width)) v →
    M ∈ μ.var.frames → T ∈ μ.var.frames → T' ∈ μ.var.frames → (∀ a, T.width a ∈ Set.Icc 1 v) → 1 ≤ M.width → Cyc.FitsUnitWidthFrames μ.V α →
    Disjoint B.sites (M.sites ∪ (T.sites ∪ T'.sites)) → Disjoint M.sites (T.sites ∪ T'.sites) → On (B.sites ∪ M.sites ∪ T.sites)ᶜ C → On (B.sites ∪ M.sites)ᶜ Γ → 0 < δ →
    letI w := B.whole c (D + poles n (μ.Φ M.width)) D' (C ⊓ T.space); letI z := B.null μ c (D + poles n (μ.Φ M.width)) D' (C ⊓ T.space) Γ T T' α α'
    letI w' := B.whole c D D' (C ⊓ T.space ⊓ M.space); letI z' γ := B.null μ c D D' (C ⊓ T.space ⊓ M.space) (C ⊓ T.space ⊓ M.space ⊓ Γ ⊔ C ⊓ M.D T α) M T' γ α'
    (B.Holds V w z x δ → ∀ᶠ γ : Cell G in G.thin, B.Holds V w' (z' γ) (M.unit * γ.area * x) (M.unit * γ.area * (b * δ))) ∧
      ∀ d ∈ Lifting.Nets.window _ (V + n), ∀ᶠ γ : Cell G in G.thin, exc (w' d) (z' γ d) ≤ (exc (w d) (z d) + δ) * (M.unit * γ.area) := by
  filter_upwards [eventually_absorb A μ] with V ⟨b, one, absorb⟩
  refine ⟨b, one, fun B c D D' C Γ v x δ M T T' α α' wide bears m t t' width big slim off apart oC oΓ pos => ?_⟩
  have amp (d) : (B.div c D d).Ample := fun k => ((Nat.cast_pos.2 (NeZero.pos n)).trans_le (wide k)).trans_le (Divisor.deg_le (B.le_div c D d) k)
  have amp' (d) : (B.div c (D + poles n (μ.Φ M.width)) d).Ample := fun k => (amp d k).trans_le (by simpa using μ.nonneg (M.width_pos · |>.le) k)
  have alg {T} (m : T ∈ μ.var.frames) := μ.framed.algebraic (μ.var.subset m)
  have fits {T} (m : T ∈ μ.var.frames) (w : 1 ≤ T.width) : μ.V.Fits T α := ⟨μ.var.subset m, slim.1, (bound_smul_peak_le_one_of_slim slim).trans w⟩
  simp only [Set.disjoint_union_right] at off apart
  obtain ⟨U₁, s₁, c₁, oC⟩ := On.exists_countable oC; obtain ⟨U₂, s₂, c₂, oΓ⟩ := On.exists_countable oΓ
  obtain ⟨U, u, d₁, d₂, other, l₁, l₂, l, l'⟩ : ∃ U : Set Site, U.Countable ∧ Disjoint (B.E c).sites U ∧ Disjoint U M.sites ∧ (B.E !c).sites ∪ (S !c)ᶜ ⊆ U ∧
      U₁ ⊆ U ∧ U₂ ⊆ U ∧ T.sites ⊆ U ∧ T'.sites ⊆ U := by
    refine ⟨_ ∪ (U₁ ∪ U₂ ∪ (T.sites ∪ T'.sites)), (B.countable.mono (B.subset !c)).union ((c₁.union c₂).union (T.countable.union T'.countable)),
      ((B.disjoint c).mono_left le_sup_left).union_right (Disjoint.mono_left (le_sup_left.trans (B.subset c)) (.union_right ?_ (off.2.1.union_right off.2.2))),
      (off.1.mono_left (B.subset _)).union_left (.union_left ?_ (apart.1.union_right apart.2).symm), le_sup_left, ?_⟩ <;> clear * - s₁ s₂ <;> grind
  have kC {N} := B.kept_const (N := N) (On.mono oC (s₁.trans (by simp +contextual [Set.subset_def])))
  have kΓ {N} := B.kept_const (N := N) (On.mono oΓ (s₂.trans (Set.compl_subset_compl.2 le_sup_left)))
  have kT {N T} (d : Disjoint B.sites (T : Frame K G μ.P).sites) := B.kept_const (N := N) (On.compl T.on_space d)
  let X (d) := C ⊓ T.space ⊓ (B.E !c).R (B.div (!c) D' d)
  let N (d) := X d ⊓ Γ ⊔ X d ⊓ (B.E !c).packedFrameDiagonal μ.φ.pt (B.div (!c) D' d) T' α'
  have oR (d) := On.mono ((B.E !c).on_R (B.div (!c) D' d)) (le_sup_left.trans other)
  have oX (d) : On U (X d) := (On U).inf ((On U).inf (On.mono oC l₁) (On.mono T.on_space l)) (oR d)
  have oT (d) := On.mono ((B.E !c).on_end_relation μ (D := B.div (!c) D' d) (ψ := α') (alg t') (B.off _ off.2.2)) (Set.union_subset (le_sup_left.trans other) l')
  have oN (d) : On U (N d) := (On U).sup ((On U).inf (oX d) (On.mono oΓ l₂)) ((On U).inf (oX d) (oT d))
  have le (d) : N d ≤ X d := sup_le inf_le_left inf_le_left
  have spread {R} (o : On Uᶜ R) (d) : R ⊓ N d = R ⊓ X d ⊓ Γ ⊔ R ⊓ X d ⊓ (B.E !c).packedFrameDiagonal μ.φ.pt (B.div (!c) D' d) T' α' := by
    rw [inf_assoc R, inf_assoc R]; exact Indep.inf_sup (On.indep_compl ((On U).inf (oX d) (On.mono oΓ l₂)) o).symm (On.indep_compl ((On U).inf (oX d) (oT d)) o).symm
  have r (D) := On.compl ((B.E c).on_R D) d₁.symm; have oM := On.compl M.on_space d₂
  have whole : B.whole c D D' (C ⊓ T.space ⊓ M.space) = fun d => (B.E c).R (B.div c D d) ⊓ M.space ⊓ X d := by funext; simp only [ScaledJetEmbedding.whole, X]; ac_rfl
  have after (D d) : B.null μ c D D' (C ⊓ T.space) Γ T T' α α' d = (B.E c).R (B.div c D d) ⊓ N d ⊔ (B.E c).packedFrameDiagonal μ.φ.pt (B.div c D d) T α ⊓ X d := by
    rw [spread (r _), ← inf_eq_right.2 (((B.E c).packedFrameDiagonal_le (alg t) (B.off c off.2.1)).trans inf_le_left)]; simp only [ScaledJetEmbedding.null, ScaledJetEmbedding.whole, X]; ac_rfl
  have mem := And.intro (M.D_le_left T α) (M.D_le_right T α)
  have oΔ := M.on_D T α
  have o₀ (d) : On (M.sites ∪ T.sites)ᶜ (C ⊓ (B.E !c).R (B.div (!c) D' d)) :=
    (On _).inf (On.mono oC (s₁.trans (by simp +contextual [Set.subset_def]))) (On.compl ((B.E !c).on_R _) (B.off _ (off.1.union_right off.2.1)).symm)
  rw [whole]
  refine (fun count => ⟨absorb B c (x := x) (C := X) (Γ := N) (T := fun _ => T) (ψ := α) wide bears.1 m u off.1 d₂ d₁ other (fun d _ => ⟨oX d, oN d, le d, alg t, l⟩) ((kC.both (kT off.2.1)).both (B.kept_R (!c) D'))
    (fun γ => B.kept_null μ c ((kC.both (kT off.2.1)).both (kT off.1)) ((((kC.both (kT off.2.1)).both (kT off.1)).both kΓ).either
      (kC.both (B.kept_const (On.compl oΔ (off.1.union_right off.2.1))))) (alg m) (alg t') off.1 off.2.2) (fun d w => ?_) count pos,
    fun d w => (count d w).mono fun _ h => h.2.2.trans_eq (by rw [after]; rfl)⟩) fun d w => ?_
  swap; rw [after]; exact sup_le_sup_left (inf_le_inf_right _ (bears.2.val_le _ (B.div_mono c _ w) slim t width (B.off c off.2.1))) _
  have fresh {D : Filling.Divisor n} (h : D.Ample) : ∃ A ∈ μ.V.frames, A.width = μ.framed.width (deg D) ∧ Disjoint (U ∪ M.sites) A.sites :=
    have ⟨A, m, w, d⟩ := μ.V.exists_tuple (ι := Unit) (u.union M.countable) fun _ => μ.framed.width_pos h
    ⟨_, m (), w (), d.mono_right (A.subset_sites ())⟩
  obtain ⟨F, f, wF, dF⟩ := fresh (amp d); obtain ⟨F', f', wF', dF'⟩ := fresh (amp' d)
  have thick := (Divisor.deg_le (B.div_mono c _ w)).trans bears.1
  have p := mul_pos (B.E c).rk_Q_pos μ.framed.degree_pos
  filter_upwards [Minors.Modules.thin_edge u l (fits t (width · |>.1)) (fits m big) d₂ f f' dF (dF'.mono_left le_sup_left) (by rw [wF', μ.width_add, wF]) (oX d) 1
    (div_pos pos p), μ.framed.thin_fits (amp d), μ.V.thin_fits (μ.var.subset m), Cell.thin_ne_zero] with γ near x y zero
  have s : (B.E c).R (B.div c D d) ⊓ M.space ⊓ X d ≤ C ⊓ T.space ⊓ M.space := le_inf (inf_le_of_right_le inf_le_left) (inf_le_of_left_le inf_le_right)
  have eq : B.null μ c D D' (C ⊓ T.space ⊓ M.space) (C ⊓ T.space ⊓ M.space ⊓ Γ ⊔ C ⊓ M.D T α) M T' γ α' d =
      (B.E c).R (B.div c D d) ⊓ M.space ⊓ N d ⊔ (B.E c).R (B.div c D d) ⊓ (C ⊓ (B.E !c).R (B.div (!c) D' d) ⊓ M.D T α) ⊔ (B.E c).packedFrameDiagonal μ.φ.pt (B.div c D d) M γ ⊓ (X d ⊓ M.space) := by
    have o := On.mono oC (T := B.sitesᶜ) (s₁.trans (by simp +contextual [Set.subset_def]))
    have i {Z : K.Sub Unit} (h : On B.sitesᶜ Z) := On.indep_compl ((On _).inf (B.on_R c (B.div c D d)) (B.on_R (!c) (B.div (!c) D' d))) h
    have k : B.whole c D D' (C ⊓ T.space ⊓ M.space) d ⊓ (C ⊓ T.space ⊓ M.space ⊓ Γ ⊔ C ⊓ M.D T α) = _ := .trans (by
      rw [ScaledJetEmbedding.whole, inf_comm (C ⊓ _ ⊓ _), ← inf_assoc, inf_assoc _ (C ⊓ _ ⊓ _)]
      exact congrArg _ (inf_eq_right.2 (sup_le inf_le_left (le_inf (inf_le_inf_left _ mem.2) (inf_le_of_right_le mem.1)))))
      (Indep.inf_sup (i ((On _).inf ((On _).inf ((On _).inf o (On.compl T.on_space off.2.1)) (On.compl M.on_space off.1)) (On.mono oΓ (s₂.trans (Set.compl_subset_compl.2 le_sup_left)))))
        (i ((On _).inf o (On.compl oΔ (off.1.union_right off.2.1)))))
    rw [ScaledJetEmbedding.null, k, spread ((On _).inf (r _) oM)]
    conv_rhs => rw [← inf_eq_right.2 (((B.E c).packedFrameDiagonal_le (alg m) (B.off c off.1)).trans inf_le_left)]
    simp only [ScaledJetEmbedding.whole, X]; ac_rfl
  refine ⟨(congrFun whole d).le.trans' (sup_le inf_le_left (sup_le inf_le_left inf_le_left)), by rw [eq]; gcongr; exacts [inf_le_right, inf_le_left], ?_⟩
  have o₁ := (On _).inf (On.inr M.on_space) (On.inl (oN d))
  have o₂ := (On (U ∪ M.sites)).inf (On.inl ((On _).inf (On.mono oC l₁) (oR d))) (On.mono oΔ (Set.union_subset le_sup_right (le_sup_of_le_left l)))
  have q := mul_pos M.unit_pos (Cell.area_pos.2 zero)
  rw [eq, after, inf_assoc _ M.space, inf_assoc _ M.space, ← Indep.inf_sup (On.indep ((B.E c).on_R _) o₁ (d₁.union_right (B.off c off.1)))
      (On.indep ((B.E c).on_R _) o₂ (d₁.union_right (B.off c off.1))), inf_comm M.space (X d),
    (B.E c).corank μ (thick.trans' fun k => by simpa using μ.nonneg (M.width_pos · |>.le) k) x y f wF le_sup_right (d₁.union_right (B.off c off.1)) dF
      ((On _).inf (On.inl (oX d)) (On.inr M.on_space)) ((On _).sup o₁ o₂) (sup_le (by grw [le, inf_comm])
        (le_inf ((inf_le_inf_left _ mem.2).trans (inf_right_comm ..).le) (inf_le_of_right_le mem.1))),
    (B.E c).corank μ thick ⟨amp' d, slim.1, (bound_smul_peak_le_one_of_slim slim).trans (big.trans (by rw [μ.width_add]; exact le_add_of_nonneg_left (μ.framed.width_pos (amp d) · |>.le)))⟩
      (fits t (width · |>.1)) f' wF' l d₁ (dF'.mono_left le_sup_left) (oX d) (oN d) (le d),
    ← div_le_iff₀ q, mul_div_assoc, div_div, ← le_div_iff₀' p, add_div, mul_div_cancel_left₀ _ p.ne']
  have := sub_le_iff_le_add'.1 ((le_abs_self _).trans (near _ (oN d)).le)
  rw [Cell.about_one] at this
  refine le_trans (div_le_div_of_nonneg_right ?_ (mul_pos F.unit_pos q).le) this
  have := le d
  rw [show X d = C ⊓ (B.E !c).R (B.div (!c) D' d) ⊓ T.space from inf_right_comm ..] at this ⊢
  exact excess_inf_sup_le_of_indep this mem.1 mem.2 (Frame.D_le_right ..) (On.indep_compl oΔ (o₀ d))
    (On.indep (F.on_D M γ) ((On _).inf (On.mono oC l₁) (oR d)) ((dF.mono_left le_sup_left).union_right d₂).symm)

end SteinbergForms.Crossing.Diagonal
