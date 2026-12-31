import Gln.GaussianModel.SteinbergRankThree.Surface.Jets
noncomputable section
namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Profile G} {A B X Y Z : Ω.Sub ι} {U : Level G} {ε : ℝ}

section
omit [IsRich Ω]

theorem const_Γ (T) (A : Ω.Sub ι) : v.const (v.Γ T A) := by rw [Γ, sSup_eq_iSup']; exact v.const.closed.iSup_mem fun Y => Y.2.const

theorem Γ_le (T) (A : Ω.Sub ι) : v.Γ T A ≤ T.space.pow ι := by rw [Γ]; exact sSup_le fun _ => IsSection.le

variable {v} in
theorem IsSection.le_Γ (h : v.IsSection T Y A) : Y ≤ v.Γ T A := by rw [Γ]; exact le_sSup h

@[gcongr] theorem Γ_mono (T) (l : A ≤ B) : v.Γ T A ≤ v.Γ T B := by rw [Γ]; exact sSup_le fun _ h => (IsSection.mono h l).le_Γ

theorem Γ_move (g) (T : Frame Ω G P) (A : Ω.Sub ι) : v.Γ (T.move g) (perm g A) = perm g (v.Γ T A) := by
  have h (g) (T : Frame Ω G P) (A : Ω.Sub ι) : v.Γ T A ≤ perm g⁻¹ (v.Γ (T.move g) (perm g A)) := by
    rw [Γ]; exact sSup_le fun _ h => by simpa using (perm g⁻¹).mono (IsSection.perm h g).le_Γ
  exact le_antisymm (by simpa using h g⁻¹ (T.move g) (perm g A)) (by simpa using (perm g).mono (h g T A))

theorem on_Γ {R : Set Site} (T : Frame Ω G P) (o : On R A) : On (T.sites ∪ R) (v.Γ T A) :=
  let ⟨N, s, c, h⟩ := o
  ⟨T.sites ∪ N, by gcongr, T.countable.union c, fun g f => by
    rw [← v.Γ_move, T.move_eq_self fun s k => f s (.inl k), h g fun s k => f s (.inr k)]⟩

@[simp] theorem deficit_move (g) (T : Frame Ω G P) (A : Ω.Sub ι) : v.deficit (T.move g) (perm g A) = v.deficit T A := by simp [deficit, Γ_move]

end

section
variable (m : T ∈ v.frames)
include m

theorem Γ_le_jets (e : S.Fits T E) (a : v.dom T A) : v.Γ T A ≤ v.jets T E A := by rw [Γ]; exact sSup_le fun _ h => IsSection.le_jets h m e a

theorem isSection_of_le_jets (e : S.Fits T E) (z : E ≠ 0) (a : v.dom T A) (c : v.const Y) (l : Y ≤ v.jets T E A) : v.IsSection T Y A := by
  refine ⟨c, l.trans (v.jets_le ..), fun p => ?_⟩
  obtain ⟨g, z⟩ := DFunLike.ne_iff.1 z
  filter_upwards [v.thin_dist_jets m a p, S.thin_fits e.mem, thin_le_profile (ψ := E.about g⁻¹) (by simpa using Divisor.apply_pos.2 z)] with α h f k
  have i : α.about g ≤ E := Divisor.le_def.2 fun u => by simpa using Divisor.le_def.1 k (u * g⁻¹)
  have j := l.trans (le_sup_left.trans (v.jets_of_le m e a i).ge)
  rw [← v.act_jets m f a (e.mono i), ← v.act_const g c, PartialRankEmbedding.le_iff _ (v.const_le c) (v.field_jets m f a)] at j
  grw [j, excess_le_dist₂, h]

theorem isSection_Γ (a : v.dom T A) : v.IsSection T (v.Γ T A) A :=
  let ⟨_, z, e⟩ := (thin_ne_zero.and (S.thin_fits (v.subset m))).exists
  v.isSection_of_le_jets m e z a (v.const_Γ ..) (v.Γ_le_jets m e a)

theorem le_Γ_iff (e : S.Fits T E) (z : E ≠ 0) (a : v.dom T A) (c : v.const Y) : Y ≤ v.Γ T A ↔ Y ≤ v.jets T E A :=
  ⟨(·.trans (v.Γ_le_jets m e a)), fun l => (v.isSection_of_le_jets m e z a c l).le_Γ⟩

theorem Γ_inf (a : v.dom T A) (b : v.dom T B) : v.Γ T (A ⊓ B) = v.Γ T A ⊓ v.Γ T B :=
  (le_inf (v.Γ_mono T inf_le_left) (v.Γ_mono T inf_le_right)).antisymm ((v.isSection_Γ m a).inf (v.isSection_Γ m b) a.2 b.2).le_Γ

theorem map_Γ_le (a : v.dom T A) (f : Mat ι κ) : (v.Γ T A).map f ≤ v.Γ T (A.map f) := ((v.isSection_Γ m a).map f).le_Γ

theorem Γ_comap (a : v.dom T A) (f : Mat κ ι) : v.Γ T (A.comap f) = (v.Γ T A).comap f ⊓ T.space.pow κ :=
  (le_inf (map_le_iff.1 ((v.map_Γ_le m (Class.comap _ a) f).trans (v.Γ_mono T (map_le_iff.2 le_rfl)))) (v.Γ_le ..)).antisymm
    ((v.isSection_Γ m a).comap m a.2 f).le_Γ

theorem Γ_const (c : v.const X) (o : On T.sitesᶜ X) : v.Γ T X = X ⊓ T.space.pow ι :=
  .symm <| eq_of_le_of_rk_le (v.isSection_const m c).le_Γ <| by
    rw [rk_inf_pow (Frame.off_indep_space o), mul_comm]; exact (v.isSection_Γ m (v.dom_const c o)).rk_le m o

theorem Γ_prod {B : Ω.Sub κ} (a : v.dom T A) (b : v.dom T B) : v.Γ T (A.prod B) = (v.Γ T A).prod (v.Γ T B) := by
  rw [Lin.Sub.prod, v.Γ_inf m (Class.comap _ a) (Class.comap _ b), v.Γ_comap m a, v.Γ_comap m b, ← inf_inf_distrib_right, Lin.Sub.pow_sum]
  exact inf_eq_left.2 (Lin.Sub.prod_mono (v.Γ_le ..) (v.Γ_le ..))

theorem Γ_finsetInf {I : Type*} (s : Finset I) {A : I → Ω.Sub ι} (a : ∀ i, v.dom T (A i)) :
    v.Γ T (s.inf A) = (s.inf fun i => v.Γ T (A i)) ⊓ T.space.pow ι := by
  induction s using Finset.cons_induction with
  | empty => simp [v.Γ_const m]
  | cons i s _ h => rw [Finset.inf_cons, Finset.inf_cons, v.Γ_inf m (a i) (Class.finsetInf _ fun i _ => a i), h, inf_assoc]

theorem Γ_pi {A : κ → Ω.Sub ι} (a : ∀ k, v.dom T (A k)) : v.Γ T (pi A) = pi fun k => v.Γ T (A k) := by
  rw [Lin.Sub.pi, inter, v.Γ_finsetInf m _ fun k => Class.comap _ (a k)]
  ext x
  have (k) (h : (fun i => x (k, i)) ∈ v.Γ T (A k)) := mem_pow.1 (v.Γ_le T _ h)
  simp only [v.Γ_comap m (a _), Lin.Sub.mem_inf, mem_finsetInf, Lin.Sub.mem_pi, mem_pow, Finset.mem_univ, true_imp_iff, Lin.Sub.mem_comap, Mat.pull_app]
  exact ⟨fun h k => (h.1 k).1, fun h => ⟨fun k => ⟨h k, fun i => this _ (h _) _⟩, fun i => this _ (h _) _⟩⟩

theorem Γ_pow {Q : Ω.Sub Unit} (a : v.dom T Q) : v.Γ T (Q.pow ι) = (v.Γ T Q).pow ι := by
  refine le_antisymm (fun x h => mem_pow.2 fun i => ?_) (v.isSection_Γ m a).pow.le_Γ
  have l : Q.pow ι ≤ Q.comap (.pull fun _ => i) := fun _ k => by simpa using mem_pow.1 k i
  simpa using (Lin.Sub.mem_inf.1 ((v.Γ_comap m a _).le (v.Γ_mono T l h))).1

theorem Γ_K (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (f : S.Fits T ψ) (f' : S.Fits T' ψ) :
    v.Γ T (T'.K v.pt ψ) = T.D T' ψ := by
  have k := v.dom_K m' d
  have c := v.const_Γ T (T'.K v.pt ψ)
  refine le_antisymm ((v.le_D_iff m m' d f f' c).2 fun A B i => ?_) (v.isSection_D m m' d f f').le_Γ
  have l := v.Γ_mono T (T'.K_le v.pt ψ)
  rw [v.Γ_const m (v.const_space m') (On.compl T'.on_space d), Lin.Sub.pow_unit, inf_comm] at l
  obtain rfl | z := eq_or_ne B 0
  · exact le_sup_of_le_right (by rwa [T'.K_zero])
  obtain ⟨y, z⟩ := DFunLike.ne_iff.1 z
  have w : A.peak ≤ ψ.peak := Divisor.peak_le.2 fun u => (A.nonneg u).eq_or_lt.elim (· ▸ ψ.peak_nonneg) fun p => by
    linarith [i u y p (Divisor.apply_pos.2 z), B.nonneg y, ψ.le_peak (y * u⁻¹)]
  obtain ⟨n, φ, g, s, e⟩ := A.exists_sup_about S.nhd_mem
  have h : v.Γ T (T'.K v.pt ψ) ≤ T'.K v.pt B ⊔ (T.K v.pt A).pow _ := by
    refine e ▸ Finset.sup_induction (p := fun A => v.Γ T (T'.K v.pt ψ) ≤ T'.K v.pt B ⊔ (T.K v.pt A).pow _)
      (le_sup_of_le_right ((v.Γ_le ..).trans (Lin.Sub.pow_mono (T.K_zero _).ge))) (fun _ a _ b => ?_) fun j h => ?_
    · rw [T.K_sup, sup_pow_inf (Frame.off_indep_K _ _ (k B).2) (Frame.off_indep_K _ _ (k B).2)]; exact le_inf a b
    have t : S.Fits T (φ j) := ⟨f.mem, (s j).1, (mul_le_mul_of_nonneg_left ((s j).2.trans w) S.bound_pos.le).trans f.wide⟩
    have D := v.const_D m m' d f f'
    have u := (v.act (g j)).mono (v.const_le c) (v.field_jets m t (k ψ)) (v.Γ_le_jets m t (k ψ))
    rw [v.jets_K m t m' d f f', PHom.map_sup _ (v.const_le D) (v.field_K m _), v.act_const _ c, v.act_const _ D, v.act_K _ m, T.K_smul] at u
    grw [u, T.D_le_box T' v.pt (i.mono le_rfl ((Finset.le_sup (f := fun i => (φ i).about (g i)) h).trans e.le) le_rfl), Lin.Sub.pow_unit]
    exact sup_le (sup_le (le_sup_of_le_right inf_le_left) (le_sup_of_le_left inf_le_right)) le_sup_right
  refine (le_inf h l).trans_eq ?_
  rw [Lin.Sub.pow_unit, ← inf_assoc, sup_comm, sup_inf_assoc_of_le _ (T.K_le ..), sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans (T'.K_le ..)),
    sup_comm, Frame.box, inf_comm T.space]

theorem rk_Γ_le (a : v.dom T A) : rk (v.Γ T A) ≤ rk T.space * rk A := (v.isSection_Γ m a).rk_le m a.2

theorem deficit_nonneg (a : v.dom T A) : 0 ≤ v.deficit T A := sub_nonneg.2 ((div_le_iff₀' T.rk_pos).2 (v.rk_Γ_le m a))

theorem deficit_const (c : v.const X) (o : On T.sitesᶜ X) : v.deficit T X = 0 := by
  rw [deficit, v.Γ_const m c o, rk_inf_pow (Frame.off_indep_space o), mul_div_cancel_right₀ _ T.rk_pos.ne', sub_self]

theorem deficit_sup_inf (a : v.dom T A) (b : v.dom T B) : v.deficit T (A ⊔ B) + v.deficit T (A ⊓ B) ≤ v.deficit T A + v.deficit T B := by
  have h := (rk_sup_add_inf (v.Γ T A) (v.Γ T B)).ge
  grw [sup_le (v.Γ_mono T le_sup_left) (v.Γ_mono T le_sup_right), ← v.Γ_inf m a b] at h
  have := div_le_div_of_nonneg_right h T.rk_pos.le
  simp only [deficit, add_div] at this ⊢; linarith [rk_sup_add_inf A B]

theorem deficit_exact (a : v.dom T A) (f : Mat ι κ) : v.deficit T (A ⊓ ker f) + v.deficit T (A.map f) ≤ v.deficit T A := by
  have e : v.Γ T (A ⊓ ker f) = v.Γ T A ⊓ ker f := by
    rw [v.Γ_inf m a (by in_class), v.Γ_const m (X := ker f) (by in_class) (by in_class), ← inf_assoc, inf_eq_left.2 (inf_le_left.trans (v.Γ_le ..))]
  have h := (rk_exact f (v.Γ T A)).ge
  grw [v.map_Γ_le m a, ← e] at h
  have := div_le_div_of_nonneg_right h T.rk_pos.le
  simp only [deficit, add_div] at this ⊢; linarith [rk_exact f A]

theorem deficit_comap_le (a : v.dom T A) (f : Mat κ ι) : v.deficit T (A.comap f) ≤ v.deficit T A := by
  have h := (((v.isSection_const m (Class.top _)).map f).sup (v.isSection_Γ m a)).rk_le m (Class.sup _ (Class.map _ (Class.top _)) a.2)
  have k := excess_comap_eq f (T.space.pow κ) (v.Γ T A)
  rw [top_inf_eq] at h
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm, ← v.Γ_comap m a, exc, rk_pow] at k
  refine le_of_mul_le_mul_left ?_ T.rk_pos
  simp only [deficit, mul_sub, mul_div_cancel₀ _ T.rk_pos.ne', rk_comap, exc]; linarith

end

theorem exc_jets_sections_le (s : tsupport E ⊆ S.nhd) : ∃ C w, ∀ T ∈ v.frames, w ≤ T.width → ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι}, v.dom T A →
    exc (v.jets T E A) (v.Γ T A ⊔ (T.K v.pt E).pow ι) ≤ C * T.unit * v.deficit T A := by
  obtain ⟨C, -, w, h⟩ := v.exists_le_excess_grid s
  refine ⟨C, w, fun T m l ι _ A a => ?_⟩
  obtain ⟨e, h⟩ := h T m l
  replace h := h (v.isSection_Γ m a) a
  rw [exc] at h
  rw [excess_of_ge₂ (sup_le (v.Γ_le_jets m e a) (v.K_le_jets ..)), v.rk_jets m e a, deficit]; linarith

omit [IsRich Ω] in
theorem deficit_le_of_disjoint {R : Set Site} {C : ℝ} (c : R.Countable) (h : ∀ T ∈ v.frames, Disjoint T.sites R → v.deficit T A ≤ C / T.width) :
    ∀ T ∈ v.frames, On T.sitesᶜ A → v.deficit T A ≤ C / T.width := fun T m ⟨N, s, n, o⟩ => by
  obtain ⟨g, f, d⟩ := exists_copy n T.countable c (Set.subset_compl_iff_disjoint_right.1 s)
  rw [← v.deficit_move g, o g f]
  exact h _ (v.move_mem m _) d.symm

omit [IsRich Ω] in
theorem deficit_le_of_off {B : Ω.Sub κ} {C : ℝ} (h : ∀ T ∈ v.frames, On T.sitesᶜ B → v.deficit T A ≤ C / T.width) :
    ∀ T ∈ v.frames, On T.sitesᶜ A → v.deficit T A ≤ C / T.width :=
  let ⟨_, _, c, o⟩ := On.exists_countable (on_univ B)
  v.deficit_le_of_disjoint c fun T m d => h T m (On.compl o d)

def BoundedDeficitClass : Class Ω where
  Mem A := v.field A ∧ ∃ C, ∀ T ∈ v.frames, On T.sitesᶜ A → v.deficit T A ≤ C / T.width
  top := ⟨Class.top _, 0, fun T m o => by simp [v.deficit_const m]⟩
  inf {_ _ A B} := fun ⟨a, C, h⟩ ⟨b, D, k⟩ => ⟨Class.inf _ a b, C + D, v.deficit_le_of_off (B := A.prod B) fun T m o => by
    have x : v.dom T A := ⟨a, by simpa using Class.map _ (f := .fst) o⟩
    have y : v.dom T B := ⟨b, by simpa using Class.map _ (f := .snd) o⟩
    linarith [v.deficit_sup_inf m x y, v.deficit_nonneg m (Class.sup _ x y), h T m x.2, k T m y.2, add_div C D T.width]⟩
  map {_ _ _ _ f A} := fun ⟨a, C, h⟩ => ⟨Class.map _ a, C, v.deficit_le_of_off (B := A) fun T m o => by
    have x : v.dom T A := ⟨a, o⟩
    linarith [v.deficit_exact m x f, v.deficit_nonneg m (A := A ⊓ ker f) (by in_class), h T m o]⟩
  comap := fun ⟨a, C, h⟩ => ⟨Class.comap _ a, C, v.deficit_le_of_off fun T m o => (v.deficit_comap_le m ⟨a, o⟩ _).trans (h T m o)⟩

theorem boundedDeficitClass_const (c : v.const X) : v.BoundedDeficitClass X := ⟨v.const_le c, 0, fun T m o => by simp [v.deficit_const m c o]⟩

theorem boundedDeficitClass_kernel (m : T ∈ v.frames) (f : S.Fits T ψ) : v.BoundedDeficitClass (T.K v.pt ψ) := by
  obtain ⟨C, h⟩ := S.exists_le_rk_D f
  refine ⟨v.field_K m ψ, max C T.width, v.deficit_le_of_disjoint T.countable fun T' m' d => ?_⟩
  have := T'.width_pos
  obtain l | l := le_total T.width T'.width
  · grw [← le_max_left, deficit, v.Γ_K m' m d (f.of_width_le (v.subset m') l) f, sub_le_comm, le_div_iff₀ T'.rk_pos, h T' (v.subset m') d]
  · grw [← le_max_right, ← l, div_self this.ne', ← rk_le_one (T.K v.pt ψ)]
    exact sub_le_self _ (div_nonneg (rk_nonneg _) (rk_nonneg _))

theorem boundedDeficitClass_perm (a : v.BoundedDeficitClass A) (g) : v.BoundedDeficitClass (perm g A) := by
  refine ⟨v.field.perm_mem g a.1, a.2.imp fun C h T m o => ?_⟩
  rw [← v.deficit_move g⁻¹, perm_inv_perm]
  exact h _ (v.move_mem m _) (by simpa [Equiv.image_compl] using On.image o g⁻¹)

theorem exists_boundedDeficitClass_dist_lt (a : v.field A) (p : 0 < ε) : ∃ B, v.BoundedDeficitClass B ∧ dist A B < ε :=
  let ⟨_, _, _, _, h, c, d⟩ := v.exists_expr_fits a univ_mem p
  ⟨_, Class.relImage _ (v.boundedDeficitClass_const c) (Class.pi _ fun i => v.boundedDeficitClass_kernel (h i).1 (h i).2.1), d⟩

end SteinbergRankThree.Surface.Var
