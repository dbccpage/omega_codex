import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.StarFrame

noncomputable section
namespace SteinbergForms.Minors.Modules
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Stars

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P J E : Type} [MulAction G P] [Fintype J] [Fintype E]
  {T M Z : Frame Ω G P} {L : J → Frame Ω G P} {ψ : Cell G} {ε : ℝ} {R : Set Site} {j : Option J} {A A' B B' : Ω.Sub Unit}

theorem Plain.inner {ι : Type} {T : Factors Ω ι} {i} (o : On (T.sites i) A) : Plain T (T.space i ⊓ A) := .of fun j => (eq_or_ne i j).imp
  (fun e : i = j => e ▸ inf_le_left) fun n => On.mono (Class.inf _ (T.on i) o) (T.disjoint n).subset_compl_right

theorem excess_finsetInf_le₁₁ {I : Type*} {s : Finset I} {X : I → Ω.Sub Unit} (l : A ≤ B) (h : ∀ i ∈ s, exc A (X i) ≤ ε) : exc A (B ⊓ s.inf X) ≤ #s * ε := by
  induction s using cons_induction with
  | empty => simp [excess_eq_zero₂.2 l]
  | cons i s n k => rw [forall_mem_cons] at h; grw [inf_cons, inf_left_comm, excess_inf_le₂, k h.2, h.1, card_cons]; push_cast; linarith

theorem inf_sup_le_of_indep (a : Indep A B) (b : Indep A' B) : A ⊓ (A' ⊔ B) ≤ A ⊓ A' ⊔ B := by
  have := inf_sup_pow a b
  rw [Lin.Sub.pow_unit] at this; exact this ▸ inf_le_inf_right _ le_sup_left

theorem tendsto_conj (g : G) : Tendsto (fun A : Cell G => (g⁻¹ • A).about g) G.thin G.thin := by
  refine Cell.tendsto_thin (fun V v => (Cell.thin_support (Continuous.tendsto' (f := fun u : G => g⁻¹ * u * g) (by fun_prop) 1 1 (by simp) v)).mono
    fun A h u m => ?_) (by simpa using Cell.tendsto_peak_thin) (by simpa [← Cell.peak_pos] using Cell.thin_ne_zero (G := G))
  rw [Cell.supp_about_eq, Cell.supp_translate_eq] at m
  simpa [mul_assoc] using h m

variable [Complete Ω] [IsRich Ω] {S : Variety Ω G P}

theorem excess_le_of_copy {U : Frame Ω G P} (c : M.IsCopy U) (m : Disjoint Z.sites M.sites) (u : Disjoint Z.sites U.sites)
    (a : Frame.Same (fun _ : Unit => M) (fun _ => U) Z.sites A A') (b : Frame.Same (fun _ : Unit => M) (fun _ => U) Z.sites B B') (l : A ≤ M.space)
    (l' : A' ≤ U.space) (h : exc A B ≤ ε * M.unit) : exc A' B' ≤ ε * U.unit := by
  have := Frame.AreCopies.excess_div_prod_unit_eq ⟨fun _ => c, Subsingleton.pairwise, Subsingleton.pairwise, Z.countable, fun _ => ⟨m, u⟩⟩ a b (by simpa) (by simpa)
  rw [Fintype.prod_unique, Fintype.prod_unique] at this
  rwa [← div_le_iff₀ U.unit_pos, this, div_le_iff₀ M.unit_pos]

section
theorem corank_copy [S.Smooth] {U : Frame Ω G P} (m : M ∈ S.frames) (u : U ∈ S.full.frames) (w : U.width = M.width) (a : Disjoint Z.sites M.sites)
    (b : Disjoint Z.sites U.sites) : exc (Z.space ⊓ U.space) (U.D Z ψ) / U.unit = exc (Z.space ⊓ M.space) (M.D Z ψ) / M.unit := by
  obtain ⟨N, n, c⟩ := u
  replace c := (isCopy m n (c.width.symm.trans w)).trans c
  have k {M U : Frame Ω G P} (c : M.IsCopy U) (a : Disjoint Z.sites M.sites) (b : Disjoint Z.sites U.sites) :
      exc (Z.space ⊓ U.space) (U.D Z ψ) / U.unit ≤ exc (Z.space ⊓ M.space) (M.D Z ψ) / M.unit :=
    (div_le_iff₀ U.unit_pos).2 (excess_le_of_copy c a b (.inf (.const Z.on_space) (.term () .space)) (same_D le_rfl () ψ) inf_le_right inf_le_right
      (div_mul_cancel₀ _ M.unit_pos.ne').ge)
  exact (k c a b).antisymm (k c.symm b a)

variable (f : S.IsFamily (Option.elim' T L)) (off : ∀ j, Disjoint Z.sites (Option.elim' T L j).sites) (m : Disjoint Z.sites M.sites)
  (fit : S.bound • ψ.peak ≤ (Option.elim' T L j).width) (p : 0 < ε)
include f off m fit p

theorem exists_into : ∃ (cells : Finset (Cell G)) (n : ℝ), ∀ α U δ, M.IsCopy U → Disjoint Z.sites U.sites → Inside S T L α U cells δ →
    exc (T.space ⊓ spaces L ⊓ (Option.elim' T L j).D Z ψ) (U.D Z ψ ⊔ starRelations T L α) ≤ (ε + n * δ) * U.unit := by
  classical
  obtain ⟨s, near⟩ := exists_small_boxes m ψ.star S.nhd_mem (mul_pos p M.unit_pos)
  refine ⟨insert 0 (s.image (·.1.2.2)), 1 + 2 * #s, fun α U δ c d h => ?_⟩
  obtain ⟨ot, oz, ok⟩ := on_star (off · |>.subset_compl_left) α
  have i {A B : Ω.Sub Unit} (a : On Z.sitesᶜ A) (b : On Z.sites B) := (On.indep_compl b a).symm
  have ou := On.mono U.on_space d.subset_compl_left
  have spans := (h.near j S.nonempty.some 0 (by simp) (S.fits_zero (f.mem j))).2
  rw [Frame.K_zero, Frame.K_zero] at spans
  set V := Option.elim' T L j; set t := T.space ⊓ spaces L; set z := starRelations T L α
  have a : exc (t ⊓ V.D Z ψ) (Z.space ⊓ U.space ⊔ z) ≤ δ * U.unit := le_trans (excess_mono₃ (by grw [V.D_le, inf_assoc t]) <| by
    rw [(i ou Z.on_space).sup_inf (i oz Z.on_space)]; order) ((excess_inf_right_le _ _ Z.space).trans spans)
  rw [Frame.D_star] at near
  replace near := excess_le_of_copy (A' := Z.space ⊓ U.space ⊓ s.inf fun p => Z.box U p.1.1 p.1.2.1 p.1.2.2) c m d
    (.inf (.inf (.const Z.on_space) (.term () .space)) (.finsetInf fun p _ => .sup (.inf (.const (Z.on_K ..)) (.term () .space))
      (.inf (.const Z.on_space) (.term () (.K ..))))) (same_D le_rfl () ψ) (inf_le_of_left_le inf_le_right) (inf_le_of_left_le inf_le_right) near
  have b := excess_finsetInf_le₁₁ (s := s) (X := fun p => Z.box U p.1.1 p.1.2.1 p.1.2.2) (ε := δ * U.unit + δ * U.unit)
      (inf_le_left (a := Z.space ⊓ U.space) (b := t ⊓ V.D Z ψ ⊔ z)) fun ⟨⟨x, A, B⟩, g, small, l⟩ mem => by
    have k := (h.near j x B (mem_insert_of_mem (mem_image_of_mem _ mem))
      ⟨f.mem j, small, (smul_le_smul_of_nonneg_left (l.trans_eq ψ.peak_star) S.bound_pos.le).trans fit⟩).2
    have lo : t ⊓ V.D Z ψ ≤ _ := (inf_le_inf_left _ ((V.D_le_box Z x (inGraphs_star.1 g)).trans (sup_le_sup inf_le_left inf_le_right))).trans
      (inf_sup_le_of_indep (i ot (Z.on_K x A)) (i (ok ..) (Z.on_K x A)))
    have hi := inf_sup_le_of_indep (i ou (Z.on_K x A)) (i (Class.sup _ oz (On.mono (U.on_K x B) d.subset_compl_left)) (Z.on_K x A))
    rw [← inf_sup_assoc_of_le _ (U.K_le ..)] at hi
    have box : Z.space ⊓ U.space ⊓ (Z.K x A ⊔ U.K x B) ≤ Z.box U x A B := by
      rw [inf_assoc, ← inf_sup_assoc_of_le _ (U.K_le ..), sup_comm, ← inf_sup_assoc_of_le _ (inf_le_of_right_le (Z.K_le ..)), Frame.box]; order
    grw [excess_le_add_inf₂ inf_le_left (Z.K x A ⊔ U.K x B), excess_eq_zero₂.2 box, add_zero]
    refine (excess_le_add_inf₂ (inf_le_of_left_le inf_le_right) (z ⊔ U.K x B ⊔ Z.K x A) _).trans (add_le_add ?_ ?_)
    · exact le_trans (excess_mono₃ (by order) (by order)) ((excess_sup_right_le _ _ (Z.K x A ⊔ z)).trans k)
    exact le_trans (excess_mono₃ (by order) (by order)) ((excess_sup_right_le _ ⊥ (Z.K x A ⊔ U.K x B)).trans ((excess_bot₂ _).trans_le h.rk_le))
  have e := excess_le_add_inf₂ (le_sup_left (a := t ⊓ V.D Z ψ) (b := z)) (Z.space ⊓ U.space ⊔ z) (U.D Z ψ ⊔ z)
  grw [← inf_sup_assoc_of_le _ le_sup_right, excess_sup_right_le, inf_comm (_ ⊔ z), (excess_triangle₄ ..).trans (add_le_add b near)] at e
  linarith

theorem exists_onto [S.Smooth] [Tight S] (z : Z ∈ S.frames ∧ S.Small ψ ∧ S.bound • ψ.peak ≤ Z.width) (mem : M ∈ S.frames) (w : M.width = T.width + ∑ j, (L j).width) :
    ∃ (cells : Finset (Cell G)) (n : ℝ), ∀ᶠ α in Filter.pi fun _ : J => G.thin, ∀ U δ, M.IsCopy U → Disjoint Z.sites U.sites → Inside S T L α U cells δ →
      exc (U.D Z ψ) ((Option.elim' T L j).D Z ψ ⊔ starRelations T L α) ≤ (ε + n * δ) * U.unit := by
  obtain ⟨N, k, e, far, tree⟩ := Tight.tree j (f.cons z.1 off) z.2.1 fit z.2.2
  obtain ⟨cells, n, into⟩ := exists_into f off m fit (half_pos p)
  refine ⟨cells, n + 1, (tree _ (half_pos p)).mono fun α tree U δ c d h => ?_⟩
  replace into := into α U δ c d h
  rw [← h.unit, add_mul, ← corank_copy k ⟨M, mem, c⟩ (c.width.trans (w.trans e.symm)) far d, div_mul_cancel₀ _ U.unit_pos.ne'] at tree
  let F : Tuple Ω G P _ := ⟨_, f.sites⟩
  have cuts : Cuts (factors F) (T.space ⊓ spaces L) := .inf (.frame (factors F) none) (.finsetInf fun j _ => .frame (factors F) (some j))
  have cut := cuts.excess_inf_sup_le (X := (Option.elim' T L j).D Z ψ) (Y := starRelations T L α) (.D (.inl ⟨j, rfl⟩) (.inr (Set.disjoint_iUnion_right.2 off)) ψ)
    (.finsetSup fun i _ => .D (.inl ⟨none, rfl⟩) (.inl ⟨some i, rfl⟩) _) (U.D Z ψ ⊔ starRelations T L α)
  obtain ⟨le, -, meet, -⟩ := h; have sub := U.D_le_left Z ψ; have sub' := U.D_le_right Z ψ
  generalize T.space ⊓ spaces L = t, starRelations T L α = r, (Option.elim' T L j).D Z ψ = A, U.D Z ψ = B at tree into cut le meet sub sub' ⊢
  rw [excess_eq_zero₂.2 (le_sup_of_le_right inf_le_right : t ⊓ r ≤ B ⊔ r)] at cut
  have a : exc B (A ⊔ r) ≤ exc (Z.space ⊓ t ⊓ (A ⊔ r ⊔ B)) (A ⊔ r) := excess_mono₃ (le_inf (le_inf sub' (sub.trans le)) le_sup_right) le_rfl
  have b := excess_le_add_inf₂ (inf_le_right (a := Z.space) (b := t)) (A ⊔ r ⊔ B) (B ⊔ r)
  grw [← inf_sup_assoc_of_le _ (sub.trans le), excess_sup_le₂, excess_eq_zero₂.2 (le_sup_left (a := B))] at b
  have x := excess_le_add_inf₂ (inf_le_right (a := Z.space) (b := U.space)) (r ⊔ B) B
  grw [← inf_sup_assoc_of_le _ sub, excess_sup_le₂, excess_self₃, excess_le_rk₂ (U.space ⊓ r), sup_comm r] at x
  linarith [excess_sub_excess_sup (Z.space ⊓ t) (A ⊔ r) B, excess_mono₃ (inf_le_inf_left Z.space le) (le_refl (B ⊔ r))]

end

variable (S T L) in
structure Merged (α : J → Cell G) (Z : E → Frame Ω G P) (ψ : E → Cell G) (V : E → Frame Ω G P) (ε : ℝ) (U : Frame Ω G P) : Prop where
  mem : U ∈ S.full.frames
  width : U.width = T.width + ∑ j, (L j).width
  le : U.space ≤ T.space ⊓ spaces L
  unit : U.unit = T.unit * jets L α
  rk_le : rk (U.space ⊓ starRelations T L α) ≤ ε * U.unit
  into (e) : exc (T.space ⊓ spaces L ⊓ (V e).D (Z e) (ψ e)) (U.D (Z e) (ψ e) ⊔ starRelations T L α) ≤ ε * U.unit
  onto (e) : exc (U.D (Z e) (ψ e)) ((V e).D (Z e) (ψ e) ⊔ starRelations T L α) ≤ ε * U.unit

theorem thin_merge' [S.Smooth] [Tight S] (f : S.IsFamily (Option.elim' T L)) (c : R.Countable) (off : ∀ j, Disjoint R (Option.elim' T L j).sites)
    {Z V : E → Frame Ω G P} {ψ : E → Cell G} (v : ∀ e, ∃ j, Option.elim' T L j = V e) 
    (z : ∀ e, ((Z e ∈ S.frames ∧ S.Small (ψ e) ∧ S.bound • (ψ e).peak ≤ (Z e).width) ∧ (Z e).sites ⊆ R) ∧ S.bound • (ψ e).peak ≤ (V e).width)
    {Q H} (r : Room R Q H) (sub : ∀ j, (Option.elim' T L j).sites ⊆ Q) (p : 0 < ε) :
    ∀ᶠ α in Filter.pi fun _ : J => G.thin, ∃ U : Frame Ω G P, U.sites ⊆ H ∧ Merged T L S α Z ψ V ε U := by
  classical
  choose v e using v
  obtain rfl := funext e
  have nonneg (j) (_ : j ∈ univ) := (L j).width_pos.le
  obtain ⟨M, m, w, d⟩ := S.exists_frame_off c (T.width_pos.add (sum_nonneg nonneg))
  have big : ∀ j, (Option.elim' T L j).width ≤ M.width := w ▸ Option.rec (le_add_of_nonneg_right (sum_nonneg nonneg)) fun j =>
    le_add_of_nonneg_of_le T.width_pos.le (single_le_sum nonneg (mem_univ j))
  choose A a into using fun e => exists_into f (off · |>.mono_left (z e).1.2) (d.symm.mono_left (z e).1.2) (z e).2 (half_pos p)
  choose B b onto using fun e => exists_onto f (off · |>.mono_left (z e).1.2) (d.symm.mono_left (z e).1.2) (z e).2 (half_pos p) (z e).1.1 m w
  have small (a : E → ℝ) := eventually_all.2 fun e =>
    (Continuous.tendsto' (f := fun δ => ε / 2 + a e * δ) (by fun_prop) 0 _ (by simp)).eventually_le_const (half_lt_self p)
  obtain ⟨δ, q, l, x, y⟩ := ((eventually_le_nhds p).and ((small a).and (small b))).exists_gt
  filter_upwards [thin_inside f m w (univ.sup A ∪ univ.sup B) q, eventually_all.2 onto] with α ⟨U, copy, h⟩ onto
  obtain ⟨g, s, h⟩ := h.exists_move r sub
  replace copy := copy.trans (.move U g)
  have u := (U.move g).unit_pos.le
  exact ⟨_, s, ⟨M, m, copy⟩, copy.width.trans w, h.le, h.unit, by grw [h.rk_le, l],
    fun e => (into e α _ δ copy (r.off.mono (z e).1.2 s) { h with near j x ψ m := h.near j x ψ (mem_union_left _ (Finset.mem_sup.2 ⟨e, mem_univ e, m⟩)) }).trans
      (mul_le_mul_of_nonneg_right (x e) u),
    fun e => (onto e _ δ copy (r.off.mono (z e).1.2 s) { h with near j x ψ m := h.near j x ψ (mem_union_right _ (Finset.mem_sup.2 ⟨e, mem_univ e, m⟩)) }).trans
      (mul_le_mul_of_nonneg_right (y e) u)⟩

theorem thin_merge [S.Smooth] [Tight S] (f : S.IsFamily (Option.elim' T L)) (c : R.Countable) (off : ∀ j, Disjoint R (Option.elim' T L j).sites)
    {Z V : E → Frame Ω G P} {ψ : E → Cell G} (v : ∀ e, ∃ j, Option.elim' T L j = V e)
    (z : ∀ e, ((∃ g, S.Fits (Z e) ((ψ e).about g)) ∧ (Z e).sites ⊆ R) ∧ S.bound • (ψ e).peak ≤ (V e).width)
    {Q H} (r : Room R Q H) (sub : ∀ j, (Option.elim' T L j).sites ⊆ Q) (p : 0 < ε) :
    ∀ᶠ α in Filter.pi fun _ : J => G.thin, ∃ U : Frame Ω G P, U.sites ⊆ H ∧ Merged T L S α Z ψ V ε U :=
  thin_merge' f c off v (fun e => (z e).imp_left <| .imp_left fun ⟨g, h⟩ =>
    ⟨h.mem, ⟨1, g, .inl fun _ m => h.small (by simpa [Cell.supp_about_eq] using m)⟩, by simpa using h.wide⟩) r sub p

end SteinbergForms.Minors.Modules
