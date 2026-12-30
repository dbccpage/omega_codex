import Gln.GaussianModel.RationalPoints.ProfileCalculus.ThinDiagonal

noncomputable section
namespace GaussianFoundations.Points.Axis
open Lin.Sub Sheaf Places Graphs Rules Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {F G : Axis c}
  {A B X Y : L.Sub ι} {Q Q' : L.Sub Unit} {J J' : L.Place → ℝ} {α β φ χ : Z → ℝ} {η : ℝ}

private theorem orders_add (o : F.Off B) (b : Bdl B) (x : c.C X) (o' : On F.sitesᶜ X) (D D' : c.square.Div) (h : excMod D'.1 B X ≤ 0) :
    F.Γ B ⊓ (F.factor.van D).pow ι ≤ (F.factor.van (D + D')).pow ι ⊔ X := by
  have r : c.Regular D.1 := D.2; have r' : c.Regular D'.1 := D'.2
  have e (D : c.square.Div) : (F.factor.van D).pow ι = F.put ((perm F.g (c.σ.van F.n D.1)).left ι) := by
    rw [place_left_eq_pack]; congr 1; exact Hom.map_pack _
  have off {X : L.Sub ι} (o : On F.sitesᶜ X) : On c.σ.sitesᶜ (perm F.g⁻¹ X) :=
    (on_image_perm (g := F.g)).1 (by rw [Set.image_compl_eq F.g.bijective, perm_perm_inv]; exact On.mono o F.sub_σ)
  have k := c.σ.vanLaws.layer (c.σ.dom_sheaf (c.reg_of_alg (c.alg_perm.2 o.1)) (off o.2)) (c.const_perm.2 x) (off o') r (c.C.regularLaws.add r r')
    (r'.nonneg.mono fun _ => le_add_of_nonneg_right) F.n
  rw [add_sub_cancel_left, ← excMod_eq r'.integrable r'.nonneg (by simpa) (by simpa using c.finiteHeight_of_const x), excMod_perm r'.integrable r'.nonneg] at k
  have k := (perm F.g).mono (excess_eq_zero₂.1 ((k.trans h).antisymm (exc_nonneg ..)))
  rw [e, e, F.sections_eq_factorSubspace o b, ← place_inf₂, ← F.place_right_eq_self (On.mono o' F.sub_S),
    ← F.place_sup (Class.left _ (On.compl (On.image (c.σ.vanLaws.on ..) _) F.disjoint_S)) (Class.right _ (On.mono o' F.sub_S))]
  simp only [Hom.map_inf, Hom.map_sup, Lax.map_left, Lax.map_right, perm_perm_inv] at k
  rw [σ, Sections.copy_Γ, move_sheaf]; exact F.factorSubspace_mono k

private theorem excMod_sup (a : (c.Alg ⊓ Bdl) A) (b : (c.Alg ⊓ Bdl) B) (p : IsProfile β) :
    ∀ᶠ y in c.generic, ∀ X, Bdl X → A ≤ X → excMod (y.graph β) (A ⊔ B) X ≤ excMod (y.graph β) B X := by
  have s : c.CurveSheaves (sheaf A ⊔ sheaf B) := Class.sup _ (images_sheaf (c.reg_of_alg a.1)) (images_sheaf (c.reg_of_alg b.1))
  filter_upwards [Curve.fine, c.eventually_share s] with y f h X x l
  have r := f.regular p
  have k : lenMod (y.graph β) (sheaf (A ⊔ B)) ≤ lenMod (y.graph β) (sheaf A ⊔ sheaf B) := by
    refine integral_mono (integrable_lenTo _ r.integrable) (integrable_lenTo _ r.integrable) fun v => ?_
    obtain z | z := (y.unit_nonneg v).eq_or_lt
    · simp [Curve.Point.graph, ← z]
    have n : 0 ≤ y.graph β v := mul_nonneg z.le (p.1 _)
    dsimp only
    grw [lenTo_sheaf (Bdl.sup a.2 b.2) v n, ← le_lenTo _ v n, tail_le_share, h v (Curve.Point.pure_of_unit z).near]
    simp [sheafCorank, a.2, b.2, mul_comm]
  have m := lenMod_sup_sub_le r.integrable (sup_le (sheaf_mono (Bdl.sup a.2 b.2) le_sup_left) (sheaf_mono (Bdl.sup a.2 b.2) le_sup_right)) (sheaf X)
  rw [sup_right_comm, sup_eq_right.2 (sheaf_mono x l), sup_comm (sheaf X)] at m
  rw [excMod_eq r.integrable r.nonneg (Bdl.sup a.2 b.2) x, excMod_eq r.integrable r.nonneg b.2 x]; linarith

private theorem fits_adj (h : Fits c.square.box α β φ) : Fits c.square.box (Z.adj α) φ β := fun z u => by
  have p := Z.exp_pos z
  have e := GraphBoxes.smul (c := c) (α z⁻¹) (β u) (Z.exp z * φ (z * u)) (inv_pos.2 p)
  have k : GraphBoxes.ℓ c _ _ _ = 0 := h z⁻¹ (z * u)
  simp only [inv_mul_cancel_left, exp_inv, inv_inv] at k
  rwa [k, mul_zero, inv_mul_cancel_left₀ p.ne', GraphBoxes.symm] at e

private theorem leading_sum (d : Disjoint F.sites G.sites) (a : c.C A) (o : On F.sitesᶜ A) (f : c.square.Fin α) (w : Within χ (Z.adj α)) :
    ∃ δ > 0, ∀ z β φ, Thin δ z β → IsProfile φ →
      F.Γ (A ⊔ (G.K α).pow ι) ⊓ (F.K φ).pow ι ≤ (F.K (φ + β)).pow ι ⊔ (A ⊔ (G.K (Z.shift z (Z.adj χ))).pow ι) := by
  obtain ⟨δ, pos, fits⟩ := c.square.exists_fits w f.1.adj
  refine ⟨δ, pos, fun z β φ t p => ?_⟩
  replace fits := fits_adj (fits 1 z β t)
  simp only [shift_one, adj_adj] at fits
  have q := w.profile.adj.shift z
  generalize Z.shift z (Z.adj χ) = χ at *
  have b : Bdl (G.K α) := G.K_eq f.profile ▸ G.factor.bundle_kernel_of_finite f
  have k := F.const_Γ (A ⊔ (G.K α).pow ι)
  obtain ⟨y, box, sum, vF, vG, dA, dΓ⟩ := ((G.factor.len_box f.profile q t.1 fits (c.reg_of_alg (G.alg_K α)) b (G.on_K le_rfl) (G.K_eq f.profile).le).and
    (((excMod_sup (c := c) (A := A) (B := (G.K α).pow ι) ⟨c.alg_of_const a, c.finiteHeight_of_const a⟩ (Class.pow _ ⟨G.alg_K α, b⟩) t.1).and <|
      F.eventually_value.and <| G.eventually_value.and <| (c.eventually_dom (c.alg_of_const a)).and (c.eventually_dom (c.alg_of_const k))).comap
        Subtype.val)).exists
  obtain ⟨_, e₁⟩ := vF _ p.profile; obtain ⟨_, e₂⟩ := vF _ (p.add t.1).profile; obtain ⟨_, e₃⟩ := vG _ q.profile
  clear vF vG
  rw [← y.1.emb.le_iff (by in_class) (by in_class)]
  simp (disch := in_class) only [PHom.map_inf, PHom.map_sup, PHom.map_pow, y.1.map_const k, y.1.map_const a, e₁, e₂, e₃]
  have e {F : Axis c} {φ} (p : IsProfile φ) : F.value y.1 φ = F.factor.van (c.square.graph y φ) := F.value_eq y.2 p
  rw [e p, e (p.add t.1), c.square.graph_add y p t.1]
  refine orders_add (by in_class) (by in_class) (by in_class) (by in_class) _ _ ?_
  have r := y.2.regular t.1
  have n := c.finiteHeight_of_const (G.const_value y.1 χ)
  change excMod (c.square.graph y β).1 _ _ ≤ 0 at box
  rw [c.square_graph y t.1] at box ⊢
  refine (sum _ (by in_class) le_sup_left).trans ((excMod_mono r.integrable r.nonneg le_rfl le_sup_right).trans ?_)
  rw [← e q, excMod_eq r.integrable r.nonneg b n] at box
  rw [excMod_eq r.integrable r.nonneg (Bdl.pow b) (Bdl.pow n), sheaf_pow b, sheaf_pow n, ← Lin.Sub.pow_sup, rk_pow, pow_eq_right, lenMod_reindex,
    lenMod_right, mul_assoc, ← mul_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (by simp) box

omit [Sheaves L] [Places L] in
theorem _root_.GaussianFoundations.Indep.sup_pow_inf (i : Indep X Q) (j : Indep X Q') : (X ⊔ Q.pow ι) ⊓ (X ⊔ Q'.pow ι) = X ⊔ (Q ⊓ Q').pow ι := by
  refine (eq_of_le_of_rk_le (by rw [Lin.Sub.pow_inf]; exact sup_inf_le) ?_).symm
  have e := rk_sup_add_inf (X ⊔ Q.pow ι) (X ⊔ Q'.pow ι)
  rw [← sup_sup_distrib_left, ← Lin.Sub.pow_sup, rk_sup_pow i, rk_sup_pow j, rk_sup_pow (i.sup_right j)] at e
  rw [rk_sup_pow (i.inf_right j)]; linear_combination e + (rk X - Nat.card ι) * rk_sup_add_inf Q Q'

structure Exact (F : Axis c) (Y : L.Sub ι) (S : Set Site) (η δ : ℝ) (N : L.Sub Unit) (Γ X : L.Sub ι) : Prop where
  const_N : c.C N
  pos : 0 < rk N
  on_N : On Sᶜ N
  const : c.C Γ
  on {T : Set Site} : On T Y → On (T ∪ F.sites ∪ Sᶜ) Γ ∧ On (T ∪ F.sites ∪ Sᶜ) X
  le : Γ ≤ F.Γ Y ⊓ N.pow ι
  excessSectionsLe : exc (F.Γ Y ⊓ N.pow ι) Γ ≤ η * rk N
  off : F.Off X
  bdl : Bdl X
  ge : Y ≤ X
  excess_inf_pow_le : exc (X ⊓ N.pow ι) Y ≤ η * rk N
  leading {z β φ} : Thin δ z β → IsProfile φ → Γ ⊓ (F.K φ).pow ι ≤ (F.K (φ + β)).pow ι ⊔ c.tr z X

variable [c.Spectral] [c.spectrum.Growth]

theorem exists_exact {S : Set Site} (n : S.Countable) (sub : F.sites ⊆ S) (s : On S Y) (o : F.Off Y) (b : Bdl Y) (p : 0 < η) :
    ∃ δ > 0, ∃ N Γ X, F.Exact Y S η δ N Γ X := by
  obtain ⟨G, (wide : G.width = F.width), new⟩ := exists_eq c n (Nat.cast_pos.1 F.width_pos)
  have d := new.mono_left sub
  have o' : G.Off Y := ⟨o.1, On.compl s new.symm⟩
  have pos := G.width_pos
  obtain ⟨ϑ, t, -, -, -, -, one⟩ := exists_smooth_diagonal (Zeros.Spectrum.Growth.lie c.spectrum) univ_mem
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p (G.width + Nat.card ι)
  obtain ⟨δ, q, val⟩ := values o' p
  obtain ⟨α, near, a, m⟩ := ((dist_diagonal d .zero t one pos (by simp [wide]) le_rfl o o' .zero p).and
    ((c.square.eventually_diagonal q).and (c.square.eventually_mass_le pos))).exists
  replace val := val 1 α a.thin; replace near := (excess_le_dist₂ ..).trans (near 1)
  have u := t.profile.smul (sub_nonneg.2 m); have v := a.fin.profile.profile; have μ := a.mass_pos
  have e : mass ((G.width - mass α) • ϑ) = G.width - mass α := by simp [one]
  simp only [narrow, shift_one, zero_add, mass_zero, add_zero, K_zero, T_width, show F.T G.width = ⊤ by simp [wide], inf_top_eq, pow_top] at near
  generalize (G.width - mass α) • ϑ = ϑ at u e near
  obtain ⟨χ, el, w, close⟩ := G.factor.exists_elementary a.fin.1 (div_pos (mul_pos p μ) pos)
  rw [← G.K_eq w.1, ← G.K_eq a.fin.profile, le_div_iff₀' pos] at close
  obtain ⟨δ, q, lead⟩ := leading_sum d (G.const_Γ Y) (by in_class) a.fin w.adj
  obtain ⟨y, f, vG, d₁, d₂⟩ := (Curve.fine.and <| G.eventually_value.and <| (c.eventually_dom (c.alg_of_const (F.const_Γ Y))).and
    (c.eventually_dom (c.alg_of_const (F.const_Γ (G.Γ Y ⊔ (G.K α).pow ι))))).exists
  have r {ψ} (h : Profile ψ) : G.width * rk (G.value y ϑ ⊓ G.K ψ) = max (mass α - mass ψ) 0 := by
    simpa [e] using (G.ideal_value f u).rk_eq (A := (⊤ : L.Sub Unit)) (Class.top _) h le_rfl
  have meet : G.K α ⊓ G.value y ϑ = ⊥ := by simpa [pos.ne', inf_comm] using r v
  replace r : G.width * rk (G.value y ϑ) = mass α := by simpa [μ.le] using r .zero
  have bound {x : ℝ} (h : G.width * x ≤ (G.width + Nat.card ι) * ε * mass α) : x ≤ η * rk (G.value y ϑ) :=
    le_of_mul_le_mul_left (by grw [h, small, ← r, mul_left_comm]) pos
  have : Bdl (G.K χ) := G.K_eq w.1 ▸ G.factor.subbundle_K_of_elementary el
  obtain ⟨d₃, e₃⟩ := vG _ u; clear vG
  refine ⟨δ, q, G.value y ϑ, F.Γ Y ⊓ (G.value y ϑ).pow ι ⊓ F.Γ (G.Γ Y ⊔ (G.K α).pow ι), Y ⊔ (G.Γ Y ⊔ (G.K χ).pow ι), by in_class,
    pos_of_mul_pos_right (r ▸ μ) pos.le, by in_class, by in_class, fun {T} h => ?_, inf_le_left, bound ?_, by in_class, by in_class, le_sup_left, bound ?_,
    fun {z β φ} t k => ?_⟩
  · have : On (T ∪ F.sites ∪ Sᶜ) Y := On.inl (On.inl h)
    have : F.sites ⊆ T ∪ F.sites ∪ Sᶜ := fun _ h => .inl (.inr h)
    have : G.sites ⊆ T ∪ F.sites ∪ Sᶜ := new.subset_compl_left.trans Set.subset_union_right
    constructor <;> in_class
  · have k := (excess_mono₃ le_sup_left (sup_le (c := F.Γ (G.Γ Y ⊔ (G.K α).pow ι))
      (inf_le_left.trans ((F.Γ_const (G.const_Γ Y) (by in_class)).ge.trans (F.Γ.mono le_sup_left)))
      ((F.Γ.map_pow _).ge.trans (F.Γ.mono le_sup_right)))).trans near
    rw [← y.emb.exc_apply_apply (by in_class) d₂] at k
    simp (disch := in_class) only [PHom.map_inf, PHom.map_pow, y.map_const (F.const_Γ _), e₃] at k
    grw [excess_inf_le₂, excess_self₃, k]; linarith [show 0 ≤ Nat.card ι * ε * mass α by positivity]
  · have i {Q : L.Sub Unit} (h : On G.sites Q) : Indep Y Q := (On.indep_compl h o'.2).symm
    have k := (i (G.on_K (φ := α) le_rfl)).sup_pow_inf (i (G.on_value (y := y) (φ := ϑ) le_rfl))
    rw [meet, pow_bot, sup_bot_eq] at k; rw [c.tr_one, sup_comm] at val
    grw [(excess_mono₃ (inf_le_inf_left _ le_sup_right) k.le).trans (excess_inf_right_le ..), excess_sup_le₂, excess_sup_le₂, excess_eq_zero₂.2 le_sup_left, val,
      excess_mono₃ (le_refl ((G.K χ).pow ι)) le_sup_right, excess_pow]
    linear_combination (Nat.card ι : ℝ) * close
  · refine (inf_le_inf_right _ inf_le_right).trans ((lead z β φ t k).trans (sup_le_sup_left ?_ _))
    simp (disch := in_class) only [PHom.map_sup, PHom.map_pow, G.tr_K w.1.profile, c.tr_const (G.const_Γ Y), adj_adj, le_sup_right]

end GaussianFoundations.Points.Axis
