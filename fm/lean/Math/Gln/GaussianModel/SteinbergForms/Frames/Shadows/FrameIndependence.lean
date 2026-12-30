import Gln.GaussianModel.SteinbergForms.Frames.Shadows.CellNotation
import Gln.GaussianModel.SteinbergForms.Variety.Vanishing
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Variety Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α ψ : Cell G} {A B X Y Z : Ω.Sub ι} {N C Q : Ω.Sub Unit} {R : Set Site} {ε σ τ : ℝ}

theorem excess_jets_mul (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) (c : v.dom T C) (n : v.const N) (y : On T.sitesᶜ Y) (t : On T.sitesᶜ N)
    (oY : On R Y) (oA : On R A) (oN : On Rᶜ N) (oC : On Rᶜ C) :
    exc (Y ⊓ N.pow ι ⊓ T.space.pow ι) (v.jets T E (A ⊔ C.pow ι)) = exc (Y ⊓ T.space.pow ι) (v.jets T E A) * exc N C := by
  obtain ⟨U, s, r, o⟩ := On.exists_countable_family (X := ![Y, A]) (S := R ∩ T.sitesᶜ) (by simpa [Fin.forall_fin_two] using ⟨On.inter oY y, On.inter oA a.2⟩)
  have oY : On U Y := o 0
  have oA : On U A := o 1
  have oT := T.on_space
  have tC : On T.sitesᶜ C := c.2
  have oN : On (U ∪ T.sites)ᶜ N := by clear o; sites
  have oC : On (U ∪ T.sites)ᶜ C := by clear o; sites
  obtain ⟨Q, q, oQ, l, i, u, k⟩ : ∃ Q, v.const Q ∧ On (U ∪ T.sites)ᶜ Q ∧ Q ≤ N ∧ C ⊓ Q = ⊥ ∧ C ⊓ N ⊔ Q = N ∧ rk Q = exc N C := by
    obtain ⟨Q, q, l, i, u, k⟩ := v.rich.exists_compl_in (v.field_le_overfield_const c.1) n
    obtain ⟨g, e, o⟩ := exists_perm_off_family (r.union T.countable) (X := ![N, C]) (by simpa only [Fin.forall_fin_two] using ⟨oN, oC⟩) fun _ : Unit => Q
    have e₀ : perm g N = N := e 0
    have e₁ : perm g C = C := e 1
    exact ⟨perm g Q, v.const.perm_mem g q, o (), e₀ ▸ by simpa, by simpa [e₁] using congr(perm g $i), by simpa [e₀, e₁] using congr(perm g $u), by simpa⟩
  clear o
  have q' : v.dom T Q := v.dom_const q (by sites)
  have jA := v.on_jets m f a oA
  have jC := v.on_jets m f c oC
  rw [← k, ← excess_inf_pow₃ (by sites) (by sites), excess_inf_of_le₅ inf_le_right]
  refine le_antisymm ?_ ?_
  · have h : N ⊓ T.space ≤ v.jets T E C ⊔ Q ⊓ T.space := by
      have h := v.jets_mono m f (v.dom_const n t) (Class.sup _ c q') (u.ge.trans (sup_le_sup_right inf_le_left _))
      rw [v.jets_sup m f c q', v.jets_const m f n t, v.jets_const m f q q'.2, Frame.mark, Frame.mark, ← sup_assoc, sup_eq_left.2 (v.K_le_jets T E C)] at h
      simpa using le_sup_right.trans h
    grw [inf_assoc, ← Lin.Sub.pow_inf, h, inf_pow_sup (by sites) (by sites), v.jets_sup m f a (Class.pow _ c), v.jets_pow m f c, sup_comm, excess_sup_sup,
      excess_eq_zero₂.2 inf_le_right, add_zero, Lin.Sub.pow_inf, inf_right_comm, inf_assoc]
  · have h : v.jets T E (A ⊔ C.pow ι) ⊓ (Q.pow ι ⊓ T.space.pow ι) ≤ v.jets T E A := by
      have h := sup_pow_inf (A := A) (Q := C) (R := Q) (by sites) (by sites)
      rw [i, pow_bot, sup_bot_eq] at h
      conv_rhs => rw [h, v.jets_inf m f (by in_class) (by in_class)]
      grw [← v.jets_mono m f (Class.pow _ q') (Class.sup _ a (Class.pow _ q')) le_sup_right, v.jets_const m f (Class.pow _ q) (Class.pow _ q'.2)]
      exact inf_le_inf_left _ le_sup_right
    grw [← h, excess_inf_of_le₅ (le_inf inf_le_right (inf_le_of_left_le inf_le_right)), inf_right_comm, l]

variable (S) in
structure _root_.SteinbergForms.Variety.Links (T T' : Frame Ω G P) (α E E' : Cell G) : Prop where
  left : S.Fits T E ∧ S.Fits T α ∧ S.Fits T α.star
  right : S.Fits T' E' ∧ S.Fits T' α ∧ S.Fits T' α.star
  margin : Margin α.star E E'
  disjoint : Disjoint T'.sites T.sites

theorem dom_jets (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) (d : Disjoint T'.sites T.sites) (o : On T'.sitesᶜ A) : v.dom T' (v.jets T E A) :=
  ⟨v.field_jets m f a, by sites [v.on_jets m f a o]⟩

theorem large_jets_jets_le (m : T ∈ v.frames) (a : v.dom T A) (α E E') : ∀ᶠ R in Site.large, ∀ T' ∈ v.frames, Disjoint T'.sites R →
    S.Links T T' α E E' → v.jets T' E' (v.jets T α A) ⊓ T.space.pow ι ≤ v.jets T E (A ⊔ (T'.K v.pt α.star).pow ι) := by
  refine v.dom_induction m (p := fun {ι} _ A => ∀ᶠ R in Site.large, ∀ T' ∈ v.frames, Disjoint T'.sites R →
    S.Links T T' α E E' → v.jets T' E' (v.jets T α A) ⊓ T.space.pow ι ≤ v.jets T E (A ⊔ (T'.K v.pt α.star).pow ι)) a
    (fun {ι} _ Z B z => ?_) (fun {ι κ} _ _ g B b h => ?_) fun B b t h => ?_
  · filter_upwards [eventually_on Z] with R oZ T' m' d₂ ⟨⟨e, f, f'⟩, ⟨e', g', g⟩, i, d₁⟩
    have k := v.dom_K m' d₁.symm α.star
    have k' := v.dom_K m d₁ α
    have z' := v.dom_const z.const (On.compl oZ d₂)
    rw [v.jets_of_spans m f z, v.jets_sup m' e' z' (Class.pow _ k'), v.jets_const m' e' z.const z'.2, v.jets_pow m' e' k', v.jets_K m' e' m d₁ g' f,
      v.jets_sup m e z.dom (Class.pow _ k), v.jets_pow m e k, v.jets_K m e m' d₁.symm f' g, v.jets_of_spans m e z]
    grw [← v.inf_D_sup_le f' g d₁.symm e i, ← le_sup_left (a := Z), Lin.Sub.pow_inf, ← sup_inf_assoc_of_le _ z.le]
    exact inf_le_inf_right _ (sup_le (sup_le (le_sup_of_le_right (Lin.Sub.pow_mono le_sup_right)) (le_sup_of_le_left inf_le_left)) le_sup_right)
  · filter_upwards [h, eventually_on B] with R h oB T' m' d l
    have ⟨⟨e, f, _⟩, ⟨e', _⟩, _, d₁⟩ := l
    have j := v.dom_jets m f b d₁ (On.compl oB d)
    have k := v.dom_K m' d₁.symm α.star
    grw [← comap_sup_pow (Frame.off_indep_K _ _ (On.compl oB d)), v.jets_comap m e (by in_class), ← h T' m' d l,
      v.jets_mono m' e' (v.dom_jets m f (Class.comap _ b) d₁ (by sites)) (Class.comap _ j) ((v.jets_comap m f b g).trans_le inf_le_left),
      v.jets_comap m' e' j, Lin.Sub.comap_inf]
    exact le_inf (inf_le_inf inf_le_left (pow_le_comap ..)) inf_le_right
  · filter_upwards [eventually_countable_forall.2 fun n => (h n).and (eventually_on (B n)), eventually_on A] with R h oA T' m' d l
    have ⟨⟨e, f, _⟩, ⟨e', _⟩, _, d₁⟩ := l
    have k : v.dom T ((T'.K v.pt α.star).pow ι) := Class.pow _ (v.dom_K m' d₁.symm α.star)
    exact le_of_tendsto_of_tendsto' ((v.tendsto_jets m' e' (v.dom_jets m f a d₁ (On.compl oA d)) (fun n => v.dom_jets m f (b n) d₁ (On.compl (h n).2 d))
      (v.tendsto_jets m f a b t)).inf_nhds tendsto_const_nhds)
      (v.tendsto_jets m e (Class.sup _ a k) (fun n => Class.sup _ (b n) k) (t.sup_nhds tendsto_const_nhds)) fun n => (h n).1 T' m' d l

theorem jets_jets_le (m : T ∈ v.frames) (m' : T' ∈ v.frames) (a : v.dom T A) (o : On T'.sitesᶜ A) (l : S.Links T T' α E E') :
    v.jets T' E' (v.jets T α A) ⊓ T.space.pow ι ≤ v.jets T E (A ⊔ (T'.K v.pt α.star).pow ι) := by
  obtain ⟨R, r, h⟩ := Site.exists_large (v.large_jets_jets_le m a α E E')
  obtain ⟨U, s, u, oA⟩ := On.exists_countable o
  have ⟨⟨e, f, _⟩, ⟨e', f₁, f₂⟩, i, d⟩ := l
  obtain ⟨g, x, n⟩ := exists_copy (T.countable.union u) T'.countable (r.union T.countable) (by sites)
  have ⟨n₁, n₂⟩ := Set.disjoint_union_left.1 n
  have t : T.move g = T := T.move_eq_self fun s h => x s (.inl h)
  have k := v.dom_K m' d.symm α.star
  have pA : perm g A = A := On.fixed (On.inr oA) x
  rw [← (perm g).le_iff, Hom.map_inf, ← v.jets_move m' e' (v.dom_jets m f a d o), ← v.jets_move m f a, ← v.jets_move m e (by in_class), t]
  simpa [pA, On.fixed (On.inl T.on_space) x] using h _ (v.move_mem m' g) n₁.symm ⟨l.1, ⟨e'.move g, f₁.move g, f₂.move g⟩, i, n₂.symm⟩

theorem exc_jets_sup_pow_eq_mul_area (m : T ∈ v.frames) (m' : T' ∈ v.frames) (e : S.Fits T E) (f : S.Fits T' α) (d : Disjoint T.sites T'.sites) (a : v.dom T A)
    (a' : On T'.sitesᶜ A) (y : On T.sitesᶜ Y) (y' : On T'.sitesᶜ Y) :
    exc (Y ⊓ T'.space.pow ι ⊓ T.space.pow ι) (v.jets T E (A ⊔ (T'.K v.pt α).pow ι)) = exc (Y ⊓ T.space.pow ι) (v.jets T E A) * (T'.unit * α.area) := by
  rw [v.excess_jets_mul m e a (v.dom_K m' d α) (v.const_space m') y (On.compl T'.on_space d) y' a' (by simpa using T'.on_space) (by simpa using T'.on_K ..),
    S.exc_K f]

theorem excess_jets_le_of_inside (m : T ∈ v.frames) (m' : T' ∈ v.frames) (e : S.Fits T E) (e' : S.Fits T' E') (i : E.Inside E')
    (d : Disjoint T'.sites T.sites) (a : v.dom T A) (a' : v.dom T' A) (y : On T.sitesᶜ Y) (y' : On T'.sitesᶜ Y) :
    exc (Y ⊓ T.space.pow ι) (v.jets T E A) * T'.unit ≤ exc (Y ⊓ T'.space.pow ι) (v.jets T' E' A) * T.unit := by
  refine le_of_small (f := fun _ => exc (Y ⊓ T.space.pow ι) (v.jets T E A) * T'.unit)
    (g := fun ε => exc (Y ⊓ T'.space.pow ι) (v.jets T' E' A) * T.unit + T'.unit * E'.area * ε) fun ε p => ?_
  have w := (S.thin_fits e.mem).and (S.thin_fits e'.mem)
  obtain ⟨α, z, n, f, g, i⟩ := (thin_ne_zero.and <| (v.thin_dist_jets m a p).and <| w.and <| tendsto_star_thin.eventually (w.and i.margin_left)).exists
  have j := v.dom_jets m f.1 a d a'.2
  have k := v.dom_K m d α
  have t := v.dom_const (v.const_space m) (On.compl T.on_space d)
  have h := excess_mono₃ (le_refl (Y ⊓ T'.space.pow ι ⊓ T.space.pow ι)) (v.jets_jets_le m m' a a'.2 ⟨⟨e, f.1, g.1⟩, ⟨e', f.2, g.2⟩, i, d⟩)
  grw [v.exc_jets_sup_pow_eq_mul_area m m' e g.2 d.symm a a'.2 y y', excess_inf_of_le₅ inf_le_right, excess_triangle₄ _ (v.jets T' E' (T.mark v.pt α A)) (v.jets T' E' _),
    v.excess_jets_eq_mul m' e' (by unfold Frame.mark; in_class) j, excess_le_dist₂ (T.mark ..), dist_comm, n, T.mark_eq,
    v.jets_inf m' e' (by in_class) (by in_class), excess_inf_of_le₅, inf_right_comm, v.exc_jets_sup_pow_eq_mul_area m' m e' f.1 d a' a.2 y' y, α.area_star] at h
  · exact le_of_mul_le_mul_right (by linarith) (Cell.area_pos.2 z)
  · rw [v.jets_const m' e' (Class.pow _ (v.const_space m)) (Class.pow _ t.2)]
    exact le_sup_of_le_right (le_inf inf_le_right (inf_le_of_left_le inf_le_right))
  all_goals exact mul_nonneg T'.unit_pos.le E'.area_nonneg

theorem excess_jets_le_excess_jets (m : T ∈ v.frames) (m' : T' ∈ v.frames) (e : S.Fits T E) (e' : S.Fits T' E) (a : v.dom T A) (a' : v.dom T' A)
    (y : On T.sitesᶜ Y) (y' : On T'.sitesᶜ Y) :
    exc (Y ⊓ T.space.pow ι) (v.jets T E A) * T'.unit ≤ exc (Y ⊓ T'.space.pow ι) (v.jets T' E A) * T.unit := by
  obtain ⟨U, s, u, o⟩ := On.exists_countable_family (X := ![Y, A]) (S := T'.sitesᶜ) (by simpa [Fin.forall_fin_two] using ⟨y', a'.2⟩)
  have oY : On U Y := o 0
  have oA : On U A := o 1
  obtain ⟨g, x, n⟩ := exists_copy u T'.countable (u.union T.countable) (Set.subset_compl_iff_disjoint_right.1 s)
  have ⟨n₁, n₂⟩ := Set.disjoint_union_left.1 n
  have k := v.jets_move m' e' a' g
  rw [On.fixed oA x] at k
  have c : Continuous fun K : Ω.Sub Unit => exc (Y ⊓ T.space.pow ι) (v.jets T E A ⊔ K.pow ι) * T'.unit := by fun_prop
  have t := ((c.tendsto _).comp (T.tendsto_K_lower v.pt E)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [sup_eq_left.2 (v.K_le_jets ..)] at t
  refine le_of_tendsto t (eventually_nhdsWithin_of_forall fun δ p => ?_)
  have h := v.excess_jets_le_of_inside m (v.move_mem m' g) (e.lower δ) (e'.move g) (E.inside_lower p) n₂.symm a ⟨a.1, On.compl oA n₁.symm⟩ y (On.compl oY n₁.symm)
  rw [← (perm g).excess_hom_eq (Y ⊓ T'.space.pow ι), Hom.map_inf]
  simpa [k, On.fixed oY x, v.jets_of_le m e a (E.lower_le_self δ)] using h

theorem acts_nonneg (E) (Y A : Ω.Sub ι) : 0 ≤ v.acts E Y A := by
  unfold acts; exact Real.iSup_nonneg fun T => div_nonneg (exc_nonneg ..) (mul_nonneg T.1.unit_pos.le (Cell.area_nonneg _))

theorem acts_eq (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) (y : On T.sitesᶜ Y) :
    v.acts E Y A = exc (Y ⊓ T.space.pow ι) (v.jets T E A) / (T.unit * E.area) := by
  unfold acts
  have : Nonempty {T // T ∈ v.frames ∧ S.Fits T E ∧ On T.sitesᶜ Y ∧ On T.sitesᶜ A} := ⟨T, m, f, y, a.2⟩
  refine (iSup_congr fun ⟨T', m', f', y', a'⟩ => ?_).trans ciSup_const
  rw [← div_div, ← div_div, (div_eq_div_iff T'.unit_pos.ne' T.unit_pos.ne').2
    ((v.excess_jets_le_excess_jets m' m f' f ⟨a.1, a'⟩ a y' y).antisymm (v.excess_jets_le_excess_jets m m' f f' a ⟨a.1, a'⟩ y y'))]

theorem excess_jets_eq_acts (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) (y : On T.sitesᶜ Y) :
    exc (Y ⊓ T.space.pow ι) (v.jets T E A) = T.unit * E.area * v.acts E Y A := by
  obtain rfl | z := eq_or_ne E 0
  · simpa using inf_le_of_right_le (T.K_zero _ ▸ v.K_le_jets T 0 A)
  · rw [v.acts_eq m f a y, mul_div_cancel₀ _ (mul_pos T.unit_pos (Cell.area_pos.2 z)).ne']

theorem dist_jets_mark (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) :
    dist (v.jets T E A) (T.mark v.pt E A) = 2 * (T.unit * E.area * v.acts E A A) := by
  rw [dist_comm, dist_eq_two_mul_excess, v.rk_jets m f a, S.rk_mark f _ a.2, ← v.excess_jets_eq_acts m f a a.2, add_sub_cancel_right, exc, exc, Frame.mark,
    sup_comm (Lin.Sub.pow ..), sup_assoc, sup_eq_right.2 (v.K_le_jets T E A)]

end SteinbergForms.Variety.Var
