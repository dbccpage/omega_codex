import Gln.GaussianModel.MaassForms.Curve.RiemannRoch.GenericPoint
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section

namespace Maass.Roch

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Function Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} (v : C.Var) {T T' : Frame Ω G P} {α : Profile G} {E B : Divisor G P} {A S X Y : Ω.Sub ι} {ε : ℝ} {M : Marking Ω G P ι}

def Small (f : Profile G → ℝ) : Prop := ∀ η > 0, ∀ᶠ α in thin G, f α ≤ η * α.mass

theorem Small.mono {f g : Profile G → ℝ} (h : Small g) (l : ∀ᶠ α in thin G, f α ≤ g α) : Small f := fun η p => EventuallyLE.trans l (h η p)

theorem Small.add {f g : Profile G → ℝ} (h : Small f) (k : Small g) : Small fun α => f α + g α := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with α a b; linarith

theorem Small.mul {f : Profile G → ℝ} (h : Small f) {c : ℝ} (n : 0 ≤ c) : Small fun α => c * f α := fun η p => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt p c
  filter_upwards [h δ d] with α a; nlinarith [α.mass_nonneg]

def cut (E : Divisor G P) (α : Profile G) : Divisor G P := (1 - α.mass / E.mass) • E

theorem cut_le (E : Divisor G P) (α) : cut E α ≤ E := fun x =>
  mul_le_of_le_one_left (E.nonneg x) (max_le (sub_le_self _ (div_nonneg α.mass_nonneg E.mass_nonneg)) zero_le_one)

theorem thin_cut (p : 0 < E.mass) : ∀ᶠ α in thin G, (cut E α).mass + α.mass = E.mass := (thin_Ioo p).mono fun α h => by
  rw [cut, mass_smul, max_eq_left (sub_nonneg.2 ((div_le_one p).2 h.2.le))]; field_simp; ring

theorem rk_le_rk_sup_inf {D : Ω.Sub ι} (z : D ⊓ X = ⊥) (Y) : rk X ≤ rk ((X ⊔ D) ⊓ Y) + exc X (Y ⊔ D) := by
  have a := rk_sup_add_inf X D
  have b := rk_sup_add_inf (X ⊔ D) Y
  rw [inf_comm, z, rk_bot] at a; rw [sup_assoc, sup_comm D] at b
  rw [exc]; linarith [rk_sup_le Y D]

theorem inf_sup_of_disjoint {D U : Ω.Sub ι} (z : D ⊓ U = ⊥) (X Y) : X ⊓ Y ⊓ U ⊔ D = (X ⊓ U ⊔ D) ⊓ (Y ⊓ U ⊔ D) := by
  rw [sup_comm (X ⊓ U), sup_inf_assoc_of_le _ le_sup_right, inf_assoc X U, inf_comm U, sup_inf_assoc_of_le _ inf_le_right, z, sup_bot_eq,
    sup_comm, inf_assoc]

theorem excess_inf_pow_le_rk_mul {Q Q' D : Ω.Sub Unit} (i : Indep Y Q) (j : Indep Y Q') (k : Indep Y D) :
    exc (Y ⊓ Q.pow ι) (Y ⊓ Q'.pow ι ⊔ D.pow ι) ≤ rk Y * exc Q (Q' ⊔ D) := by
  rw [← exc_inf_pow_eq_rk_mul i (j.sup_right k), inf_pow_sup j k]; gcongr; exact inf_le_right

theorem excess_diag_le_rk_mul (o : On T.sitesᶜ Y) (o' : On T'.sitesᶜ Y) (α A A' B B') :
    exc (Y ⊓ (T.K A ⊓ T'.K A').pow ι) (Y ⊓ (T.K B ⊓ T'.K B').pow ι ⊔ (diag v T T' α).pow ι) ≤
      rk Y * exc (T.K A ⊓ T'.K A') (T.K B ⊓ T'.K B' ⊔ T.D T' α) := by
  have i (A A') := (indep_K o A).inf_right (indep_K o' A')
  refine le_trans ?_ (excess_inf_pow_le_rk_mul (i ..) (i ..) (On.indep_compl (T.on_D T' α) (Set.compl_union .. ▸ On.inter o o')).symm)
  gcongr; exact D_le_diag v

def value (T : Frame Ω G P) (α : Profile G) (B : Divisor G P) (S : Ω.Sub ι) : Ω.Sub ι := (S ⊔ (T.K (α.about v.pt)).pow ι) ⊓ (T.K B).pow ι

theorem rk_K_cut (e : B.mass + α.mass = T.width) : rk (T.K B) = T.unit * α.mass := by rw [T.rk_K, ← e]; simp

theorem excess_sup_kernel_eq_of_le_kernel (b : v.Div B) (e : B.mass + α.mass = T.width) (l : S ≤ (T.K B).pow ι) (o : On T.sitesᶜ X) :
    exc S (X ⊔ (T.K (α.about v.pt)).pow ι) = exc S X := by
  rw [← excess_inf_of_le₂ (le_sup_of_le_right (a := X) l), ← sup_pow_inf (indep_K o _) (indep_K o _), ← T.K_add (v.disjoint_about b α),
    T.K_eq_bot.2 (by simp [← e, add_comm])]; simp

theorem excess_value (b : v.Div B) (e : B.mass + α.mass = T.width) (l : S ≤ (T.K 0).pow ι) (o : On T.sitesᶜ X) :
    exc (value v T α B S) X = exc S (X ⊔ (T.K (α.about v.pt)).pow ι) := by
  have d := v.disjoint_about b α
  rw [← excess_sup_kernel_eq_of_le_kernel v b e (S := value v T α B S) inf_le_right o, ← excess_sup_of_le₂ le_sup_right, value, inf_sup_assoc_of_le _ le_sup_right, ← pow_sup,
    ← T.K_inf (by simp [sup_eq_add d.symm, e]), d.symm.eq_bot, Divisor.bot_eq_zero, inf_eq_left.2 (sup_le l (pow_mono (T.K_le _))), excess_sup_of_le₂ le_sup_right]

variable (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites)

include m in
theorem field_value (b : v.Div B) (s : v.const S) : v.field (value v T α B S) :=
  v.field.inf (v.field.sup (v.const_le s) (v.field.pow (v.field_K m α))) (v.field.pow (v.const_le (v.const_K m b)))

include m m' d

theorem small_move (p : 0 < E.mass) (e : E.mass = T.width) (l : T.width ≤ T'.width) (A B : Divisor G P) :
    Small fun α => exc (T.K A ⊓ T'.K (cut E α + B)) (T.K (cut E α) ⊓ T'.K (A + B) ⊔ T.D T' α) := fun η q => by
  obtain h | h := le_or_gt T.width A.mass
  · exact .of_forall fun α => by simp [T.K_eq_bot.2 h, excess_eq_zero₂.2, q]
  obtain k | k := lt_or_ge T'.width (T.width + B.mass)
  · filter_upwards [thin_cut p, thin_Ioo (sub_pos.2 k)] with α a b
    simp [T'.K_eq_bot.2 (show _ ≤ (cut E α + B).mass by rw [mass_add]; linarith [b.2]), excess_eq_zero₂.2, q]
  have u := ((Uniform.of_finite (Set.finite_singleton E)).smul 1).add (.of_finite (s := {0, A, B, A + B}) (by simp))
  have z := mul_pos T.unit_pos T'.unit_pos
  filter_upwards [thin_cut p, thin_Ioo (sub_pos.2 h), C.excess_move_zeros_le u (T.width + T'.width) (div_pos q z)] with α a b c
  have i : cut E α ∈ Set.image2 (· • ·) (.Iic (1 : ℝ)) {E} := ⟨_, sub_le_self _ (div_nonneg α.mass_nonneg p.le), E, rfl, rfl⟩
  have j : 0 ∈ Set.image2 (· • ·) (.Iic (1 : ℝ)) {E} := ⟨0, by simp, E, rfl, Divisor.ext (by simp)⟩
  refine (c T m.1 T' m'.1 d le_rfl A ⟨_, j, A, by simp⟩ _ ⟨_, i, B, by simp, rfl⟩ (cut E α) ⟨_, i, 0, by simp⟩ (A + B) ⟨_, j, A + B, by simp⟩
    (add_left_comm ..).le α.mass ⟨b.1.le, le_rfl⟩ (a.trans e).le (by rw [mass_add]; linarith [b.2])).trans_eq ?_
  rw [sub_self, mul_zero, add_zero, ← mul_assoc, mul_div_cancel₀ _ z.ne']

theorem small_mark (p : 0 < E.mass) (e : E.mass = T.width) (l : T.width ≤ T'.width) (A B) (o : On T.sitesᶜ Y ∧ On T'.sitesᶜ Y)
    {X : Profile G → Ω.Sub ι} (x : ∀ α, X α ≤ (T.K 0).pow ι) (x' : ∀ α, X α ≤ (T'.K (cut E α + 0)).pow ι)
    (a : ∀ α, X α ≤ Y ⊔ (T.K A).pow ι) (b : ∀ α, X α ≤ Y ⊔ (T'.K (cut E α + B)).pow ι) :
    Small fun α => exc (X α) (T'.mark (A + B) Y ⊓ (T.K (cut E α)).pow ι ⊔ (diag v T T' α).pow ι) := by
  refine (((small_move v m m' d p e l A B).mul (rk_nonneg (⊤ : Ω.Sub ι))).add ((small_move v m m' d p e l 0 0).mul (rk_nonneg Y))).mono
    (.of_forall fun α => le_trans (excess_mono₃ ?_ ?_) ((excess_sup_sup ..).trans
      (add_le_add (excess_diag_le_rk_mul v (Class.top _) (Class.top _) ..) (excess_diag_le_rk_mul v o.1 o.2 ..))))
  · rw [top_inf_eq, ← sup_inf_assoc_of_le _ (pow_mono (inf_le_inf (T.K_le A) (T'.K_anti (by simp)))), sup_comm,
      sup_pow_inf (indep_K o.1 _) (indep_K o.2 _), pow_inf]
    exact le_inf (le_inf (a α) (b α)) (le_inf (x α) (x' α))
  · rw [← sup_sup_distrib_right, top_inf_eq, pow_inf, pow_inf, add_zero, Frame.mark]
    exact sup_le_sup_right (le_inf (sup_le_sup inf_le_right (inf_le_inf_left _ inf_le_right)) (sup_le inf_le_left (inf_le_right.trans inf_le_left))) _

theorem small_marks (p : 0 < E.mass) (e : E.mass = T.width) (l : T.width ≤ T'.width) (f : M.Finite) (o : ∀ m ∈ M, On T.sitesᶜ m.2 ∧ On T'.sitesᶜ m.2)
    {X : Profile G → Ω.Sub ι} (x : ∀ α, X α ≤ (T.K 0).pow ι) (x' : ∀ α, X α ≤ (T'.K (cut E α + 0)).pow ι)
    (h : ∀ n ∈ M, ∃ A B, A + B = n.1 ∧ (∀ α, X α ≤ n.2 ⊔ (T.K A).pow ι) ∧ ∀ α, X α ≤ n.2 ⊔ (T'.K (cut E α + B)).pow ι) :
    Small fun α => exc (X α) (T'.marks M ⊓ (T.K (cut E α)).pow ι ⊔ (diag v T T' α).pow ι) := by
  have one := fun A B Y o => small_mark v m m' d p e l A B (Y := Y) o x x'
  refine f.induction_on_subset (motive := fun L _ => Small fun α => exc (X α) (T'.marks L ⊓ (T.K (cut E α)).pow ι ⊔ (diag v T T' α).pow ι)) _ ?_ ?_
  · simpa [Frame.mark] using one 0 0 ⊥ (by simp) (by simpa using x) (by simpa using x')
  · intro n L i
    obtain ⟨A, B, s, a, b⟩ := h n i
    have := s ▸ one A B n.2 (o n i) a b
    intro _ _ h
    refine (this.add h).mono ((thin_cut p).mono fun α a => ?_)
    rw [Frame.marks, iInf_insert, inf_left_comm, inf_sup_of_disjoint (by rw [← pow_inf, diag_inf_K v d (a.trans e).ge, pow_bot])]
    exact excess_inf_le₂ ..

theorem exists_mul (b : v.Div B) (e : B.mass + α.mass = T.width) (w : T.width = T'.width) (s : v.const S) (o : On T'.sitesᶜ S)
    (y : v.const Y) (l : Y ≤ (T.K B).pow ι) : ∃ Z ≤ Y, v.const Z ∧ Sec T' v.pt Z (value v T α B S) ∧
      rk S * (T'.unit * α.mass) ≤ rk Z + exc (S ⊓ (T'.K B).pow ι) (Y ⊔ (diag v T T' α).pow ι) := by
  have := const_diag v m m' α
  have := v.const_K m' b
  have f (E) : On T'.sitesᶜ (T.K E) := On.compl (T.on_K E) d.symm
  refine ⟨(S ⊓ (T'.K B).pow ι ⊔ (diag v T T' α).pow ι) ⊓ Y, inf_le_right, by in_class,
    ((Sec.of_le inf_le_left).sup (sec_diag v m m' d α).pow).inf (.of_le l) (by in_class) (by in_class), ?_⟩
  rw [← rk_K_cut (e.trans w), ← rk_inf_pow (indep_K o B)]
  refine rk_le_rk_sup_inf ?_ _
  rw [inf_left_comm, ← pow_inf, diag_inf_K' v d (e.trans w).ge]; simp

theorem exists_value (p : 0 < T.width) (w : T.width = T'.width) (k : v.IsMarking M) (o : ∀ m ∈ M, On T.sitesᶜ m.2 ∧ On T'.sitesᶜ m.2)
    (a : On T.sitesᶜ A) (a' : On T'.sitesᶜ A) (q : 0 < ε) : ∀ᶠ α in thin G, ∀ S, v.const S → S ≤ T.marks M → ∃ V Z, v.dom T' V ∧ v.const Z ∧
      Z ≤ T'.marks M ∧ Sec T' v.pt Z V ∧ rk S / T.unit ≤ rk Z / T'.unit + ε ∧ exc V A = dev T v.pt S A α ∧ rk V = dev T v.pt S ⊥ α := by
  obtain ⟨E, r, e, -⟩ := v.exists_div 0 p.le
  have u := T.unit_pos; have u' := T'.unit_pos
  filter_upwards [thin_cut (e ▸ p : 0 < E.mass), thin_mass_pos, small_marks v m m' d (X := fun α => T.marks M ⊓ (T'.K (cut E α + 0)).pow ι)
    (e ▸ p) e w.le k.finite o (fun _ => inf_le_left.trans marks_le) (fun _ => inf_le_right)
    (fun n i => ⟨n.1, 0, add_zero _, fun _ => (le_marks.1 inf_le_left).2 n i, fun _ => le_sup_of_le_right inf_le_right⟩)
    (ε * T.unit * T'.unit) (by positivity)] with α h pos small S s l
  wlog f : On T'.sitesᶜ S generalizing S
  · obtain ⟨R, sub, c, i⟩ := On.exists_countable_family (S := T'.sitesᶜ) (X := ![A, T.marks M])
      (by simpa using ⟨a', on_marks d.subset_compl_right fun m i => (o m i).2⟩)
    obtain ⟨g, L, fix, -, -, dL, oL⟩ := exists_perm_fresh (T.countable.union c) T'.countable S
    have j (n) := On.fixed (On.inr (i n)) fix
    have z {X} (x : perm g X = X) : dev T v.pt (perm g S) X = dev T v.pt S X := by
      rw [← valueExcess_move_perm g (S := S), x, move_eq fun s h => fix s (.inl h)]
    rw [← z (X := A) (j 0), ← z (X := ⊥) (by simp), ← (perm g).rk_eq S]
    exact this _ (by simpa) (((perm g).mono l).trans_eq (j 1))
      (On.mono oL (Set.union_subset (Set.union_subset d.subset_compl_right sub) dL.subset_compl_left))
  rw [add_zero] at small
  have b := r.mono (cut_le E α)
  generalize cut E α = B at *
  rw [e] at h
  obtain ⟨Z, le, z, sec, big⟩ := exists_mul v m m' d b h w s f (v.const.inf (const_marks m' k) (v.const.pow (v.const_K m b))) inf_le_right
  set V := value v T α B S
  obtain ⟨R, cR, oZ, oV, oA, oM, oT⟩ := Site.exists_large ((eventually_on Z).and ((eventually_on V).and ((eventually_on A).and
    ((eventually_on (T'.marks M)).and (Site.eventually_subset T'.countable)))))
  obtain ⟨c, i, new⟩ := v.rich.exists_cancel (Class.bot _) (v.const_K m b) (bot_lt_iff_ne_bot.2 (T.K_eq_bot.not.2 (by linarith)))
    T.countable (by simp) (T.on_K B) cR
  have off {X : Ω.Sub ι} (a : On T.sitesᶜ X) (b : On R X) : On (T.sites ∪ c.new)ᶜ X := Set.compl_union .. ▸ On.inter a (On.compl b new)
  have ex {X} (x : On T.sitesᶜ X) (y : On R X) : exc (c.down V) X = dev T v.pt S X α := by
    rw [c.excess_down_left_eq_div (On.compl oV new) (off x y), inf_eq_left.2 (show V ≤ _ from inf_le_right), pow_bot, sup_bot_eq, excess_value v b h (l.trans marks_le) x,
      rk_bot, sub_zero, rk_K_cut h, dev]
  refine ⟨c.down V, c.down Z, ⟨(i.mono v.const_le).down (Class.bot _) (field_value v m b s), ?_⟩, i.down (Class.bot _) z, ?_, ?_, ?_, ex a oA,
    by simpa using ex (X := ⊥) (by simp) (by simp)⟩
  · have x (E) : On T'.sitesᶜ (T.K E) := On.compl (T.on_K E) d.symm
    exact c.on_down_of_subset (by unfold V value; in_class) d.subset_compl_right (new.mono_right oT).subset_compl_right
  · exact (c.down_mono (le.trans inf_le_left)).trans (c.down_off (off (on_marks d.subset_compl_left fun m i => (o m i).1) oM)).le
  · refine sec.of_excess_le_mul (rk (T.K B) - rk (⊥ : Ω.Sub Unit))⁻¹ fun E => ?_
    have t : On T'.sites ((T'.K E).pow ι) := Class.pow _ (T'.on_K E)
    rw [← c.down_sup_off (On.compl oV new) (off (On.compl t d) (On.mono t oT)) inf_le_right]
    exact c.excess_down_le (On.compl oZ new) (On.compl (Class.sup _ oV (On.mono t oT)) new)
  · rw [c.rk_down (On.compl oZ new), inf_eq_left.2 (le.trans inf_le_right), pow_bot, excess_bot₂, rk_bot, sub_zero, rk_K_cut h]
    have := (excess_mono₃ (inf_le_inf_right _ l) le_rfl).trans small
    field_simp; linarith

end Maass.Roch
