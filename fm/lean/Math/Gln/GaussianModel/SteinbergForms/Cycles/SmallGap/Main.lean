import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.Presentation
import Gln.GaussianModel.SteinbergForms.Cycles.SmallGap.SplitQuotientRounding

noncomputable section
namespace SteinbergForms.Cycle.Small
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter
open GaussianFoundations.Laurent (Op)
open SteinbergForms.Twigs (mat mat_mul mat_apply op_mul op_sum op_one op_zero op_sub op_add op_neg)
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι α β : Type} [MulAction G P] [Fintype ι] [Fintype α] [Fintype β]
  {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F} {A U V : Set Site} {E E' : 𝒜.Line}
set_option linter.unusedSectionVars false
variable {v w : ℝ} {n : ℕ} {Y : Complex Ω G P ι Unit} {M T : Stop Ω G P ι} {O : Set Site}

theorem exists_countable {Z : Complex Ω G P ι α} {f} (z : Z.Valid F A) (h : Y.IsMap Z f F A) (k : ∀ a, (Z.term a).IsSumOfHangingFrames F A) (u : U.Countable) (s : U ⊆ A) :
    ∃ V ⊆ A, V.Countable ∧ U ⊆ V ∧ Z.Valid F V ∧ Y.IsMap Z f F V ∧ ∀ a, (Z.term a).IsSumOfHangingFrames F V := by
  choose T C v t e e' using k
  suffices ∃ W : Set Site, W.Countable ∧ U ∪ Z.sites ⊆ W ∧ ∀ a, On W (Z.source a) ∧ On W (Z.rel a) ∧ On W (Z.d a).graph ∧ On W (f a).graph ∧
      ∀ i, (T a i).sites ⊆ W ∧ On W (C a i) by
    obtain ⟨W, c, l, o⟩ := this; choose o₁ o₂ o₃ o₄ o₅ o₆ using o; rw [Set.union_subset_iff] at l
    have i {n} [Finite n] {X : Ω.Sub n} {B} (a : On W X) (b : On (A \ B) X) : On ((W ∩ A) \ B) X := Set.inter_sdiff_assoc .. ▸ On.inter a b
    exact ⟨W ∩ A, by simp, c.mono (by simp), Set.subset_inter l.1 s, { z with
        term a := { z.term a with sites := Set.subset_inter l.2 (z.term a).sites, on_source := i (o₁ a) (z.term a).on_source, on_rel := On.inter (o₂ a) (z.term a).on_rel }
        on_d a := i (o₃ a) (z.on_d a) }, { h with on_f a := i (o₄ a) (h.on_f a) },
      fun a => ⟨T a, C a, v a, fun j => ⟨(t a j).1, fun _ m => ((t a j).2.1 m).imp_left (.intro (o₅ a j m)), i (o₆ a j) (t a j).2.2⟩, e a, e' a⟩⟩
  obtain ⟨W₁, c₁, o₁⟩ := exists_on_family Z.source; obtain ⟨W₂, c₂, o₂⟩ := exists_on_family Z.rel; obtain ⟨W₃, c₃, o₃⟩ := exists_on_family (Z.d · |>.graph)
  obtain ⟨W₄, c₄, o₄⟩ := exists_on_family (f · |>.graph); obtain ⟨W₅, c₅, o₅⟩ := exists_on_family C.uncurry
  exact ⟨_, (u.union Z.countable).union (((c₁.union c₂).union (c₃.union c₄)).union (c₅.union (Set.countable_iUnion (T.uncurry · |>.countable)))), Set.subset_union_left,
    fun a => ⟨On.inr (On.inl (On.inl (On.inl (o₁ a)))), On.inr (On.inl (On.inl (On.inr (o₂ a)))), On.inr (On.inl (On.inr (On.inl (o₃ a)))),
      On.inr (On.inl (On.inr (On.inr (o₄ a)))), fun i => ⟨fun _ m => .inr (.inr (.inr (Set.mem_iUnion_of_mem (a, i) m))), On.inr (On.inr (On.inl (o₅ (a, i))))⟩⟩⟩

theorem exists_const (i : A.Infinite) {t : ℝ} (p : 0 ≤ t) (l : t ≤ 1) : ∃ Q : Ω.Sub Unit, F.const Q ∧ On A Q ∧ rk Q = t := by
  obtain ⟨Q, c, -, r⟩ := Twigs.exists_rk_off (a := Unit) F.rich Set.countable_empty p (by simpa)
  obtain ⟨V, v, o⟩ := exists_on Q; obtain ⟨n, j⟩ := Set.countable_iff_exists_injOn.1 v
  obtain ⟨g, e⟩ := Site.exists_extend v ((Subtype.val_injective.comp i.natEmbedding.injective).comp_injOn j)
  exact ⟨perm g Q, F.const.perm_mem g c, On.mono (On.image o g) (Set.image_subset_iff.2 fun x k => show g x ∈ A from e x k ▸ Subtype.prop _), by simpa⟩

theorem Cuts.twist {r L} (k : Cuts r E' V) (l : 𝒜.IsLine L ∧ 𝒜.sites L ⊆ U) (e : 𝒜.IsLine E) (d : Disjoint U V) (o : Disjoint (U ∪ V) (𝒜.sites E)) :
    r ∈ 𝒜.Hom (L * E) (L * E' * E) := by
  have := k.sites; have := k.on; have := l.2
  exact twist_mem (by simpa [mul_comm E'] using twist_mem k.mem l.1 (by rw [𝒜.sites_one]; sites) (by sites)) e (by rw [𝒜.sites_mul]; sites) (by sites)

variable (G ι) in
def cost : ℝ := (dim G ι + 1) * 2 ^ (dim G ι + 1)

def Pre.Around [DecidableEq α] (X : Pre 𝒜 α) (w : ℝ) (a : ℕ) (x : ι × Fin 2 → ℝ) (η : ℝ) : Prop :=
  ∀ k ≤ dim G ι + 1, ∀ j ∈ Set.Icc a (a + dim G ι), X.HomologyLe j (x + k • fun _ => w + w) η

set_option maxHeartbeats 800000 in
theorem Presented.exists_complex [Fact 𝒜.Tied] [IsRich Ω] {X : Pre 𝒜 Unit} {e C f x u} {l : β → _} (y : Presented Y X e U w) (h : X.IsMap (view C) f U)
    (split : SplitsPaths 𝒜 v n w) (pw : 0 < w) (first : Y.IsSlim F u) (slim : M.IsSlim F u) (root : ∀ i s, (M.frame i).width s = 𝒜.width (X.line ()) (i, s) + x (i, s))
    (wide : ∀ i s, (dim G ι + 1) * (w + w) + 1 ≤ 𝒜.width ((X.cone (view C) f).line i) s + x s) (deg : ∀ i, C.deg i ≤ -3)
    (p : ∀ j, IsPath F v ∅ (T :: l j) ∧ Turns S (M :: T :: l j) ∧ (l j).length < n ∧ sitesOf (T :: l j) ⊆ T.sites ∪ A) {j₀} (nil : l j₀ = []) (cA : A.Countable)
    (d : Disjoint (T.sites ∪ A) (U ∪ M.sites)) (dM : Disjoint M.sites U) (dT : Disjoint A T.sites) (k : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (Z : Complex Ω G P ι I) (g : _), Z.Valid F Aᶜ ∧ (Y.along [M, T]).IsMap Z g F Aᶜ ∧ (∀ a, (Z.term a).IsSumOfHangingFrames F Aᶜ) ∧ (∀ a ≤ 1, Z.source a = ⊥) ∧
      ∀ j, ∀ a ≤ k, ∀ η ≥ 0, letI δ := M.unit * (cost G ι * (rk (spaces (T :: l j)) * η))
        ((view C).Around w (a + 2) x η → (Z.along (l j)).homology (a + 1) ≤ δ) ∧
          ((X.cone (view C) f).Around w (a + 3) x η → (((Y.along [M, T]).cone Z g).along (l j)).homology (a + 2) ≤ δ) := by
  choose path turns len sub using p
  have c₀ := (T.countable.union cA).union (y.valid.countable.union M.countable)
  obtain ⟨E, line, rfl, dE⟩ := 𝒜.exists_apart x c₀
  obtain ⟨W, cW, inf, dW⟩ : ∃ W : Set Site, W.Countable ∧ W.Infinite ∧ Disjoint (T.sites ∪ A ∪ (U ∪ M.sites) ∪ 𝒜.sites E) W :=
    have ⟨f, i, d⟩ := Site.exists_new ℕ (c₀.union (𝒜.countable E))
    ⟨_, Set.countable_range f, Set.infinite_range_of_injective i, Set.disjoint_right.2 (Set.forall_mem_range.2 d)⟩
  have (j : β) : ∃ (c r : _) (L : 𝒜.Line) (V : _), Disjoint V (U ∪ M.sites ∪ (𝒜.sites E ∪ W)) ∧ Images (reverse M.cell T (l j)) c r L V w :=
    have ⟨z, q, a, b, _, o⟩ := reverse_onPath slim (path j) (turns j)
    have ⟨_, _, _, _, _, d, i⟩ := split.exists_images (fun _ => o) a (b.trans_le (len j)) (fun _ => z) (countable_sitesOf _) pw.le
      ((y.valid.countable.union M.countable).union ((𝒜.countable E).union cW)) (by clear * - d dE dW sub; sites [sub j])
    ⟨_, _, _, _, d, i 0⟩
  choose _ r L V dV im using this
  have ln (i : C.ι) := (h.source.line i).2
  obtain ⟨b, lb, low⟩ := ((eventually_ge_atTop (k + 3)).and (eventually_all.2 fun i => eventually_ge_atTop (C.deg i).natAbs)).exists
  have dU : Disjoint U (𝒜.sites E) := by clear * - d dM dE dW dV; sites
  have oM : Disjoint M.sites (U ∪ 𝒜.sites E) := by clear * - d dM dE dW dV; sites
  have dUV (j) : Disjoint U (V j) := by clear * - d dM dE dW dV; sites [dV j]
  have dVE (j) : Disjoint (U ∪ V j) (𝒜.sites E) := by clear * - d dM dE dW dV; sites [dV j]
  have oV (j) : Disjoint M.sites (U ∪ V j ∪ 𝒜.sites E) := by clear * - d dM dE dW dV; sites [dV j]
  have lt (i s) := (lt_add_one _).trans_le (wide i s)
  have pos (i s) := (lt i s).trans_le' (show 0 ≤ _ by positivity)
  have one (i) : 1 ≤ 𝒜.width ((X.cone (view C) f).line i * E) := by rw [𝒜.width_mul]; exact fun s => le_of_add_le_of_nonneg_right (wide i s) (by positivity)
  have pX : ∀ i s, 0 < 𝒜.width (X.line i) s + 𝒜.width E s := (pos <| .inl ·)
  have pC : ∀ i s, 0 < 𝒜.width ((view C).line i) s + 𝒜.width E s := (pos <| .inr ·)
  have oX : 1 ≤ 𝒜.width (X.line () * E) := one (.inl ())
  have e₁ := large_subset (𝒜 := 𝒜) (A := M.sites) ((T.countable.union cA).union cW) (by clear * - d dW; sites)
  have e₂ (j a) := y.large_reads line dU oM oX (im j) M.countable (by clear * - dV; sites [dV j]) pw (by rw [𝒜.width_mul]; exact lt (.inl ())) a
  have e₃ (j i) := (im j).large_reads (L := (view C).line i * E) M.countable (by clear * - dV; sites [dV j]) pw.le
    ⟨𝒜.isLine_mul.2 ⟨(h.source.line i).1, line, dU.mono_left (ln i)⟩, fun s => one_pos.trans_le (one (.inr i) s), by
      rw [𝒜.sites_mul]; refine Disjoint.mono_right (Set.union_subset_union_left _ (ln i)) ?_; clear * - oM dV; sites [dV j]⟩
    (one (.inr i)) (by rw [𝒜.width_mul]; exact fun s => (lt (.inr i) s).trans_le' (by gcongr; linarith))
  have e₄ (j) := ((h.target.mul (im j).cuts (dUV j)).within line (dVE j) (oV j) pX).and (((h.source.mul (im j).cuts (dUV j)).within line (dVE j) (oV j) pC).and
    (((Set.finite_Iic b).eventually_all.2 fun a _ => e₂ j a).and (eventually_all.2 (e₃ j))))
  obtain ⟨R, ⟨⟨wX, wC, inside, diff⟩, tests⟩, base⟩ := exists_real (((h.target.within line dU oM pX).and ((h.source.within line dU oM pC).and
    (e₁.and ((Set.finite_Iic b).eventually_all.2 fun a _ => y.large_diff line dU oM oX a)))).and (eventually_all.2 e₄))
    (X.line () * E) M.toTuple (by rintro _ ⟨⟩; rw [𝒜.width_mul]; exact ⟨le_rfl, fun i => ⟨slim.mem i, root i⟩⟩)
  clear e₁ e₂ e₃ e₄; replace base := base _ rfl; have := R.sec.scale_pos; have := M.unit_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (M.unit / R.sec.scale); have pN : (0 : ℝ) < N := hN.trans' (by positivity)
  obtain ⟨Q, cQ, oQ, rQ⟩ := exists_const (F := F) inf (by positivity) ((div_le_one pN).2 hN.le)
  choose! c const on unit eq using fun L => Real.exists_coeff (R := R) (L := L)
  have s : Setting U E R (T.sites ∪ A ∪ W) Q b M Y X C f e (c · ⊓ Q) := ⟨y.complex, y.proj, h, wX, wC, fun i => by have := low i; omega, (one <| .inr ·), inside, by clear * - d dE dW; sites, On.inr oQ,
    base, fun L m => ⟨F.const.inf (const L m) cQ, by rw [eq L m, inf_right_comm], fun _ o => Class.inf _ (On.inl (on L m)) (On.inr o)⟩, diff⟩
  have t (j) : Tests U E (L j) R (T.sites ∪ A ∪ W) Q b M T (l j) (r j) Y X C e := by
    obtain ⟨a, b, c, d'⟩ := tests j; replace dV := dV j; replace sub := sub j
    refine ⟨⟨_, W, by clear * - d dM dE dW dV sub inside oQ; sites, by clear * - d dM dE dW dV sub inside oQ; sites, oQ, a, b, fun _ h => h.cone.mul (im j).cuts (dUV j)⟩, fun i m => ?_,
      fun i => reverse_top (T := T) ▸ d' i _ ⟨b.mem i, b.mem' i, ?_, On.mono (On.inr (im j).cuts.on) b.sub⟩ Q (by clear * - d dM dE dW dV sub inside oQ; sites), ⟨v, path j⟩, (List.forall_mem_cons.1 (turns j)).2, by clear * - d dM dE dW dV sub inside oQ; sites, by clear * - d dM dE dW dV sub inside oQ; sites⟩
    · have k := c i m a Q (by clear * - d dM dE dW dV sub inside oQ; sites); rw [base, reverse_top] at k; have z := y.complex.term i
      rw [show (Y.along _).rel i = _ from congrArg Term.rel Complex.along_term, Term.along_cons, along_rel (U := U ∪ M.sites) (List.forall_mem_cons.1 (turns j)).2
        ⟨On.mono z.on_top (show U ⊆ _ \ M.sites by clear * - d dM dE dW dV sub inside oQ; sites), z.on_null M.toTuple id 1⟩ Set.subset_union_right ((path j).off (by clear * - d dM dE dW dV sub inside oQ; sites)), Term.hang_top, Term.hang_toStop, pow_unit, inf_assoc _ M.space,
        inf_eq_right.2 ((Term.null_le (reverse_onPath slim (path j) (turns j)).1.rel_le).trans (inf_le_right.trans (pow_unit _).le))]; exact k
    · exact (im j).cuts.twist (h.source.line i) line (dUV j) (dVE j)
  clear tests
  obtain ⟨valid, hung, map⟩ := s.isMap (A := A) (nil ▸ t j₀) slim (by clear * - dW oQ; sites) dT (by clear * - dW oQ; sites)
  have m := wX.mem (); have big := wX.sub; have off := Real.off m; replace unit := unit _ m; replace on := on _ m; rw [base] at unit on off
  obtain ⟨p, pack⟩ := exists_packs (κ := Fin N) (s.coeff _ m).1 c₀ (by clear * - dW oQ on inside big; sites) (by
    rw [Indep.rk_inf (by clear * - dW oQ on inside big; sites), rQ, ← unit, Fintype.card_fin]; have := left_ne_zero_of_mul (unit.trans_ne R.sec.scale_pos.ne'); field_simp)
  have z (j) : (Y.along (M :: T :: l j)).Valid F (T.sites ∪ A ∪ (U ∪ M.sites)) :=
    (y.complex.along (l := M :: T :: l j) (first.mono (le_max_left u v)) ⟨slim.mono (le_max_left ..), dM.symm, ((path j).mono (le_max_right ..)).off (by clear * - d sub; sites [sub j])⟩).1.mono
      (by rw [sitesOf_cons]; clear * - d sub; sites [sub j])
  refine ⟨_, inferInstance, _, _, valid_copies valid, pack.isMap (nil ▸ z j₀) map (Twigs.hasMap_mat fun i j => On.mono (pack.mem i j).2 (Set.compl_subset_compl.2 fun _ m => .inl (.inr m))), (isSumOfHangingFrames_copies <| hung ·),
    fun a l => eq_bot_iff.2 fun x m => Lin.Sub.mem_bot.2 (funext fun i => (s.mem_source.1 (mem_rows.1 m i.1)).2 i.2 (by have := deg i.2; omega)), fun j a le η pη => ?_⟩
  have scale {x y z : ℝ} (a : x ≤ rk Q * R.sec.scale * y) (b : y ≤ z) : Fintype.card (Fin N) * x ≤ M.unit * z := by
    grw [a, ← b, rQ, Fintype.card_fin]; exact le_of_eq (by field_simp)
  rw [← reverse_top (ψ := M.cell)]; constructor <;> intro near
  · rw [copies_along, homology_copies]
    exact scale (s.homology_le (t j)) ((im j).le_mul h.source (split_view y.valid.countable) (dUV j) pw pη (lt <| .inr ·) near (h.source.mul (im j).cuts (dUV j)) line (dVE j) rfl)
  rw [Complex.cone_along (by rfl), copies_along]
  refine (pack.homology_le (z j) (by change (Complex.term _ 0).toStop = (Complex.term _ 0).toStop; simp only [Complex.along_term, Term.along_toStop, List.getLastD_cons]; rfl)
    fun x i => ((s.coeff _ m).2.1.ge (s.diff_mem_top_along (t j) i).2.1.1.1).1).trans (scale (s.cone_le (t j) (by omega)) ?_)
  exact (im j).le_mul h.cone (y.split.cone (split_view y.valid.countable)) (dUV j) pw pη lt near (h.cone.mul (im j).cuts (dUV j)) line (dVE j) rfl

theorem isPath_of_le {l : List (Stop Ω G P ι)} (p : IsPath F v U l) (h : ∀ T ∈ l, ∀ i a, (T.frame i).width a ≤ w) : IsPath F w U l := by
  induction l generalizing U with
  | nil => trivial
  | cons T l r => rw [List.forall_mem_cons] at h; exact ⟨{ p.1 with width i a := ⟨(p.1.width i a).1, h.1 i a⟩ }, p.2.1, r p.2.2 h.2⟩

set_option maxHeartbeats 400000 in
variable (G ι) in
theorem exists_small (k : ℕ) : ∃ c : ℕ, ∀ v : ℝ, ∀ t > 0, ∃ (w : ℝ) (W : Finset (ι → Width)), (∀ u ∈ W, ∀ i a, max 1 v ≤ u i a) ∧ ∀ v' ≥ v, ∃ C,
    ∀ {Ω K : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor K] [Complete K] {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {𝒜 : FormsOn K ι F}
      [Fact 𝒜.Tied] {U R n} {Y : Complex Ω G P ι Unit} {M T : Stop Ω G P ι} {p l η}, SplitsPaths 𝒜 (max v 2) n t → U.Countable → Y.Valid F U → IsPath F v ∅ p →
      p.length ≤ n → (∀ a, (Y.term a).OnPath F U p) → IsPath F v' U (M :: T :: l) → l.length + 2 ≤ n → (∀ i a, w ≤ (M.frame i).width a) →
      (∀ X ∈ T :: l, ∀ i a, (X.frame i).width a ≤ v) → Turns S (M :: T :: l) → 0 ≤ η →
      (∀ u ∈ W, ∃ N : Tuple Ω G P ι, Disjoint U N.sites ∧ (∀ i, N.frame i ∈ F.frames ∧ (N.frame i).width = u i) ∧ ∀ a < 2 * c, Y.gap N (a + 1) ≤ η) →
      Set.Countable R → Disjoint (U ∪ sitesOf (M :: T :: l)) R → ∀ ends : Finset (Tuple Ω G P ι), (∀ N ∈ ends, Stop.IsSlim ⟨N, 0⟩ F 2 ∧ N.sites ⊆ R) → ∀ ε > 0,
        ∃ (I : Type) (_ : Fintype I) (A : Complex Ω G P ι I) (f : _) (V : Set Site), V.Countable ∧ U ∪ M.sites ∪ T.sites ⊆ V ∧ IsPath F v' V l ∧
          Disjoint V R ∧ A.Valid F V ∧ (Y.along [M, T]).IsMap A f F V ∧ (∀ a, (A.term a).IsSumOfHangingFrames F V) ∧ (∀ a ≤ 1, A.source a = ⊥) ∧
          (∀ l', l' <+: l → ∀ a ≤ 1 + c + k, (A.along l').homology a ≤ C * η * rk (spaces (M :: T :: l')) + ε) ∧
          ∀ N ∈ ends, ∀ a ∈ Finset.Icc (1 + c) (1 + c + k), (((Y.along [M, T]).cone A f).along l).gap N a ≤ ε := by
  classical
  obtain ⟨c, T₀, round⟩ := exists_round G ι (k + dim G ι + 1)
  refine ⟨c + 2, fun v w pw => ?_⟩
  obtain ⟨t, round⟩ := round w pw.le
  have pD : (0 : ℝ) ≤ (dim G ι + 1) * w := by positivity
  obtain ⟨x, xt, xv, xw⟩ := ((eventually_gt_atTop t).and ((eventually_ge_atTop (max 1 v)).and (eventually_ge_atTop ((dim G ι + 1) * w + 1)))).exists
  refine ⟨x + T₀ + ((dim G ι + 1) * (w + w) + 1), .image (fun (j : ℕ) _ _ => x + j) (.range (dim G ι + 1)), Finset.forall_mem_image.2 fun _ _ _ _ => xv.trans (by simp), fun v' lv => ?_⟩
  obtain ⟨B, pB, round⟩ := round (v' + (dim G ι + 1) * (w + w))
  have pC : 0 < cost G ι := by unfold cost; positivity
  refine ⟨cost G ι * B, ?_⟩
  intro Ω K _ _ _ _ _ P _ S F 𝒜 _ U R n Y M T p l η split u y hp lp path q ll wide narrow turns pη gaps cR dR ends slim ε pε
  choose N dN wN gap using fun j : Fin (dim G ι + 1) => gaps _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 j.2))
  have cA := ((countable_sitesOf (M :: T :: l)).union cR).union (Set.countable_iUnion (N · |>.countable))
  obtain ⟨X, e, V₁, s₁, d₁, width, pre⟩ := split.exists_presented path (hp.mono (le_max_left ..)) lp y u pw.le cA
    ((q.disjoint.union_right (dR.mono_left Set.subset_union_left)).union_right (Set.disjoint_iUnion_right.2 dN)) fun _ => x
  have lim : Tendsto (cost G ι * ·) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := ((continuous_const_mul _).tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
  obtain ⟨δ, pδ : 0 < δ, small, tiny⟩ := (eventually_mem_nhdsWithin.and ((lim.eventually_le_const pε).and
    (ends.eventually_all.2 fun N _ => lim.eventually_le_const (mul_pos pε N.unit_pos)))).exists
  obtain ⟨C, f, V, s, d, h, cells, le⟩ := round (η := η) pre.valid pre.split (by simp [width, xt]) (fun a i j m =>
    (pre.le_gap (N := N ⟨j, by omega⟩) (x := j) (Set.disjoint_iUnion_right.1 (Set.disjoint_union_right.1 d₁).2 _).symm (by simp [wN, width]) pw.le
      (fun _ => xw.trans (by simp [width]))).mono (gap _ (a + 1) (by omega))) pδ cA d₁
  clear round gaps
  have short := ((isPath_of_le q.2.2 narrow).mono (le_max_left v 2)).anti (Set.empty_subset _)
  have q₁ := q.2.1; have q₂ := q.2.2.2.1; have q₃ := q.2.2.2.2.disjoint; replace d := (Set.disjoint_union_right.1 d).1; simp only [sitesOf_cons] at d dR
  obtain ⟨I, _, Z, g, z, map, hung, zero, bound⟩ := (pre.mono h.target.countable s).exists_complex (x := fun s => (M.frame s.1).width s.2 - x) (T := T)
    (l := Sum.elim (fun j : Fin (l.length + 1) => l.take j) fun N : ends => l ++ [⟨N, 0⟩]) (j₀ := .inl 0) h split pw (((path 0).isSlim hp).mono lv) q.1 (by simp [width])
    (Sum.forall.2 ⟨fun _ s => by simp only [Pre.cone_line, Sum.elim_inl, width]; linarith [wide s.1 s.2, T₀.cast_nonneg (α := ℝ)],
      fun i s => by simp only [Pre.cone_line, Sum.elim_inr, view_line]; linarith [wide s.1 s.2, (cells i).2 s]⟩) (cells · |>.1)
    (Sum.forall.2 ⟨fun j => by
      have e := congrArg sitesOf (l.take_append_drop j); rw [← l.take_append_drop j] at short; rw [sitesOf_append] at e
      exact ⟨((isPath_append (l := T :: _)).1 short).1, fun X m => turns X ((((l.take_sublist j).cons_cons T).cons_cons M).subset m), by simp; omega,
        Set.union_subset_union_right _ fun _ m => .inl (e ▸ .inl m)⟩, fun N => by
      have := (slim _ N.2).2
      exact ⟨(isPath_append (l := T :: l) (l' := [⟨N, 0⟩])).2 ⟨short, (slim _ N.2).1.mono (le_max_right ..), by rw [sitesOf_cons]; dsimp only; clear * - this dR; sites, trivial⟩, (List.forall_mem_append (l₁ := M :: T :: l)).2 ⟨turns, by simp⟩,
        by simp; omega, by simp only [Sum.elim_inr, sitesOf_cons, sitesOf_append, sitesOf_nil]; clear * - this dR; sites⟩⟩) rfl ((countable_sitesOf l).union cR) (by clear * - d dR q₁ q₂ q₃; sites) (by clear * - d dR q₁ q₂ q₃; sites) (by clear * - d dR q₁ q₂ q₃; sites)
    (1 + (c + 2) + k)
  obtain ⟨W, off, cW, sub, z, map, hung⟩ := exists_countable z map hung ((u.union M.countable).union T.countable) (by clear * - d dR q₁ q₂ q₃; sites)
  have mem {j} (i : j ≤ dim G ι + 1) (s) : ((fun s : ι × Fin 2 => (M.frame s.1).width s.2 - x) + j • fun _ : ι × Fin 2 => w + w : _ → ℝ) s ∈
      Set.Ioc (T₀ : ℝ) (v' + (dim G ι + 1) * (w + w)) := by
    have : (j : ℝ) ≤ dim G ι + 1 := mod_cast i
    simp; constructor <;> nlinarith [wide s.1 s.2, (q.1.width s.1 s.2).2, j.cast_nonneg (α := ℝ)]
  have unit : M.unit ≤ rk (spaces [M]) := by simpa using ((isPath_append (l := [M])).1 q).1.units_le
  refine ⟨I, ‹_›, Z, g, W, cW, sub, q.2.2.2.2.off (by clear * - off; sites), by clear * - off; sites, z, map, hung, zero, fun l' i a la => ?_, fun N m a i => ?_⟩
  · have pos := rk_nonneg (spaces (M :: T :: l'))
    obtain _ | a := a
    · exact (excess_eq_zero₂.2 (show (Z.along l').top 0 ≤ _ by simp [along_top', show Z.top 0 = ⊥ by simp [Complex.top, zero]])).trans_le (by positivity)
    have b := (bound (.inl ⟨l'.length, Nat.lt_succ_of_le i.length_le⟩) a (by omega) (B * η + δ) (by positivity)).1 fun j p b m => by
      obtain _ | b := b; simp at m; exact (le b (by have := m.2; omega) _ (mem p)).1
    rw [Sum.elim_inl, ← List.prefix_iff_eq_take.1 i] at b; obtain ⟨_, rfl⟩ := i
    have e := ((isPath_append (l := M :: T :: l')).1 q).1.rk_spaces (p := [M]); have := rk_nonneg (spaces (T :: l'))
    grw [b, unit, ← small, ← mul_le_of_le_one_right (mul_pos pC pδ).le (rk_le_one (spaces (M :: T :: l')))]
    rw [show rk (spaces (M :: T :: l')) = _ from e]; exact le_of_eq (by ring)
  rw [Finset.mem_Icc] at i; obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ a by omega)
  have b := (bound (.inr ⟨N, m⟩) a (by omega) δ pδ.le).2 fun j p b m => by
    obtain _ | b := b; simp at m; exact (le b (by have := m.2; omega) _ (mem p)).2 (by have := m.1; omega)
  rw [Sum.elim_inr, Complex.along, List.foldl_append] at b
  refine (div_le_iff₀ N.unit_pos).2 (le_trans b ?_); have := rk_nonneg (spaces (T :: (l ++ [⟨N, 0⟩])))
  grw [unit, rk_le_one, rk_le_one]; simpa using tiny N m

def Serves (𝒜 : FormsOn K ι F) (β : ℝ) : Prop := 𝒜.Tied ∧ ∀ v k, SplitsPaths 𝒜 v k (max 1 (reach G ι (max (pathSize G ι v k) β) + 1))

theorem exists_serves [IsRich Ω] [S.Smooth] {𝒰} (X : F.Power 𝒰) (free : (𝒰 : Filter ℕ) ≤ atTop) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (_ : IsRich K) (𝒜 : FormsOn K ι X.ground), Serves 𝒜 S.bound :=
  have ⟨K, _, a, b, 𝒜, t, h⟩ := X.isLim.exists_splits (ι := ι) free; have := Fact.mk t
  ⟨K, _, a, b, 𝒜, t, fun v k T l p n => (splitsPaths X h v k T l p n).mono (countable_sitesOf _) le_rfl (le_max_right ..)⟩

end SteinbergForms.Cycle.Small
