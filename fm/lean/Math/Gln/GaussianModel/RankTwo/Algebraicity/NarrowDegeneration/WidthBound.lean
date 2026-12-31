import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.TranslatedIdeals
import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.PreservedOperations
import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.IntersectionInequalities

noncomputable section
namespace RankTwoForms.Algebraicity₂.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored Displacement HardSubspace₂ Lin.Sub Finset Surf
open scoped RealInnerProductSpace

variable {J : Type} [Fintype J] {R T : Set Site}

section
variable {k : Lin} [Tensor k] {σ : ℝ}

theorem isChart_graph (u : (Laurent.Op k)ˣ) : IsChart u.1.graph := ⟨Laurent.Op.graph_fst, (Laurent.Op.isPacking_iff.1 (Laurent.Op.isPacking_graph.2 u.isUnit)).2.2.2⟩

theorem Between.map {k' : Lin} [Tensor k'] {W : Maass.Partition k J} {P P' B B' Y} (b : Between W P σ B B' Y) (f : Emb k k') (h : ∀ X : k.Sub Unit, P X → P' (f X)) :
    Between (W.image f) P' σ (fun j => f (B j)) (fun j => f (B' j)) (f Y) :=
  ⟨fun j => h _ (b.low_mem j), fun j => h _ (b.high_mem j), fun j => f.mono (b.le j), fun j => f.mono (b.le_event j), f.map_finsetSup _ B ▸ f.mono b.low_le,
    f.map_finsetSup _ B' ▸ f.mono b.le_high, by simpa only [f.rk_eq] using b.gap⟩

variable [Complete k] {S : Surf k} {t : Twist S T} {W : Maass.Partition (Fun k) J} {A G : J → (Fun k).Sub Unit} {X : (Fun k).Sub Unit}

theorem Twist.excess_mix (a : ∀ j, t.Ideal (A j)) (w : W.In (On Tᶜ)) (g : ∀ j, On Tᶜ (G j)) (x : On Tᶜ X) :
    exc (W.mix G ⊓ W.mix A) (X ⊔ t.kernel) = t.rank * exc (W.mix G) X := by
  rw [← excess_inf_sup_of_on_compl₂ t.on_whole t.on_kernel (w.mix g) x, exc, sup_comm X, ← sup_assoc, t.mix_sup a w g, sup_assoc, inf_comm]; rfl

theorem Twist.width_le (a : ∀ j, t.Ideal (A j)) (w : W.In S.V.const.toClass) (g : ∀ j, S.V.const (G j) ∧ On Tᶜ (G j)) (l : ∀ j, G j ≤ W j) (x : S.V.Subsheaf X)
    (ox : On Tᶜ X) (u : X ≤ W.mix G) (y : J → Bool) {α : Bool → S.SystemClass₂} {v : Bool → ℝ} (p : ∀ s, Nef (α s))
    (h : ∀ s j, (if y j = s then 1 else 0) + v s ≤ dot (α s) (t.cls (A j))) :
    width (W.map y) X + exc (W.mix G) X * (1 + v true + v false) ≤ dot (α true + α false) (t.twisted (W.mix G ⊓ W.mix A) X) := by
  have n := Class.inf _ (w.mix fun j => (g j).1) (w.mix fun j => (a j).const)
  have i j : G j ⊓ A j ≤ W.mix G ⊓ W.mix A := by
    rw [← W.mix_inf, mix_eq_sup fun j => inf_le_of_left_le (l j)]; exact le_sup (f := fun j => G j ⊓ A j) (mem_univ j)
  have o : W.mix G ⊓ W.mix A ≤ t.whole := inf_le_of_right_le (t.mix_le a)
  generalize W.mix G ⊓ W.mix A = N at *
  rw [mix_eq_sup l] at u ⊢
  have b s : rk (({j | y j = s} : Finset J).sup G) - rk (X ⊓ W.map y s) + exc (univ.sup G) X * v s ≤ dot (α s) (t.twisted N X) := by
    have b := t.le_twisted a g n x ox i o (p s) (s := {j | y j = s}) (v := 1 + v s) fun j m => by simpa [(mem_filter.1 m).2] using h s j
    have c := t.le_twisted a g n (X := X ⊔ ({j | y j = s} : Finset J).sup G) (Class.sup _ x (Class.finsetSup _ fun j _ => subsheaf_const (g j).1))
      (Class.sup _ ox (Class.finsetSup _ fun j _ => (g j).2)) i o (p s) (s := univ) (v := v s) fun j _ => (le_add_of_nonneg_left (by positivity)).trans (h s j)
    rw [sup_of_le_right (sup_le u (sup_mono (subset_univ _)))] at c
    have : rk (X ⊓ ({j | y j = s} : Finset J).sup G) ≤ rk (X ⊓ W.map y s) := by rw [W.map_apply]; exact rk_mono (inf_le_inf_left _ (sup_mono_fun fun j _ => l j))
    rw [excess_of_ge₂ u]
    linarith [(p s).dot_nonneg (t.nef_twisted N (univ.sup G)), rk_sup_add_inf X (({j | y j = s} : Finset J).sup G)]
  have := sum_fiberwise univ y fun j => rk (G j)
  simp only [← rk_graded l, Fintype.sum_bool] at this
  rw [width, Fintype.sum_bool, dot_add_left]
  linarith [b true, b false, excess_of_ge₂ u]

end

variable {K F N M : Ground} {e : K.Hom F} {Q : Residue e} {P : F.S.Prim} {C : ℕ} {c η σ : ℝ} {β : Type}

theorem Degenerates.map_twisted {f : K.Hom N} {f' : K.Hom M} {δ : PSpec (On Rᶜ) (Fun M.k)} (h : Degenerates δ (Fun.map f.emb) (Fun.map f'.emb)) (d : Disjoint T R)
    {t : Twist K.S T} {A : J → _} (a : ∀ j, t.Ideal (A j)) {W : Maass.Partition (Fun K.k) J} (w : W.In (On Tᶜ)) (w' : W.In (On Rᶜ)) {G : J → (Fun N.k).Sub Unit} {X}
    (g : ∀ j, On Tᶜ (G j)) (g' : ∀ j, On Rᶜ (G j)) (l : ∀ j, G j ≤ Fun.map f.emb (W j)) (x : On Tᶜ X) (x' : On Rᶜ X) (u : X ≤ univ.sup G) :
    letI V := W.image (Fun.map f.emb).toEmb; letI V' := W.image (Fun.map f'.emb).toEmb
    δ (V.mix G ⊓ (V.mix fun j => Fun.map f.emb (A j)) ⊓ (X ⊔ (t.map f.change).kernel)) =
      (V'.mix fun j => δ (G j)) ⊓ (V'.mix fun j => Fun.map f'.emb (A j)) ⊓ (δ X ⊔ (t.map f'.change).kernel) := by
  set V := W.image (Fun.map f.emb).toEmb; set V' := W.image (Fun.map f'.emb).toEmb
  have l' j : δ (G j) ≤ V' j := h.le_base (g' j) (w' j) (l j)
  have o j := (Fun.map f.emb).on (On.compl (a j).on d.symm)
  have n : δ (V.mix G ⊓ V.mix fun j => Fun.map f.emb (A j)) = (V'.mix fun j => δ (G j)) ⊓ V'.mix fun j => Fun.map f'.emb (A j) := by
    rw [← V.mix_inf, ← V'.mix_inf, mix_eq_sup fun j => inf_le_of_left_le (l j), mix_eq_sup fun j => inf_le_of_left_le (l' j),
      h.map_graded w' (fun j => Class.inf _ (g' j) (o j)) fun j => inf_le_of_left_le (l j)]
    simp only [h.map_inf d (g' _) (g _) (a _).on]
  have k : δ (X ⊔ (t.map f.change).kernel) = δ X ⊔ (t.map f'.change).kernel := h.map_sup d x' x t.on_kernel
  have oN := Class.inf _ ((w'.emb (Fun.map f.emb)).mix g') ((w'.emb (Fun.map f.emb)).mix o)
  have oG := Class.finsetSup _ fun j (_ : j ∈ univ) => g' j
  rw [← n, ← k, ← dist_eq_zero, δ.dist_inf oN (Class.sup _ x' (On.compl (t.map f.change).on_kernel d.symm)), n, k,
    Twist.excess_mix (fun j => (a j).map f.change) (w.emb _) g x, Twist.excess_mix (fun j => (a j).map f'.change) (w.emb _) (fun j => h.off d (g' j) (g j)) (h.off d x' x),
    mix_eq_sup (W := V) l, mix_eq_sup l', ← h.map_graded w' g' l, excess_of_ge₂ u, excess_of_ge₂ (δ.mono x' oG u), δ.rk_eq oG, δ.rk_eq x', t.rank_map, t.rank_map, sub_self]

theorem norm_cl (f : K.Hom F) (α) : ‖f.cl α‖ = ‖α‖ := by simp [Prod.norm_def]

theorem ample (L : Labels Q P C η β) (b : Blinding Q P c R) (p : 0 < η) (small : η ≤ c / 2) {α} (n : Nef α) (blind : ⟪α.2, b.Δ⟫ = 0) :
    (c / 2 / (C + 1)) ^ 2 / 2 * ‖b.far.cl L.M‖ * ‖α‖ ≤ dot (b.far.cl L.M) α := by
  have c0 := p.trans_le small
  refine norm_le_dot (b.far.change.nef L.nef) n b.norm (by positivity) ?_ blind
  obtain ⟨t, E, m, h⟩ := L.meets
  have t0 := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans h) p
  have := (abs_le.1 ((abs_real_inner_le_norm _ b.Δ).trans ((mul_le_of_le_one_right (norm_nonneg _) b.norm).trans ((b.far.prim.norm_map _).trans_le h)))).1
  simp only [map_sub, map_smul, inner_sub_left, real_inner_smul_left, b.orth] at this
  have : c / 2 / (C + 1) * ‖L.M‖ ≤ c / 2 * t := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  rw [norm_cl, IsChange.cl_snd]
  nlinarith [b.meets]

theorem width_le {L : Labels Q P C η β} (t : Moved L T) (b : Blinding Q P c R) (pos : 0 < η) (small : η ≤ c / 2) (d : Disjoint T R) {W : Maass.Partition (Fun K.k) J}
    (cw : W.In K.S.V.const.toClass) (ow : W.In (On Tᶜ)) (rw : W.In (On Rᶜ)) {B B' Y} {y : J → β → Bool} {φ : J → Graph (Fun Q.N.k)}
    (bt : Between (W.image (Fun.map Q.base.emb).toEmb) (Q.N.S.V.const.toClass ⊓ On Tᶜ) σ B B' Y) (rB : ∀ j, On Rᶜ (B' j)) (cY : Q.N.S.V.const Y) (oY : On Tᶜ Y)
    (copy : ∀ j, ∃ g, φ j = perm g (L.φ (y j)).1.graph) (oφ : ∀ j, On Tᶜ (φ j)) (off : ∀ j, (W.image (Fun.map Q.base.emb).toEmb).Off (φ j))
    (idle : ∀ j, Indep (φ j) (B j) ∧ Indep (φ j) (B' j)) {Z : ℕ → Q.N.k.Sub Unit} (rZ : ∀ n, On Rᶜ (Z n))
    (eZ : ulim _ Z = turn ((W.image (Fun.map Q.base.emb).toEmb).mix φ) Y) (p : β) :
    width ((W.image (Fun.map (b.far.comp e).emb).toEmb).map (y · p)) (ulim _ fun n => b.δ (Z n)) ≤ (24 / ((c / 2 / (C + 1)) ^ 2 / 2) + 14) * (η * σ) := by
  obtain ⟨δ, h, term⟩ := Degenerates.exists_fun (δ := b.δ) (f := Q.base.emb) (f' := (b.far.comp e).emb) ⟨b.on, b.base⟩
  have falls {X : (Fun Q.N.k).Sub Unit} (r : On Rᶜ X) (x : Q.N.S.V.Subsheaf X) : b.M.S.V.Subsheaf (δ X) ∧ ⟪(b.M.S.poles (δ X)).2, b.Δ⟫ = 0 ∧
      ∀ α, Nef α → dot (b.far.cl α) (b.M.S.poles (δ X)) ≤ dot (Q.far.cl α) (Q.near.cl (Q.N.S.poles X)) := by
    obtain ⟨X, -, o, rfl⟩ := exists_ultralimit_on r
    simpa only [term _ X o, poles_eq_chern] using b.falls o x
  have const {X : (Fun Q.N.k).Sub Unit} (r : On Rᶜ X) (x : Q.N.S.V.const X) : b.M.S.V.const (δ X) := by
    rw [const_eq] at x ⊢
    obtain ⟨X, -, rfl⟩ := x
    exact ⟨b.δ X, trivial, by simpa using (term _ _ fun _ => (SitedFieldEmbedding.on_iff _).1 r).symm⟩
  have rX : On Rᶜ (ulim (Filter.hyperfilter ℕ) Z) := on_ultralimit (.of_forall rZ)
  rw [← term _ Z rZ]
  generalize ulim _ Z = X at *
  set V := W.image (Fun.map Q.base.emb).toEmb; set V' := W.image (Fun.map (b.far.comp e).emb).toEmb
  have cV : V.In Q.N.S.V.const.toClass := fun j => const_map Q.base.change (cw j)
  have cV' : V'.In b.M.S.V.const.toClass := fun j => const_map (b.far.comp e).change (cw j)
  have a y := (t.ideal y).map Q.base.change
  have a' y := (t.ideal y).map (b.far.comp e).change
  choose g copy using copy
  have sφ j : Q.N.S.V.Subsheaf (φ j) := copy j ▸ (subsheaf_perm _).2 (L.subsheaf _)
  have sX : Q.N.S.V.Subsheaf X := eZ ▸ turn_mem _ ((cV.mono fun _ _ _ => subsheaf_const).mix sφ) (subsheaf_const cY)
  have oX : On Tᶜ X := eZ ▸ turn_mem _ ((ow.emb _).mix oφ) oY
  obtain ⟨hi, rk⟩ : X ≤ univ.sup B' ∧ rk X = rk Y := by
    have chart j : IsChart (φ j) := copy j ▸ (isChart_graph _).map _
    rw [eZ, ← mix_eq_sup bt.le_event, ← turn_mix chart off fun j => (idle j).2]
    exact ⟨by rw [turn_eq_relImage, turn_eq_relImage, mix_eq_sup bt.le_event]; exact relImage_mono le_rfl bt.le_high, rk_turn (isChart_mix chart off).isPacking _⟩
  have l j : δ (B' j) ≤ V' j := h.le_base (rB j) (rw j) (bt.le_event j)
  have cG j := And.intro (const (rB j) (bt.high_mem j).1) (h.off d (rB j) (bt.high_mem j).2)
  have oG := Class.finsetSup _ fun j (_ : j ∈ univ) => rB j
  have eG : (V'.mix fun j => δ (B' j)) = δ (univ.sup B') := by rw [mix_eq_sup l, h.map_graded rw rB bt.le_event]
  have hi' := (δ.mono rX oG hi).trans eG.ge
  obtain ⟨sX', blind, -⟩ := falls rX sX
  have oX' := h.off d rX oX
  have cls {A} (a : t.Ideal A) := (a.cls_map (b.far.comp e).change).trans (Ground.Hom.cl_comp ..)
  have narrow := Twist.width_le (fun j => a' (y j)) cV' cG l sX' oX' hi' (y · p) (fun s => b.far.change.nef (L.nef_bit p s))
    (v := fun s => dot (L.bit p s) (L.cls e (L.source L.y₀)) - (if L.y₀ p = s then 1 else 0) - η) fun s j => by
      have := L.gain p s (y j) L.y₀
      rw [dot_sub_right] at this
      rw [cls (t.ideal _), t.cls_source, IsChange.dot_cl]; linarith
  set G := V'.mix fun j => δ (B' j)
  set t' := t.map (b.far.comp e).change
  set q := t'.twisted (G ⊓ V'.mix fun j => Fun.map (b.far.comp e).emb (t.source (y j))) (δ X)
  have gap : exc G (δ X) + exc Y (V.mix B) = ∑ j, (GaussianFoundations.rk (B' j) - GaussianFoundations.rk (B j)) := by
    have l j := (bt.le j).trans (bt.le_event j)
    rw [excess_of_ge₂ hi', eG, δ.rk_eq oG, δ.rk_eq rX, rk, mix_eq_sup l, excess_of_ge₂ bt.low_le, sum_sub_distrib, rk_graded l, rk_graded bt.le_event]; ring
  have κ : exc G (δ X) ≤ σ := by linarith [bt.gap, exc_nonneg Y (V.mix B)]
  have cheap : dot (b.far.cl L.M) (q - exc G (δ X) • b.far.cl (L.cls e (L.source L.y₀))) ≤ 2 * η * σ := by
    have one := (Twist.twisted_le Q.near.change (a L.y₀) (fun j => a (y j)) (fun j => ⟨cV j, ow.emb _ j⟩) bt cY oY (fun j => copy j ▸ (isChart_graph _).map _) sφ oφ off
      idle).dot (Q.far.change.nef L.nef)
    simp only [map_sum, map_smul, map_add, dot_sum_right, dot_smul_right, dot_add_right, ← eZ, (t.ideal _).cls_map] at one
    have one := one.trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (c := t.rank * (dot L.M (L.cls e (L.source L.y₀)) + 2 * η)) (by
      rw [copy]
      exact (t.translatedBound (copy j ▸ oφ j)).trans (mul_le_mul_of_nonneg_left (by linarith [(dot_sub_right _ _ L.M).ge.trans (L.level (y j) L.y₀)]) t.pos.le)) (sub_nonneg.2 (rk_mono (bt.le j))))
    rw [← sum_mul, Twist.rank_map, mul_left_comm, mul_le_mul_iff_right₀ t.pos, ← Ground.Hom.cl_comp, Q.comm, Ground.Hom.cl_comp, IsChange.dot_cl, t.cls_source] at one
    have two := (falls (Class.inf _ (Class.inf _ ((rw.emb _).mix rB) ((rw.emb _).mix fun j => On.compl (a (y j)).on d.symm))
      (Class.sup _ rX (On.compl (t.map Q.base.change).on_kernel d.symm))) (Class.inf _ (subsheaf_const (Class.inf _ (cV.mix fun j => (bt.high_mem j).1)
      (cV.mix fun j => (a (y j)).const))) (Class.sup _ sX (t.map _).subsheaf))).2.2 _ L.nef
    rw [h.map_twisted d (fun j => t.ideal (y j)) ow rw (fun j => (bt.high_mem j).2) rB bt.le_event oX rX hi] at two
    have two := mul_le_mul_of_nonneg_left two (inv_pos.2 t.pos).le
    have three := mul_le_mul_of_nonneg_left bt.gap pos.le
    simp only [q, t', Twist.twisted, Twist.rank_map, map_smul, dot_smul_right, dot_sub_right, IsChange.dot_cl, ← gap] at one three ⊢
    linarith
  have cA := cV'.mix fun j => (a' (y j)).const
  have cG' := cV'.mix fun j => (cG j).1
  have prod {A} (a : t.Ideal A) : t'.twisted (G ⊓ Fun.map (b.far.comp e).emb A) (δ X) = b.M.S.poles (δ X) + exc G (δ X) • b.far.cl (e.cl (t.cls A)) := by
    rw [(a.map _).twisted_eq cG' sX' ((ow.emb _).mix fun j => (cG j).2) oX', inf_of_le_right hi', cls a]
  have least := t.ideal_least.map (b.far.comp e).change
  have lo := t'.twisted_mono sX' (Class.inf _ cG' least.const) (Class.inf _ cG' cA) <| inf_le_inf_left _ <|
    (V'.mix_const ((ow.emb _).off_compl least.on)).ge.trans (V'.mix_mono fun j => Lax.mono _ (t.least_le _))
  have up := t'.twisted_mono sX' (Class.inf _ cG' cA) (Class.inf _ cG' t'.const) (inf_le_inf_left _ (Twist.mix_le fun _ => a' _))
  rw [prod t.ideal_least, t.cls_least] at lo
  rw [Twist.map_whole, prod t.ideal_whole, t.cls_whole] at up
  have ideal : t'.cls _ ≼ t'.cls _ := cls_ideal t'.ideal_whole.fixed ⟨_, _, _, (a' L.y₀).const, (a' _).le, rfl, rfl⟩ (by simpa only [Sys.rank_sys] using (a' _).excess_kernel_eq_rank)
  rw [Twist.map_whole, cls t.ideal_whole, cls (t.ideal _), t.cls_whole, t.cls_source] at ideal
  have c0 := pos.trans_le small
  have rest := dot_rest_le (A₁ := b.far.cl (L.cls e (L.source L.y₀))) (R := b.far.cl (L.bit p true + L.bit p false - (2 : ℝ) • L.M)) (b.far.change.nef L.nef)
    (t'.nef_twisted _ _) (b.far.change.nef (e.change.nef (nef_cls _))) ideal lo up (exc_nonneg ..) κ (by positivity) (ample L b pos small (nef_poles _) blind) cheap
    (by simpa only [← map_sub, norm_cl, IsChange.cl_fst, IsChange.cl_snd, LinearIsometry.norm_map] using L.rest p L.y₀)
  have sum : (if L.y₀ p = true then 1 else 0 : ℝ) = 1 - if L.y₀ p = false then 1 else 0 := by cases L.y₀ p <;> simp
  simp only [map_sub, map_add, map_smul, dot_sub_left, dot_add_left, dot_smul_left, dot_sub_right, dot_smul_right, IsChange.dot_cl, sum] at rest cheap narrow
  linarith [mul_le_mul_of_nonneg_left κ pos.le]

end RankTwoForms.Algebraicity₂.Narrow
