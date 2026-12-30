import Gln.GaussianModel.Varieties.Descent.DegreeInterval
import Gln.GaussianModel.Varieties.CycleClasses.GradedSubspaces
import Gln.GaussianModel.Varieties.Jets.FinitelyManyPoints
import Gln.GaussianModel.Varieties.Jets.Dimension
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology TensorProduct MvPolynomial
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S T : Blocks} {n : ℕ → ℕ} {𝒰 : Ultrafilter ℕ}

variable (S T) in
def join : S.Ring ⊗[Qbar] T.Ring ≃ₐ[Qbar] (S.prod T).Ring := (Class.exists_ringEquiv ((S.var Qbar).prod (T.var Qbar))).choose

theorem join_reduce (f) : join S T ((S.embedded Qbar).prodReduce (T.embedded Qbar) f) = (S.prod T).reduce f :=
  (Class.exists_ringEquiv ((S.var Qbar).prod (T.var Qbar))).choose_spec f

theorem join_sections (g) : (Submodule.map₂ (TensorProduct.mk ..) (S.sections (g ∘ .inl)) (T.sections (g ∘ .inr))).map (join S T).toLinearMap = (S.prod T).sections g :=
  (congrArg _ ((Embedded.prod (X := S.var Qbar) (Y := T.var Qbar)).deg_eq g)).trans
    ((Submodule.map_comp ..).symm.trans (congrArg (Submodule.map · _) (LinearMap.ext join_reduce)))

theorem sum_ideal (I : Ideal S.Ring) (J : Ideal T.Ring) :
    (I.map (Algebra.TensorProduct.includeLeft (S := Qbar)) ⊔ J.map Algebra.TensorProduct.includeRight : Ideal (S.Ring ⊗[Qbar] T.Ring)).restrictScalars Qbar =
      .map₂ (TensorProduct.mk ..) (I.restrictScalars Qbar) ⊤ ⊔ .map₂ (TensorProduct.mk ..) ⊤ (J.restrictScalars Qbar) := by
  rw [Submodule.restrictScalars_sup, Ideal.map_includeLeft_eq, Ideal.map_includeRight_eq]
  simp [LinearMap.rTensor, LinearMap.lTensor, TensorProduct.range_map]

theorem join_inl (f) : join S T (S.reduce f ⊗ₜ 1) = (S.prod T).reduce (rename (S.inl T) f) := by rw [← join_reduce, Embedded.prodReduce_inl]; rfl
theorem join_inr (f) : join S T (1 ⊗ₜ T.reduce f) = (S.prod T).reduce (rename (S.inr T) f) := by rw [← join_reduce, Embedded.prodReduce_inr]; rfl

theorem join_left (i) (I : Ideal (MvPolynomial (S.factor i).Var Qbar)) : (I.map (rename (R := Qbar) fun v => S.inl T ⟨i, v⟩)).map (S.prod T).reduce =
    (((I.map (rename (R := Qbar) (⟨i, ·⟩))).map S.reduce).map (Algebra.TensorProduct.includeLeft (S := Qbar))).map (join S T).toRingEquiv := by
  rw [← I.span_eq]; simp only [Ideal.map_span, Set.image_image]
  simp only [AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.includeLeft_apply, join_inl, rename_rename, Function.comp_def]

theorem join_right (i) (I : Ideal (MvPolynomial (T.factor i).Var Qbar)) : (I.map (rename (R := Qbar) fun v => S.inr T ⟨i, v⟩)).map (S.prod T).reduce =
    (((I.map (rename (R := Qbar) (⟨i, ·⟩))).map T.reduce).map Algebra.TensorProduct.includeRight).map (join S T).toRingEquiv := by
  rw [← I.span_eq]; simp only [Ideal.map_span, Set.image_image]
  simp only [AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.includeRight_apply, join_inr, rename_rename, Function.comp_def]

theorem join_mark (m : (S.prod T).Mark) (n) : (markSpace m n).comap (join S T).toLinearMap =
    .map₂ (TensorProduct.mk ..) (markSpace (S := S) (m <| .inl ·) n) ⊤ ⊔ .map₂ (TensorProduct.mk ..) ⊤ (markSpace (S := T) (m <| .inr ·) n) := by
  have key (I : Ideal (S.Ring ⊗[Qbar] T.Ring)) (J) (e : J = I.map (join S T).toRingEquiv) : (J.restrictScalars Qbar).comap (join S T).toLinearMap = I.restrictScalars Qbar :=
    e ▸ Submodule.ext fun _ => Ideal.apply_mem_of_equiv_iff (f := (join S T).toRingEquiv)
  refine (key _ _ ?_).trans (sum_ideal ..)
  rw [Ideal.map_sup, Blocks.Mark.ideal, iSup_sum, Ideal.map_sup]
  simp only [Blocks.Mark.ideal, Ideal.map_iSup]
  refine congrArg₂ _ (iSup_congr fun i => ?_) (iSup_congr fun i => ?_)
  exacts [join_left i ((m (.inl i)).ideal (S.units n i)), join_right i ((m (.inr i)).ideal (T.units n i))]

variable (S) in
theorem exists_segre : ∃ s : Fin ((S.prod S).width + 1) → _ × _, (∀ n j, axis (S.prod S) n j = join S S (axis S n (s j).1 ⊗ₜ axis S n (s j).2)) ∧
    ∀ a b, ∃ j, S.axis (s j).1 = S.axis a ∧ S.axis (s j).2 = S.axis b := by
  choose f e using S.axis_surjective
  refine ⟨fun j => (f fun i => (S.prod S).axis j (.inl i), f fun i => (S.prod S).axis j (.inr i)), fun n j => (join_reduce _).symm.trans (congrArg _ ?_), fun a b =>
    ((S.prod S).axis_surjective (Sum.rec (S.axis a) (S.axis b))).imp fun j h => by simp only [e, h, and_self]⟩
  rw [show (S.prod S).axes Qbar _ j = rename (S.inl S) (S.axes Qbar (S.units n) (f fun i => (S.prod S).axis j (.inl i))) *
    rename (S.inr S) (S.axes Qbar (S.units n) (f fun i => (S.prod S).axis j (.inr i))) by simp only [Blocks.axes, e, map_prod, map_pow, rename_X]; exact Fintype.prod_sum_type _,
    map_mul, Embedded.prodReduce_inl, Embedded.prodReduce_inr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]; rfl

theorem Real.cond_transport {A B : Type} [AddCommGroup A] [Module Qbar A] [AddCommGroup B] [Module Qbar B] {T Γ Γ' N} (r : Real R T Γ N) {e : A ≃ₗ[Qbar] B}
    {h : _ = Γ'} {I} : (r.transport e h).cond I = r.cond (I.comap e.toLinearMap) := by ext; simp [Real.mem_cond, Real.slice_transport]

theorem Real.mul_rdim_inf_cond_eq_finrank {A : Type} [CommRing A] [Algebra Qbar A] {T} {Γ I : Submodule Qbar A} {N} (r : Real R T Γ N) (l : I ≤ Γ) :
    N * rdim R ↥((R ∙ r.top) ⊓ r.cond I) = Module.finrank Qbar I := by
  have : Module.Finite Qbar Γ := r.span ▸ .span_of_finite _ (Set.finite_range _)
  have := Submodule.finiteDimensional_of_le l
  rw [← r.unfolds.rdim_push_eq_mul inf_le_left, r.cond_eq, r.push_comap fun _ _ _ => Real.right_mem, inf_of_le_right (Submodule.baseChange_mono R l), rdim_baseChange_eq_finrank]

namespace Model
variable (M : Model R S n) (M' : Model R T n) (d : Disjoint M.sites M'.sites)

abbrev prod : Model R (S.prod T) n := ⟨M.sites ∪ M'.sites, M.countable.union M'.countable, _, M.C * M'.C, fun i =>
  { ((M.real i).prod (M'.real i) d).transport (join S T).toLinearEquiv rfl with
    card := (Real.card _).trans ((mul_mul_mul_comm ..).trans (congrArg _ (Fintype.prod_sum_type (fun k => (S.prod T).units (n i) k ^ ((S.prod T).factor k).d)).symm)) }⟩

theorem cond_prod (i I) : ((M.prod M' d).real i).cond I = ((M.real i).prod (M'.real i) d).cond (I.comap (join S T).toLinearMap) :=
  Real.cond_transport _ (e := (join S T).toLinearEquiv) (h := rfl)

theorem mark_prod (m) : (M.prod M' d).mark 𝒰 m = M.mark 𝒰 (m <| .inl ·) ⊔ M'.mark 𝒰 (m <| .inr ·) := by
  rw [← lim_sup]; exact congrArg (lim 𝒰) (_root_.funext fun i => (M.cond_prod M' d i _).trans (by rw [join_mark, Real.cond_prod]))

theorem degAt_prod (a i) : (M.prod M' d).degAt a i = M.degAt (a ∘ .inl) i ⊓ M'.degAt (a ∘ .inr) i := by
  rw [degAt, cond_prod, ← join_sections, Submodule.comap_map_eq_of_injective (join S T).injective]; exact Real.cond_map₂ ..

theorem deg_prod (a) : (M.prod M' d).deg 𝒰 a = M.deg 𝒰 (a ∘ .inl) ⊓ M'.deg 𝒰 (a ∘ .inr) := (congrArg _ (funext (M.degAt_prod M' d a))).trans lim_inf

theorem has_prod {a} (h : M.Has (a ∘ .inl)) (h' : M'.Has (a ∘ .inr)) : (M.prod M' d).Has a := fun i =>
  (join_sections _).ge.trans (Submodule.map_mono (Submodule.map₂_le_map₂ (h i) (h' i)))

variable (M' : Model R S n)

open Classical in
def thickAt (i : ℕ) (δ : ℝ := 1) : Submodule R R :=
  if d : Disjoint M.sites M'.sites then ((M.real i).prod (M'.real i) d).cond (((S.embedded Qbar).thick fun k => ⌈δ * (S.units (n i) k : ℕ)⌉₊).restrictScalars Qbar) else ⊤

instance (i δ) : Module.Finite R (M.thickAt M' i δ) := by
  by_cases d : Disjoint M.sites M'.sites
  exacts [by rw [thickAt, dite_eq_left d]; infer_instance, by rw [thickAt, dite_eq_right d]; infer_instance]
end Model

private theorem finrank_sub {X : RamanujanBound.Variety Qbar} (J : Ideal X.A) [X.Homog J] (d) :
    Module.finrank Qbar ((X.O.sub J).deg d) = Module.finrank Qbar ↥(X.deg d ⊓ J.restrictScalars Qbar) :=
  LinearEquiv.finrank_eq { toFun x := ⟨x.1.1, x.2, x.1.2⟩, invFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }

theorem eventually_rounded {a : S.ι → ℝ} {c : ℕ} (l : ∀ k, c ≤ a k) :
    ∀ᶠ B : ℕ in atTop, ∀ n, ∃ v, rounded a n = (S.embedded Qbar).unit (c • S.units n + v) ∧ c • S.units n + v ≤ B • S.units n :=
  (eventually_all.2 fun k => tendsto_natCast_atTop_atTop.eventually_ge_atTop (a k)).mono fun B h n => by
    obtain ⟨v, e⟩ := exists_add_of_le (a := c • S.units n) (b := fun k => ⌈a k * (S.units n k : ℕ)⌉₊) fun k =>
      (Nat.ceil_natCast (R := ℝ) (c * S.units n k)).ge.trans (Nat.ceil_mono (by rw [Nat.cast_mul]; gcongr; exact l k))
    exact ⟨v, e ▸ ⟨_root_.funext fun k => (Int.natCast_ceil_eq_ceil (mul_nonneg (c.cast_nonneg.trans (l k)) (Nat.cast_nonneg _))).symm,
      fun k => Nat.ceil_le.2 ((mul_le_mul_of_nonneg_right (h k) (Nat.cast_nonneg _)).trans (Nat.cast_mul ..).ge)⟩⟩

set_option maxHeartbeats 600000 in
variable (R S) in
theorem eventually_thick : ∀ᶠ c : ℕ in atTop, ∀ {n} (_ : ∀ i, 0 < n i) (𝒰) (M M' : Model R S n) (a b : S.ι → ℝ), (∀ k, c ≤ a k) → (∀ k, c ≤ b k) → M.Has a → M'.Has b →
    Disjoint M.sites M'.sites → M.deg 𝒰 a ⊓ M'.deg 𝒰 b ⊓ lim 𝒰 (M.thickAt M' ·) =
      M.deg 𝒰 a ⊓ M'.deg 𝒰 b ⊓ ⨅ p : S.Spot, M.mark 𝒰 p.mark ⊔ M'.mark 𝒰 (p.dual 1) := by
  filter_upwards [Jets.exists_spots (S.var Qbar), Jets.finrank_thick_le (S.var Qbar)] with c spots near n pos 𝒰 M M' a b la lb ha hb d
  have pair i p : ((M.real i).prod (M'.real i) d).cond ((Jets.pairIdeal (S.var Qbar) 1 (S.units (n i)) p).restrictScalars Qbar) =
      (M.real i).cond (markSpace p.mark (n i)) ⊔ (M'.real i).cond (markSpace (p.dual 1) (n i)) := by
    rw [← Real.cond_prod _ _ d, ← sum_ideal]; rfl
  refine eq_of_le_of_realDim_le (inf_le_inf_left _ (le_iInf fun p => (lim_mono fun i => ?_).trans lim_sup.le)) (le_of_forall_pos_le_add fun ε ε0 => ?_)
  · rw [Model.thickAt, dite_eq_left d]; exact (Real.cond_mono _ fun _ m => Jets.thick_le_pairIdeal _ _ p m).trans (pair i p).le
  obtain ⟨B, ra, rb⟩ := ((eventually_rounded la).and (eventually_rounded lb)).exists
  obtain ⟨C, near⟩ := near B
  obtain ⟨η, small, η0, η1⟩ := ((((continuous_const_mul C).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_le_const ε0 |>.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨s, spots⟩ := spots B (1 - η) 1 (by linarith) le_rfl
  refine (dim_mono (inf_le_inf_left _ (le_iInf_comp _ (Subtype.val : s → _)))).trans ?_
  have e : ⨅ p : s, M.mark 𝒰 p.1.mark ⊔ M'.mark 𝒰 (p.1.dual 1) =
      lim 𝒰 fun i => ⨅ p : s, (M.real i).cond (markSpace p.1.mark (n i)) ⊔ (M'.real i).cond (markSpace (p.1.dual 1) (n i)) := by simp only [lim_iInf, lim_sup]
  rw [e, ← lim_inf, ← lim_inf, ← lim_inf]
  refine le_of_tendsto_of_tendsto' (tendsto_realDim ..) ((tendsto_realDim ..).add_const ε) fun i => ?_
  have up := S.units_pos (pos i)
  have ceil (k : ℕ) : ⌈(1 : ℝ) * k⌉₊ = k := by simp
  let r := (M.real i).prod (M'.real i) d
  obtain ⟨v, ev, lv⟩ := ra (n i)
  obtain ⟨w, ew, lw⟩ := rb (n i)
  let D := ((S.var Qbar).prod (S.var Qbar)).deg ((S.embedded Qbar).unit (c • S.units (n i) + v), (S.embedded Qbar).unit (c • S.units (n i) + w))
  have eD : D = .map₂ (TensorProduct.mk ..) (S.sections (rounded a (n i))) (S.sections (rounded b (n i))) := by rw [ev, ew]; rfl
  have deg : M.degAt a i ⊓ M'.degAt b i = (R ∙ r.top) ⊓ r.cond D := eD ▸ (Real.cond_map₂ ..).symm
  have dim I := r.mul_rdim_inf_cond_eq_finrank (I := D ⊓ I) (inf_le_left.trans (eD.trans_le (Submodule.map₂_le_map₂ (ha i) (hb i))))
  have := near ⟨S.units (n i), fun k => ⌈(1 : ℝ) * (S.units (n i) k : ℕ)⌉₊, by simpa only [ceil], by simp only [ceil, le_rfl]⟩ (fun k => ⌈(1 - η) * (S.units (n i) k : ℕ)⌉₊) η η0.le
    (fun k => by dsimp only; gcongr; linarith) (fun k => Nat.ceil_pos.2 (mul_pos (by linarith) (Nat.cast_pos.2 (up k))))
    (fun k => by simp only [ceil]; linarith [Nat.le_ceil ((1 - η) * (S.units (n i) k : ℕ))])
    _ ⟨by simp only [ceil, le_self_add], lv⟩ _ ⟨by simp only [ceil, le_self_add], lw⟩
  rw [finrank_sub, finrank_sub] at this
  replace this := (dim _).trans_le (this.trans_eq (congrArg₂ (· + C * η * · ^ 2) (dim _).symm (show _ = (S.volume (n i) : ℝ) by simp [Jets.Size.vol, S.cast_volume])))
  rw [deg, Model.thickAt, dite_eq_left d]
  refine (dim_mono (A := (R ∙ r.top) ⊓ r.cond D ⊓ ⨅ p : s, _) (C := (R ∙ r.top) ⊓ r.cond (D ⊓ ((S.embedded Qbar).thick fun k => ⌈(1 - η) * (S.units (n i) k : ℕ)⌉₊).restrictScalars Qbar))
    fun x m => ⟨m.1.1, r.mem_cond.2 fun l => ⟨r.mem_cond.1 m.1.2 l, spots _ up v (le_add_self.trans lv) w (le_add_self.trans lw)
      _ ?_ fun p k => r.mem_cond.1 ((pair i p).ge ((Submodule.mem_iInf _).1 m.2 ⟨p, k⟩)) l⟩⟩).trans ?_
  · have f v : c • (S.embedded Qbar).unit (S.units (n i)) + (S.embedded Qbar).unit v = (S.embedded Qbar).unit (c • S.units (n i) + v) := rfl
    rw [f, f]; exact r.mem_cond.1 m.1.2 l
  rw [inf_assoc, ← Real.cond_inf]
  have v : (0 : ℝ) < S.volume (n i) := Nat.cast_pos.2 (Finset.prod_pos fun k _ => pow_pos (up k) _)
  have one : (1 : ℝ) ≤ M.C * M'.C := mod_cast Nat.mul_pos M.pos M'.pos
  refine le_of_mul_le_mul_left (this.trans ((add_le_add le_rfl ?_).trans_eq (mul_add ..).symm)) (by have := M.pos; have := M'.pos; push_cast; positivity)
  push_cast; linarith [mul_le_mul_of_nonneg_right (small.trans (le_mul_of_one_le_left ε0.le one)) (sq_nonneg (S.volume (n i) : ℝ))]
end GaussianVarieties.Descent
