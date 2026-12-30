import Gln.GaussianModel.RationalPoints.Isotropic.Labels
import Gln.GaussianModel.RationalPoints.Isotropic.Frames
import Gln.GaussianModel.RationalPoints.Curves.Defs

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Galois Galois.Label MeasureTheory Set Equiv Matrix Function
open scoped ComplexOrder
variable {L : Lin} [Tensor L] {d : ℕ} {α : Type}

variable (d) in
def frame (j : ℕ) (p : ℕ × Fin d) : Slot := (false, Encodable.encode (j, p))

@[simp] theorem frame_inj {j l p q} : frame d j p = frame d l q ↔ j = l ∧ p = q := by
  rw [frame, frame, Prod.mk_right_inj, Encodable.encode_inj, Prod.mk_inj]

theorem disjoint_frame {j l} (n : j ≠ l) : Disjoint (range (frame d j)) (range (frame d l)) := by simp [disjoint_range_iff, n]

namespace Labels
variable (G : Labels L d) {P C : Class L}

abbrev list (e : α → Slot) : Label L (Matrix α α ℂ) := G.g.map (·.submatrix e e)

theorem in_matrix {w : Label L (Matrix α α ℂ)} (c : P.Closed) (h : ∀ a b, (entry w a b).In P) : w.In P :=
  in_pi (X := fun _ : α => α → ℂ) c fun a => in_pi c fun b =>
    (Label.map_map w (f := (· a)) (g := (· b)) (k := .of_eval fun _ => measurable_entry ..) (l := by fun_prop)).symm ▸ h a b

theorem ext_matrix {u v : Label L (Matrix α α ℂ)} (h : ∀ a b, entry u a b = entry v a b) : u = v :=
  ext_pi (X := fun _ : α => α → ℂ) fun a => ext_pi fun b =>
    have e (w : Label L (Matrix α α ℂ)) := w.map_map (f := (· a)) (g := (· b)) (k := .of_eval fun _ => measurable_entry ..) (l := by fun_prop)
    (e u).trans ((h a b).trans (e v).symm)

theorem in_list {e : α → Slot} (c : P.Closed) (h : ∀ a b, (entry G.g (e a) (e b)).In P) : (G.list e).In P := in_matrix c (by simpa [entry])
theorem on_list (e : α → Slot) : (G.list e).In (On (G.sites (range e))) := G.in_list (On.closed _) fun a b => G.on ⟨a, rfl⟩ ⟨b, rfl⟩

theorem copy_list {e f : α → Slot} {p} (h : ∀ a, G.Takes p (e a) (f a)) : (G.list e).image (perm p) = G.list f :=
  ext_matrix fun a b => by simpa [entry, image_map] using G.copy (h a) (h b)

theorem det_eq_zero_iff {n} {e : Fin n → Slot} (i : e.Injective) : (∀ᵐ A ∂G.g.law, (A.submatrix e e).det = 0) ↔ d < n :=
  G.spread.choose_spec.det_eq_zero_iff (fun e o n => indepFun (G.on (A := {o}) rfl rfl) (G.on_list e) (G.disjoint_sites (by simpa using n))) i

theorem isGram : ∀ᵐ A ∂G.g.law, IsGram d A := by
  have a n (x : Fin n → Slot) : ∀ᵐ A ∂G.g.law, (A.submatrix x x).PosSemidef := by
    obtain ⟨_, ⟨q⟩⟩ := Finite.exists_equiv_fin (range x)
    filter_upwards [G.spread.choose_spec.psd _ (Subtype.val_injective.comp q.symm.injective)] with A h
    simpa only [submatrix_submatrix, comp_def, q.symm_apply_apply] using h.submatrix fun i => q ⟨x i, mem_range_self i⟩
  have b (x : Fin (d + 1) → Slot) : ∀ᵐ A ∂G.g.law, (A.submatrix x x).det = 0 := by
    by_cases i : x.Injective
    · exact (G.det_eq_zero_iff i).2 d.lt_succ_self
    · obtain ⟨i, j, e, n⟩ := not_injective_iff.1 i
      exact .of_forall fun A => det_zero_of_row_eq n (by ext; simp [e])
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 (a n), ae_all_iff.2 b] with A a b using ⟨a _, b⟩

theorem spans (j) : ∀ᵐ A ∂G.g.law, Spans A (frame d j) := by
  let e k := frame d j (0, k); let f (p : ℕ × Fin d) := frame d j (p.1 + 1, p.2)
  have m : MeasurableSet {B : Matrix (Fin d) (Fin d) ℂ | B.det = 0} := (continuous_id.matrix_det.measurable.eq_const 0).setOf
  have k : MeasurableSet {A : Matrix (ℕ × Fin d) (ℕ × Fin d) ℂ | ¬Spans A id} :=
    (Measurable.exists fun n => (m.mem.comp (measurable_submatrix ..)).not).not.setOf
  obtain ⟨p, t⟩ := G.exists_takes (e := frame d j) (f := f) (by simp [Injective]) (by simp [Injective, f]) fun _ => rfl
  have x := congr(($(G.copy_list t)).law {A | ¬Spans A id})
  simp only [law_image, law_map, Measure.map_apply (measurable_submatrix ..) k] at x
  have y := (indepFun (G.on_list e) (G.on_list f) (G.disjoint_sites (by simp [disjoint_range_iff, e, f]))).measure_inter_preimage_eq_mul _ _ m k
  rw [← x] at y
  by_contra n
  refine lt_irrefl d ((G.det_eq_zero_iff (e := e) (by simp [Injective, e])).1 ((prob_compl_eq_zero_iff (measurable_submatrix e e m)).2 ?_))
  refine (ENNReal.mul_eq_right n (by finiteness)).1 (y.symm.trans (congrArg _ (Set.ext fun A => ?_)))
  exact (not_not.symm.and .rfl).trans <| not_or.symm.trans
    (Nat.or_exists_add_one (p := fun n => (A.submatrix (frame d j ⟨n, ·⟩) (frame d j ⟨n, ·⟩)).det ≠ 0)).not

abbrev cocycle (j l : ℕ) : Label L (unitaryGroup (Fin d) ℂ) := G.g.map (rotation · (frame d j) (frame d l))

def Moves (p : Perm Site) (j l : ℕ) : Prop := (∀ x, G.Takes p (frame d j x) (frame d l x)) ∧ G.Takes p (true, j) (true, l)

theorem exists_moves {j j' l l'} (e : j = j' ↔ l = l') : ∃ p, G.Moves p j l ∧ G.Moves p j' l' := by
  have key {α : Type} [Countable α] {u v : α → ℕ} (i : u.Injective) (k : v.Injective) : ∃ p, ∀ a, G.Moves p (u a) (v a) := by
    have inj {u : α → ℕ} (i : u.Injective) : Injective (Sum.elim (fun x : α × _ => frame d (u x.1) x.2) fun a => (true, u a)) :=
      .sumElim (fun _ _ => by simp [i.eq_iff, Prod.ext_iff (α := α)]) (fun _ _ => by simp [i.eq_iff]) (by simp [frame])
    exact (G.exists_takes (inj i) (inj k) (Sum.rec (fun _ => rfl) fun _ => rfl)).imp fun p h a => ⟨fun x => h (.inl (a, x)), h (.inr a)⟩
  by_cases h : j = j'
  · simpa [h, e.1 h] using key (u := fun _ : Unit => j) (v := fun _ => l) (injective_of_subsingleton _) (injective_of_subsingleton _)
  · simpa using key (u := ![j, j']) (v := ![l, l']) (injective_pair_iff_ne.2 h) (injective_pair_iff_ne.2 (e.not.1 h))

theorem cocycle_eq (j l) : G.cocycle j l = (G.list (Sum.elim (frame d j) (frame d l))).map (rotation · .inl .inr) := by
  rw [list, Label.map_map]; rfl

theorem copy_cocycle {p j l j' l'} (h : G.Moves p j j') (k : G.Moves p l l') : (G.cocycle j l).image (perm p) = G.cocycle j' l' := by
  rw [cocycle_eq, cocycle_eq, image_map, G.copy_list (f := Sum.elim (frame d j') (frame d l')) (Sum.rec h.1 k.1)]

variable [Complete L] (c : C.IsCopyClosedClass) (closed : C.SolvesCocycles) (frozen : ∀ a b, (entry G.g (false, a) (false, b)).In C)
include c closed frozen

theorem exists_position : ∃ w : ℕ → Label L (unitaryGroup (Fin d) ℂ), (∀ j, (w j).In C ∧ (w j).In (On (G.sites (range (frame d j))))) ∧
    (∀ {p j l}, G.Moves p j l → (w j).image (perm p) = w l) ∧ ∀ j l, j ≠ l → G.cocycle j l * w l = w j := by
  obtain ⟨g, tg, -⟩ := G.exists_moves (j := 0) (j' := 0) (l := 1) (l' := 1) (by simp)
  obtain ⟨h, h₀, h₁⟩ := G.exists_moves (j := 0) (j' := 1) (l := 1) (l' := 2) (by simp)
  obtain ⟨k, k₀, k₁⟩ := G.exists_moves (j := 0) (j' := 1) (l := 0) (l' := 2) (by simp)
  obtain ⟨w, m, o, e⟩ := closed _ (G.cocycle 0 1) (G.sites (range (frame d 0))) g
    (G.cocycle_eq .. ▸ (G.in_list c.closed (by rintro (_ | _) (_ | _) <;> exact frozen _ _)).map) <| by
      refine isCocycle_of (h := h) (k := k) G.countable_sites ?_ ?_ (G.forall_sites.2 (forall_mem_range.2 fun x s m => ?_)) ?_
      · rw [G.image_sites tg.1]; exact G.disjoint_sites (disjoint_frame (by simp))
      · rw [G.image_sites tg.1, ← G.sites_union, ← Sum.elim_range, cocycle_eq]; exact (G.on_list _).map
      · simp [(tg.1 x).2 s m, (h₀.1 x).2 s m, (h₁.1 x).2 s m, (k₀.1 x).2 s m, (k₁.1 x).2 s m]
      rw [G.copy_cocycle h₀ h₁, G.copy_cocycle k₀ k₁]
      refine ⟨G.g.map fun A => (rotation A (frame d 0) (frame d 1), rotation A (frame d 1) (frame d 2)), Label.map_map .., Label.map_map ..,
        (Label.map_map ..).trans (map_eq_of_ae ?_)⟩
      filter_upwards [G.isGram, ae_all_iff.2 G.spans] with A a s
      exact Subtype.ext (by simp only [Submonoid.coe_mul, a.coe_rotation (s _) (s _), a.change_mul (s _)])
  choose q t _ using fun j => G.exists_moves (j := 0) (j' := 0) (l := j) (l' := j) (by simp)
  have copy {p j l} (h : G.Moves p j l) : (w.image (perm (q j))).image (perm p) = w.image (perm (q l)) :=
    perm_perm.trans (o.congr (G.forall_sites.2 (forall_mem_range.2 fun x s m => by simp [((t _).1 x).2 s m, (h.1 x).2 s m])))
  have zero : w.image (perm (q 0)) = w := o.fixed (G.forall_sites.2 (forall_mem_range.2 fun x => ((t 0).1 x).2))
  refine ⟨fun j => w.image (perm (q j)), fun j => ⟨fun V => c.perm _ (m V), G.image_sites (t j).1 ▸ o.copy _⟩, copy, fun j l n => ?_⟩
  obtain ⟨p, x, y⟩ := G.exists_moves (j := 0) (j' := 1) (l := j) (l' := l) (by simpa)
  dsimp only
  rw [← copy x, ← copy y, ← G.copy_cocycle x y, ← Label.image_mul, ← copy tg, zero, (isMul_iff.1 e).2]

theorem exists_coordinates : ∃ (T : Type) (_ : MeasurableSpace T) (J : Label L T) (A : T → _) (m : Measurable A) (X : ℕ → T → Fin d → ℂ)
    (k : ∀ j, Measurable (X j)), J.map A m = G.g ∧ (∀ j, G.Window C j (range (frame d j)) (J.map (X j) (k j))) ∧
      (∀ {p j l}, G.Moves p j l → (J.map (X j) (k j)).image (perm p) = J.map (X l) (k l)) ∧
      ∀ᵐ t ∂J.law, ∀ j l, A t (true, j) (true, l) = star (X j t) ⬝ᵥ X l t := by
  obtain ⟨w, mem, copy, mul⟩ := G.exists_position c closed frozen
  obtain ⟨W, hW⟩ := exists_pi w fun j l => (eq_or_ne j l).elim (· ▸ .refl _) fun n => (mem j).2.commute (mem l).2 (G.disjoint_sites (disjoint_frame n))
  have new (a : Slot) : ∀ᶠ l in Filter.cofinite, a ∉ range (frame d l) :=
    Set.Subsingleton.finite (by rintro j ⟨_, rfl⟩ l ⟨_, h⟩; exact (frame_inj.1 h).1.symm) |>.eventually_cofinite_notMem (s := {l | a ∈ range (frame d l)})
  obtain ⟨J, hg, rfl⟩ := Commute.exists_pair (u := G.g) (v := W) <| in_pi (closed_inv _) fun j => hW j ▸
    Label.Commute.symm (u := w j) (in_matrix (w := G.g) (closed_inv (w j)) fun a b => by
    obtain ⟨l, n, x, y⟩ := ((Filter.eventually_cofinite_ne j).and ((new a).and (new b))).exists
    rw [← mul j l n.symm]
    exact Label.Commute.mul_left commute_map ((mem l).2.commute (G.on x y) (G.disjoint_sites disjoint_compl_right)))
  simp only [Label.map_map] at hW
  let e j (x : Option (ℕ × Fin d)) : Slot := x.elim (true, j) (frame d j)
  obtain ⟨F, mF, hF⟩ : ∃ F : Matrix (Option (ℕ × Fin d)) (Option (ℕ × Fin d)) ℂ × unitaryGroup (Fin d) ℂ → _, Measurable F ∧
      ∀ (A : Matrix Slot Slot ℂ) f a b u, F (A.submatrix (·.elim a f) (·.elim b f), u) = fun i => (u⁻¹.1 * coords A f) i b :=
    ⟨fun t i => (t.2⁻¹.1 * coords t.1 some) i none, .of_eval fun i => (measurable_entry i none).comp
      (measurable_mul (by fun_prop) ((measurable_coords some).comp measurable_fst)), fun _ _ _ _ _ => rfl⟩
  let Y j := J.map fun t => (t.1.submatrix (e j) (e j), t.2 j)
  have hY j {k} : J.map (fun t => F (t.1.submatrix (e j) (e j), t.2 j)) k = (Y j).map F mF := (Label.map_map ..).symm
  refine ⟨_, _, J, _, _, fun j t => F (t.1.submatrix (e j) (e j), t.2 j), fun j => by fun_prop, hg,
    fun j => ⟨forall_mem_range.2 fun _ => rfl, fun {P} cP h l => ?_, by rw [← hg]; exact commute_map, fun i o => ?_⟩, fun {p j l} h => ?_, ?_⟩
  · have := in_map₂ (w := J) (f := fun t => t.1.submatrix (Option.elim · (frame d j (0, ⟨0, G.spread.choose_spec.pos'⟩)) (frame d j)) (e j))
      (g := (·.2 j)) (m := by fun_prop) (k := by fun_prop) cP (in_matrix cP ?_) (by rw [hW]; exact fun V => l ⟨(mem j).1 V, (mem j).2 V⟩) F mF
    · simpa only [e, hF] using this
    have this x : ∀ y, (entry G.g (frame d j x) (e j y)).In P :=
      Option.rec (h _ ⟨x, rfl⟩) fun y V => l ⟨frozen _ _ V, G.on (mem_range_self x) (mem_range_self y) V⟩
    simp only [← hg, entry, Label.map_map] at this ⊢
    exact Option.rec (this _) this
  · rw [hY]
    refine inv_le_map _ (inv_of_coordinates ?_ ?_)
    · simpa only [Y, ← hg, Label.map_map] using G.g.inv_le_map (k := measurable_submatrix (e j) (e j)) i
    · simpa only [Y, Label.map_map, hW] using inv_of_indep fun V => (On.indep_compl ((mem j).2 V) o).symm
  · rw [hY, hY, image_map]; congr 1
    refine ext_prod ?_ (by simpa only [Y, ← image_map, Label.map_map, hW] using copy h)
    simpa only [Y, list, ← hg, ← image_map, Label.map_map] using G.copy_list (e := e j) (f := e l) (Option.rec h.2 h.1)
  have rel j (n : j ≠ 0) : ∀ᵐ t ∂J.law, rotation t.1 (frame d j) (frame d 0) * t.2 0 = t.2 j := by
    have := mul j 0 n
    simp only [← hW, cocycle, ← hg, Label.map_map, map_mul_map] at this
    exact ae_of_map_eq this
  filter_upwards [Label.ae_of_map hg G.isGram, Label.ae_of_map hg (ae_all_iff.2 G.spans), ae_all_iff.2 fun j => ae_all_iff.2 (rel j)] with t a s r j l
  have same j : F (t.1.submatrix (e j) (e j), t.2 j) = fun i => ((t.2 0)⁻¹.1 * coords t.1 (frame d 0)) i (true, j) := by
    suffices (t.2 j)⁻¹.1 * coords t.1 (frame d j) = (t.2 0)⁻¹.1 * coords t.1 (frame d 0) by rw [← this, hF]
    obtain rfl | n := eq_or_ne j 0; rfl
    rw [← a.change_coords (s 0) (f := frame d j), ← a.coe_rotation (s _) (s _), ← Matrix.mul_assoc, ← Submonoid.coe_mul, ← r j n, _root_.mul_inv_rev,
      inv_mul_cancel_right]
  have : ((t.2 0)⁻¹.1 * coords t.1 (frame d 0))ᴴ * ((t.2 0)⁻¹.1 * coords t.1 (frame d 0)) = t.1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (t.2 0)⁻¹.1, ← star_eq_conjTranspose, (t.2 0)⁻¹.2.1, Matrix.one_mul, a.coords_sq (s 0)]
  rw [same, same]; exact congr($this.symm (true, j) (true, l))

theorem exists_windows : ∃ (B B' : Set Slot) (p : Perm Site) (u : Fin d → Label L Prop), Disjoint B B' ∧ G.Takes p (true, 0) (true, 1) ∧
    (∀ i, G.Window C 0 B (u i) ∧ G.Window C 1 B' ((u i).image (perm p))) ∧
    (of fun i j => ∫ x, x ∂(entry G.g (true, 0) (true, 1)).lawOn (u i {x | x} ⊓ perm p (u j {x | x}))).det ≠ 0 := by
  obtain ⟨T, _, J, A, m, X, k, hg, w, copy, e⟩ := G.exists_coordinates c closed frozen
  choose q t _ using fun j => G.exists_moves (j := 0) (j' := 0) (l := j) (l' := j) (by simp)
  have law j : J.law.map (X 0) = J.law.map (X j) := congr(($(copy (t j))).law)
  obtain ⟨D, s⟩ := G.spread
  have int i : Integrable (· i) (J.law.map (X 0)) := by
    have i₀ : Integrable (fun A : Matrix Slot Slot ℂ => A (true, 0) (true, 0)) G.g.law := .of_integral_ne_zero (by simp [s.mean, s.pos.ne'])
    rw [← hg] at i₀
    refine (integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable (k 0).aemeasurable).2 <|
      ((i₀.comp_measurable m).re.add (integrable_const 1)).mono' (k 0).eval.aestronglyMeasurable (e.mono fun t e => ?_)
    have : ‖X 0 t i‖ ^ 2 ≤ (A t (true, 0) (true, 0)).re := by
      simpa [e, dotProduct, Complex.conj_mul', ← Complex.ofReal_pow] using Finset.single_le_sum (f := fun i => ‖X 0 t i‖ ^ 2) (by simp) (Finset.mem_univ i)
    show ‖X 0 t i‖ ≤ (A t (true, 0) (true, 0)).re + 1
    nlinarith
  obtain ⟨V, v, n⟩ := exists_integrals int fun v h => by
      by_contra n
      refine lt_irrefl d ((G.det_eq_zero_iff (e := fun j : Fin d => (true, j)) (by simp [Injective, Fin.val_inj])).1 ?_)
      rw [← hg]
      refine (ae_map_iff m.aemeasurable ((continuous_id.matrix_det.measurable.comp (measurable_submatrix ..)).eq_const 0).setOf).2 ?_
      filter_upwards [e, ae_all_iff.2 fun j => ae_of_ae_map (k j).aemeasurable (law j ▸ h)] with t e z
      have : (A t).submatrix (fun j : Fin d => (true, j)) (fun j : Fin d => (true, j)) = (of fun i (j : Fin d) => X j t i)ᴴ * of fun i (j : Fin d) => X j t i :=
        Matrix.ext fun j l => e j l
      exact (congrArg det this).trans ((det_mul ..).trans (mul_eq_zero_of_right _ (exists_vecMul_eq_zero_iff.1 ⟨v, n, funext fun j => z j⟩)))
  refine ⟨_, _, q 1, fun i => (J.map (X 0) (k 0)).map (· ∈ V i) (v i).mem, disjoint_frame (d := d) zero_ne_one, (t 1).2,
    fun i => ⟨(w 0).map, by rw [image_map, copy (t 1)]; exact (w 1).map⟩, ?_⟩
  set N := of fun j k => ∫ x in V j, x k ∂J.law.map (X 0)
  have ind := indepFun (w 0).on (w 1).on (G.disjoint_sites (by simpa [disjoint_frame] using by simp [frame]))
  refine ne_of_eq_of_ne (congrArg det (a₂ := Nᴴᵀ * Nᵀ) (Matrix.ext fun i j => ?_)) (by simpa using n)
  have mV := (k 0 (v i)).inter (k 1 (v j))
  have : (J.map (X 0) (k 0)).map (· ∈ V i) (v i).mem {x | x} ⊓ perm (q 1) ((J.map (X 0) (k 0)).map (· ∈ V j) (v j).mem {x | x}) =
      J (X 0 ⁻¹' V i ∩ X 1 ⁻¹' V j) := by
    rw [← image_apply, image_map, copy (t 1), J.inter (k 0 (v i)) (k 1 (v j)), Label.map_map, Label.map_map, 
      Label.map_apply _ .of_discrete, Label.map_apply _ .of_discrete]
    rfl
  rw [of_apply, this, ← hg, entry, Label.map_map, J.lawOn_map mV, integral_map (φ := fun t => A t (true, 0) (true, 1))
    ((measurable_entry ..).comp m).aemeasurable (by fun_prop),
    integral_congr_ae (ae_restrict_of_ae (e.mono fun _ e => e 0 1))]
  refine (setIntegral_map (f := fun x => star x.1 ⬝ᵥ x.2) ((v i).prod (v j)) (by fun_prop) ((k 0).prodMk (k 1)).aemeasurable).symm.trans ?_
  rw [ind.map_prod_eq_prod_map_map (k 0).aemeasurable (k 1).aemeasurable, ← law 1]
  refine (integral_finsetSum _ fun a _ => ((Complex.conjCLE.toContinuousLinearMap.integrable_comp (int a)).mul_prod (int a)).integrableOn).trans ?_
  exact Finset.sum_congr rfl fun a _ => (setIntegral_prod_mul (fun x : Fin d → ℂ => star (x a)) (fun x : Fin d → ℂ => x a) _ _).trans
    congr($integral_conj * _)

end Labels
end GaussianFoundations.Points.Isotropic
