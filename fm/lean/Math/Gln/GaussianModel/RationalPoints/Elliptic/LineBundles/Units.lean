import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.ExactSequences
import Gln.GaussianModel.RationalPoints.Elliptic.Algebra.Forms
import Gln.GaussianModel.RationalPoints.Elliptic.GroupLaw.Defs

noncomputable section
namespace GaussianFoundations.Points.Vect
open Module Variety
variable {k : Type} [Field k] [Ground k] {ι κ μ α X Y : Type} [Finite ι] [Finite κ] [Finite μ] [Variety k X] [Variety k Y]
  {u : X → ι → k} {v : X → κ → k}

theorem of_span_act (h : Subbundle fun p => k ∙ u p) (f : Matrix κ ι k) (n : ∀ p, act f (u p) ≠ 0) :
    of (fun p => k ∙ act f (u p)) = of fun p => k ∙ u p := by
  have e (p) : (k ∙ u p).map (actₗ k f) = k ∙ act f (u p) := by simp [Submodule.map_span]
  refine (of_eq_of h (h.map f e fun p q => by rw [finrank_span_singleton (n p), finrank_span_singleton (n q)]) f e fun p w m z => ?_).symm
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 m
  simp_all

theorem of_span_eq (h : Subbundle fun p => k ∙ u p) (h' : Subbundle fun p => k ∙ v p) {f : Matrix μ ι k} {g : Matrix μ κ k}
    (e : ∀ p, act f (u p) ≠ 0 ∧ k ∙ act f (u p) = k ∙ act g (v p)) : of (fun p => k ∙ u p) = of fun p => k ∙ v p := by
  rw [← of_span_act h f fun p => (e p).1, ← of_span_act h' g fun p z => by simpa [z] using e p]; simp only [e]

theorem of_prod [Fintype α] {u : α → X → ι → k} (h : ∀ l, Subbundle fun p => k ∙ u l p) :
    Subbundle (fun p => k ∙ fun w : α → ι => ∏ l, u l p (w l)) ∧ of (fun p => k ∙ fun w : α → ι => ∏ l, u l p (w l)) = ∏ l, of fun p => k ∙ u l p := by
  have r {ι κ : Type} [Finite ι] (e : ι ≃ κ) (v : ι → k) : QuotientVectorBundle.rename e (k ∙ v) = k ∙ fun a => v (e.symm a) := by
    rw [← QuotientVectorBundle.map_eq_rename, Submodule.map_span, Set.image_singleton, actₗ_apply, act_scalarMatrix_of_formula]
  revert α
  apply Fintype.induction_empty_option
  · intro α β _ e ih u h
    let _ := Fintype.ofEquiv β e.symm
    obtain ⟨b, q⟩ := ih (u := fun l => u (e l)) fun l => h (e l)
    refine (of_rename b (e.arrowCongr (.refl _)) fun p => ?_).imp_right fun t => t.trans (q.trans (Fintype.prod_equiv e _ _ fun _ => rfl))
    rw [r]; exact congrArg (k ∙ ·) (funext fun w => Fintype.prod_equiv e _ _ fun _ => rfl)
  · intro u _
    have e : (k ∙ fun _ : PEmpty.{1} → ι => (1 : k)) = ⊤ :=
      top_unique fun v _ => Submodule.mem_span_singleton.2 ⟨v PEmpty.elim, funext fun _ => (mul_one _).trans (congrArg v (Subsingleton.elim ..))⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, e]; simp
  · intro α _ ih u h
    obtain ⟨b, q⟩ := ih (u := fun l => u (some l)) fun l => h (some l)
    rw [Fintype.prod_option, ← q, ← of_tensor (h none) b]
    exact of_rename ((h none).tensor b) (Equiv.piOptionEquivProd (β := fun _ => ι)).symm fun p => by
      rw [tensor_span_singleton, r]; simp only [Fintype.prod_option]; rfl

theorem mul_quot (h : Subbundle fun p => k ∙ u p) {H : X → Submodule k (κ → k)} (b : Subbundle H) (f : (ι × κ → k) →ₗ[k] k)
    (e : ∀ p w, w ∈ H p ↔ f (fun i => u p i.1 * w i.2) = 0) (n : ∀ p, ∃ w, w ∉ H p) : of (fun p => k ∙ u p) * (QuotientVectorBundle.quot b).cls = 1 := by
  rw [of_eq h, cls_mul, one_def]
  refine QuotientVectorBundle.cls_eq_of_onto (matrixOf (.pi fun _ : Unit => f)) (fun p => top_unique fun v _ => Submodule.mem_sup_left ?_) (fun p => ?_) ?_
  · obtain ⟨w, n⟩ := n p
    rw [e] at n
    exact ⟨_, Submodule.smul_mem _ (v () / f fun i => u p i.1 * w i.2) (mul_mem_tensor (w := w) (Submodule.mem_span_singleton_self _) trivial),
      by ext; simp [n]⟩
  · simp only [QuotientVectorBundle.bot_tensor, bot_sup_eq, Submodule.map_le_iff_le_comap, tensor_le, Submodule.mem_span_singleton, e]
    rintro _ ⟨c, rfl⟩ w m
    have := f.map_smul c fun i => u p i.1 * w i.2
    simpa [m, funext_iff, Pi.smul_def, mul_assoc] using this
  have p : X := proj.symm 0
  obtain ⟨w, n⟩ := n p
  let g : Dual k (κ → k) := f ∘ₗ .pi fun i => u p i.1 • .proj i.2
  have a := g.finrank_ker_add_one_of_ne_zero fun z => n ((e p w).2 (LinearMap.congr_fun z w))
  rw [← show H p = LinearMap.ker g from Submodule.ext (e p), ← finrank_top k (κ → k), (QuotientVectorBundle.quot b).finrank_eq p] at a
  rw [QuotientVectorBundle.rank_mul, QuotientVectorBundle.rank_sub _ p, QuotientVectorBundle.rank_sub _ p, ← add_left_cancel a, finrank_span_singleton fun z => n (by simp [e, z, ← Pi.zero_def])]; simp

theorem mul_dual (h : Subbundle fun p => k ∙ u p) (n : ∀ p, u p ≠ 0) : of (fun p => k ∙ u p) * (QuotientVectorBundle.quot h.perp).cls = 1 := by
  have := Fintype.ofFinite ι
  refine mul_quot h _ (∑ i, .proj (i, i)) (fun p w => by rw [mem_perp_span]; simp [dotProduct]) fun p => ?_
  by_contra! z
  exact n p (dotProduct_eq_zero _ fun w => mem_perp_span.1 (z w) _ rfl)

variable {φ ψ χ : X → M k}

def ofMap (φ : X → M k) : Vect X := of fun p => pencil (φ p)

theorem isUnit_ofMap (m : Morphism φ) : IsUnit (ofMap φ) := .of_mul_eq_one _ (mul_dual (m.pull .pencil) fun _ => pencil_ne_zero _)
theorem pull_ofMap {ψ : Y → X} (m : Morphism ψ) (h : Morphism φ) : pull ψ m (ofMap φ) = ofMap fun p => φ (ψ p) := pull_of m (h.pull .pencil)

theorem of_chart [Fintype α] {φ : X → α → M k} (m : ∀ l, Morphism (φ · l)) :
    Subbundle (fun p => k ∙ (chart · (φ p))) ∧ of (fun p => k ∙ (chart · (φ p))) = ∏ l, ofMap (φ · l) := by
  simp only [chart_eq]; exact of_prod fun l => (m l).pull .pencil

theorem ofMap_cube (a : Morphism φ) (b : Morphism ψ) (c : Morphism χ) :
    ofMap (fun p => φ p + ψ p) * ofMap (fun p => φ p + χ p) * ofMap (fun p => ψ p + χ p) = ofMap φ * ofMap ψ * ofMap χ * ofMap fun p => φ p + ψ p + χ p := by
  obtain ⟨f, g, e⟩ := cube k
  have l := of_chart (φ := fun p => ![φ p + ψ p, φ p + χ p, ψ p + χ p]) fun l => by fin_cases l <;> dsimp <;> fun_prop
  have r := of_chart (φ := fun p => ![φ p, ψ p, χ p, φ p + ψ p + χ p]) fun l => by fin_cases l <;> dsimp <;> fun_prop
  simpa [Fin.prod_univ_three, Fin.prod_univ_four] using l.2.symm.trans ((of_span_eq l.1 r.1 fun _ => e ..).trans r.2)

theorem of_forms_eq {d} (h : ∀ i, IsForm d (u · i)) (h' : ∀ i, IsForm d (v · i)) (n : ∀ p, u p ≠ 0) (n' : ∀ p, v p ≠ 0) :
    of (fun p => k ∙ u p) = of fun p => k ∙ v p := by
  have b : Subbundle fun p => k ∙ Sum.elim (u p) (v p) := .span ⟨d, Sum.rec h h'⟩ fun p z => n p (congrArg (· ∘ Sum.inl) z)
  simpa using (of_span_act b (Mat.fst.toK k) (by simpa)).trans (of_span_act b (Mat.snd.toK k) (by simpa)).symm

theorem of_forms_prod {d} (h : ∀ i, IsForm d (u · i)) (n : ∀ p, u p ≠ 0) : of (fun p => k ∙ u p) = d.prod fun j m => ofMap (X := X) (proj · j) ^ m := by
  suffices ∃ (κ : Type) (_ : Finite κ) (v : X → κ → k), (∀ i, IsForm d (v · i)) ∧ (∀ p, v p ≠ 0) ∧
      of (fun p => k ∙ v p) = d.prod fun j m => ofMap (X := X) (proj · j) ^ m from let ⟨_, _, _, h', n', e⟩ := this; (of_forms_eq h h' n n').trans e
  clear h
  classical
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective d
  induction s using Multiset.induction with
  | empty =>
    have e : (k ∙ fun _ : Unit => (1 : k)) = ⊤ := top_unique fun v _ => Submodule.mem_span_singleton.2 ⟨v (), by ext; simp⟩
    exact ⟨Unit, inferInstance, fun _ _ => 1, fun _ => by simpa using .const 1, by simp [funext_iff], by simp [e]⟩
  | cons j s ih =>
    obtain ⟨κ, _, v, h, n, e⟩ := ih
    rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
    refine ⟨Fin 2 × κ, inferInstance, fun p i => pen (proj p j) i.1 * v p i.2, fun i => (IsForm.pen j _).mul (h _), fun p => ?_, ?_⟩
    · obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (exists_pencil_eq_one (proj p j)) (Function.ne_iff.1 (n p))
      exact Function.ne_iff.2 ⟨(a, b), by simpa [ha]⟩
    · simp only [← tensor_span_singleton]
      rw [of_tensor (.span (.pen j) (by simp)) (.span ⟨_, h⟩ n), e, Finsupp.prod_add_index' (by simp) fun _ => pow_add _]; simp [ofMap, pencil]

theorem of_forms_pow {u : M k → ι → k} {d} (h : ∀ i, IsForm (.single (() : Idx (M k)) d) (u · i)) (n : ∀ p, u p ≠ 0) (m : Morphism φ) :
    of (fun p => k ∙ u (φ p)) = ofMap φ ^ d := by
  rw [← pull_of m (.span ⟨_, h⟩ n), of_forms_prod h n, Finsupp.prod_single_index (by simp), map_pow, pull_ofMap m (.proj _)]; rfl

private theorem form (a) : IsForm (X := M k) (.single () 1) fun p => pen p a := .pen (X := M k) () a

theorem ofMap_turn (m : Morphism φ) : ofMap (fun p => M.turn (φ p)) = ofMap φ := by
  rw [← pow_one (ofMap φ), ← of_forms_pow (u := fun p => ![pen p 0, -pen p 1]) (Fin.forall_fin_two.2 ⟨form 0, (form 1).neg⟩)
    (fun p => by cases p using M.cases <;> simp) m]
  simp only [ofMap, M.pencil_turn]

theorem ofMap_add_turn (m : Morphism φ) : ofMap (fun p => φ p + M.turn (φ p)) = ofMap φ ^ 2 := by
  have i := Ground.i_sq (k := k)
  have two := Ground.two_ne (k := k)
  let u (p : M k) : Fin 2 → k := ![2 * Ground.i * (pen p 0 * pen p 1), pen p 1 * pen p 1 - pen p 0 * pen p 0]
  have e (p : M k) : ∃ c : k, c ≠ 0 ∧ u p = c • pen (p + M.turn p) := by
    cases p using M.cases with | zero => exact ⟨1, by simp [u]⟩ | mk x y h => ?_
    obtain rfl | n := eq_or_ne x 0
    · obtain rfl : y = 0 := by simpa using h
      rw [show M.turn (M.mk 0 0 h) = -M.mk 0 0 h by simp, add_neg_cancel]
      exact ⟨-1, by simp [u]⟩
    obtain ⟨l, e⟩ : ∃ l, 2 * x * l = (1 - Ground.i) * y := ⟨_, mul_div_cancel₀ _ (mul_ne_zero two n)⟩
    rw [M.turn_mk, M.mk_add_mk _ _ l (by grind) (mul_left_cancel₀ (mul_ne_zero two n) (by grind))]
    refine ⟨2 * Ground.i * x, by grind, ?_⟩
    suffices x * x - 1 = 2 * Ground.i * x * l ^ 2 by simpa [u]
    exact mul_left_cancel₀ (mul_ne_zero two n) (by grind)
  choose c n e using e
  have f (a b) := ((form (k := k) a).mul (form b)).cast (Finsupp.single_add ..).symm
  rw [← of_forms_pow (u := u) (Fin.forall_fin_two.2 ⟨(f 0 1).const_mul _, (f 1 1).sub (f 0 0)⟩) (by simp [e, n]) m]
  simp only [e, Submodule.span_singleton_smul_eq (n _).isUnit]; rfl

theorem exact_ofMap (h : Morphism φ) (m : ℕ) : ∃ y, ofMap φ ^ m * y = 1 ∧ Exact (ofMap φ ^ m) 2 y := by
  let u (p : M k) (a) := pen p a ^ m
  have f (a) : IsForm (X := M k) (.single () m) (u · a) := ((form a).pow m).cast (by simp)
  have n (p) : u p ≠ 0 := Function.ne_iff.2 <| (exists_pencil_eq_one p).imp fun a e => by simp [u, e]
  have b := h.pull (.span ⟨_, f⟩ n)
  rw [← of_forms_pow f n h]
  have e (p) (w : Fin 2 → k) : w ∈ k ∙ u p ↔ u p 0 * w 1 - u p 1 * w 0 = 0 := by
    rw [Submodule.mem_span_singleton]
    refine ⟨by rintro ⟨c, rfl⟩; simp; ring, fun e => ?_⟩
    obtain q | q := Fin.exists_fin_two.1 (exists_pencil_eq_one p)
    · exact ⟨w 0, by simp [funext_iff, u, q] at e ⊢; grind⟩
    · exact ⟨w 1, by simp [funext_iff, u, q] at e ⊢; grind⟩
  refine ⟨_, mul_quot b b (.proj (0, 1) - .proj (1, 0)) (fun p => e _) fun p => ?_, by simpa using (QuotientVectorBundle.quot b).exact⟩
  by_contra! z
  simp only [e] at z
  exact n (φ p) (funext (Fin.forall_fin_two.2 ⟨by simpa using z ![0, 1], by simpa using z ![1, 0]⟩))

theorem exists_cover {E : X → Submodule k (ι → k)} (h : Subbundle E) : ∃ (n m : ℕ) (κ : Type) (_ : Finite κ) (c : X → κ → k) (s : Fin n → ι → κ),
    (∀ a, IsForm (uniform X m) (c · a)) ∧ (∀ p, c p ≠ 0) ∧ ∀ p, E p = .span k (.range fun b i => c p (s b i)) := by
  obtain ⟨m, n, u, f, e⟩ := h.exists_span.exists
  refine ⟨n, m, (Idx X → Fin 2) ⊕ Fin n × ι, inferInstance, fun p => Sum.elim (chart · p ^ m) fun i => u i.1 p i.2, fun b i => .inr (b, i),
    Sum.rec (IsForm.chart_pow · m) fun _ => f _ _, fun p => ?_, e⟩
  obtain ⟨c, e⟩ := exists_chart p
  exact Function.ne_iff.2 ⟨.inl c, by simp [e]⟩

end GaussianFoundations.Points.Vect
