import Gln.GaussianModel.Varieties.Descent.DegreeInterval
import Mathlib.Algebra.AlgebraicCard
noncomputable section
namespace GaussianVarieties.Descent
open GaussianCohomology Formula GaussianFoundations.Laurent Filter Topology
open GaussianFoundations (Site)
open RamanujanBound (copyAlong IsHard)
open Marked (pair)
variable {F U R J ι : Type} [OpField F] [OpField U] [OpField R] {T : Set Site}

instance countable_coords (X : Factor) : Countable X.Coords :=
  have : Countable Qbar := Set.countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)
  inferInstanceAs (Countable (Subtype _))

theorem disjoint_frames {a b : Frame} : a ⫫ b ↔ Disjoint (Set.range a) (.range b) := by rw [Frame.apart_iff, Frame.lies_iff, Set.subset_compl_iff_disjoint_left]

theorem lies_of_keeps (c : T.Countable) {X : Submodule F F} (k : ∀ x, Lies Tᶜ x → x ∈ keeping X) : Lies T X := by
  have f (g : Sym) (e : ∀ s ∈ T, g s = s) x (m : x ∈ X) : g • x ∈ X := by
    obtain ⟨_, ⟨θ, rfl⟩, l, h⟩ := OpField.swaps g T (fun _ => x) c e
    rw [← θ.mul_inv_eq_iff_eq_mul.2 (h 0)]
    exact k _ (l.of fun g e => θ.eq_inv_of_mul_eq_one_left (by rw [← e, ← smul_mul', θ.mul_inv, smul_one])) _ (X.smul_mem _ m)
  exact (lies_iff c).2 fun g e => Submodule.ext fun x => mem_copy.trans ⟨fun m => by simpa using f g e _ m, f _ (fun s m => g.symm_apply_eq.2 (e s m).symm) x⟩

def IsRat (φ : F →ₒ U) (X : Submodule U U) : Prop := ∃ Y : Submodule F F, Module.Finite F Y ∧ along φ.toRingHom Y = X

theorem along_iInf (φ : F →+* U) (V : ι → Submodule F F) [h : ∀ i, Module.Finite F (V i)] : along φ (⨅ i, V i) = ⨅ i, along φ (V i) := by
  classical
  have f (s : Finset ι) : Module.Finite F ↥(s.inf V) ∧ along φ (s.inf V) = s.inf (along φ <| V ·) := by
    induction s using Finset.induction with
    | empty => exact ⟨Module.Finite.top _ _, along_top⟩
    | insert i s _ ih => have := ih.1; rw [Finset.inf_insert, Finset.inf_insert, along_inf, ih.2]; exact ⟨inferInstance, rfl⟩
  refine eq_of_le_of_realDim_le (le_iInf fun i => along_mono (iInf_le _ i)) ((tendsto_nhds_unique (finite_iInf inferInstance).2 ((finite_iInf h).2.congr fun s => ?_)).trans_le (rdim_along_eq ..).ge)
  have := (f s).1; rw [← (f s).2, rdim_along_eq]

namespace IsRat
variable {φ : F →ₒ U} {X Y : Submodule U U}
theorem top : IsRat φ ⊤ := ⟨⊤, inferInstance, along_top⟩
theorem bot : IsRat φ ⊥ := ⟨⊥, inferInstance, along_bot⟩
protected theorem inf : IsRat φ X → IsRat φ Y → IsRat φ (X ⊓ Y) := by rintro ⟨X, _, rfl⟩ ⟨Y, _, rfl⟩; exact ⟨X ⊓ Y, inferInstance, along_inf⟩
protected theorem sup : IsRat φ X → IsRat φ Y → IsRat φ (X ⊔ Y) := by rintro ⟨X, _, rfl⟩ ⟨Y, _, rfl⟩; exact ⟨X ⊔ Y, inferInstance, along_sup⟩
protected theorem pre (f) : IsRat φ X → IsRat φ (pre X (φ f)) := by rintro ⟨X, _, rfl⟩; exact ⟨pre X f, inferInstance, along_pre⟩
protected theorem img (f) : IsRat φ X → IsRat φ (img X (φ f)) := by rintro ⟨X, _, rfl⟩; exact ⟨img X f, inferInstance, along_img⟩
theorem smul (g : Sym) : IsRat φ X → IsRat φ (g • X) := by rintro ⟨X, _, rfl⟩; exact ⟨g • X, inferInstance, (copy_along φ).symm⟩

protected theorem iInf {V : ι → Submodule U U} (h : ∀ i, IsRat φ (V i)) : IsRat φ (⨅ i, V i) := by
  choose W _ e using h
  exact ⟨_, inferInstance, (along_iInf _ W).trans (iInf_congr e)⟩

theorem exists_kernel : IsRat φ X → ∃ f, X = pre ⊥ (φ f) := by
  rintro ⟨Y, _, rfl⟩
  exact let ⟨e, p⟩ := exists_projects Y; ⟨e - 1, by simpa using (p.along φ.toRingHom).eq_pre⟩
end IsRat

abbrev solutions (m : Option J → Submodule F F) (s : Finset J) (w : Option J → F) := m none ⊓ pre ⊥ (w none) ⊓ ⨅ j : s, pre (m j.1) (w j.1)

structure HasType (m : Option J → Submodule F F) (t : Finset J → (Option J → F) → ℝ) : Prop where
  le (j) : m j ≤ m none
  out : ∃ f : Option J → F, (∀ j, m j = pre ⊥ (f j)) ∧ ∀ s w, pair s w f = t s w

variable [Countable J] {m m' : Option J → Submodule F F} {s : Finset J} {f w : Option J → F} {t : Finset J → (Option J → F) → ℝ}

theorem pair_eq (h : w ⫫ f) : pair s w f = rdim F (solutions (pre ⊥ <| f ·) s w) := by
  obtain ⟨T, -, a, b⟩ := h.exists_countable
  refine (Marked.solve_apart (c := (lying F Tᶜ).subtype) (·.2) b.apply (fun c j => commute_lies c.2 (b.apply j) disjoint_compl_left) fun j => ⟨_, a.apply j⟩).symm.trans
    (congrArg (fun X : Submodule F F => rdim F X) (Submodule.ext fun x => ?_))
  simp [Marked.mem_solve_kernels, and_assoc]

omit [Countable J] in
theorem pair_smul (g k : Sym) : pair s (g • w) (k • f) = pair s w f := by
  have e (g : Sym) (x : F) : copyAlong g.toEmbedding x = g • x := RamanujanBound.copyAlong_eq (Nominal.lies x) fun _ _ => rfl
  simpa only [e] using! Marked.pair_copy (s := s) (w := w) (f := f) g.toEmbedding k.toEmbedding

theorem HasType.eq (h : HasType m t) (d : m ⫫ w) : t s w = rdim F (solutions m s w) := by
  obtain ⟨f, e, p⟩ := h.out
  obtain ⟨g, fix, d⟩ := d.exists_copy f
  rw [← p, ← pair_smul 1 g, one_smul, pair_eq d.symm]
  exact congrArg (fun m => rdim F (solutions m s w)) (.trans (funext fun j => by simp [e j]) fix)

theorem HasType.finite (h : HasType m t) (j) : Module.Finite F (m j) := let ⟨_, e, _⟩ := h.out; e j ▸ inferInstance

theorem hasType_of [∀ j, Module.Finite F (m j)] (le : ∀ j, m j ≤ m none) (e : Site ↪ Site) (l : Lies (.range e : Set Site)ᶜ m)
    (h : ∀ s w, rdim F (solutions m s (copyAlong e <| w ·)) = t s w) : HasType m t := by
  choose f k using fun j => (⟨_, (exists_projects (m j)).choose_spec.eq_pre⟩ : ∃ f, m j = pre ⊥ f)
  refine ⟨le, f, k, fun s w => .trans ?_ ((HasType.eq ⟨le, f, k, fun _ _ => rfl⟩ (l.apart (lies_pi.2 fun _ => RamanujanBound.lies_copyAlong ..) disjoint_compl_left)).trans (h s w))⟩
  have i (x : F) : copyAlong (.refl _) x = x := (RamanujanBound.copyAlong_eq (g := 1) (Nominal.lies x) fun _ _ => rfl).trans (one_smul ..)
  simpa only [i] using (Marked.pair_copy (s := s) (w := w) (f := f) e (.refl _)).symm

theorem HasType.exists_unit [IsHard (lin F)] [Saturated F] (h : HasType m t) (h' : HasType m' t) : ∃ θ : Fˣ, ∀ j, img (m j) θ = m' j := by
  have dim (X : Submodule F F) (θ : Fˣ) : rdim F (img X θ) = rdim F X := Marked.realDim_map_eq₂ (by simp)
  suffices ∀ {m m' : Option J → Submodule F F}, HasType m t → HasType m' t → ∃ θ : Fˣ, ∀ j, img (m j) θ ≤ m' j from
    have _ := h.finite; let ⟨_, l'⟩ := this h' h
    (this h h').imp fun θ l j => eq_of_le_of_realDim_le (l j) (by simpa only [dim] using dim_mono (l' j))
  intro m m' h h'
  have := h.finite
  obtain ⟨f, e, p⟩ := h.out
  obtain ⟨g, e', p'⟩ := h'.out
  choose q pr using fun j => exists_projects (m j)
  choose u c using fun i : Finset J × ℕ => let ⟨_, pos, k⟩ := Marked.exists_modulus F i.1 (Nat.one_div_pos_of_nat (n := i.2)); k f g (by simp [p, p', pos.le])
  let V := Ultrafilter.of (atTop ×ˢ atTop : Filter (Finset J × ℕ))
  have := Saturated.neBot (R := F) V
  have small j : Tendsto (fun i => ‖q j * (u i).1 * g j - 0‖) V (𝓝 0) := .mono_left (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ((tendsto_fst.eventually_ge_atTop j.toFinset).mono fun i l => by
      obtain ⟨a, b, k⟩ := c i j (by cases j <;> simp_all)
      have x : q j * f j = 0 := (e j).le (pr j).mem
      have y : q j * f none = 0 := (e none).le (h.le j (pr j).mem)
      exact le_of_eq_of_le (by simp [mul_sub, ← mul_assoc, x, y]) ((rank_mul_le_right (q j) _).trans k)) (tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd)) (Ultrafilter.of_le _)
  obtain ⟨L, a, b, l⟩ := ((Limit.eq_of_eventually (U := V) (s := fun L => L (u · |>.1) * L (u · |>.2)) (t := fun _ => 1) (.of_forall (u · |>.3))).and <|
    (Limit.eq_of_eventually (s := fun L => L (u · |>.2) * L (u · |>.1)) (t := fun _ => 1) (.of_forall (u · |>.4))).and <| eventually_countable_forall.2 fun j =>
      Limit.eq_of_tendsto (s := fun x : Unit → F => q j * x () * g j) (t := fun _ => 0) (by is_term) (by is_term) (fun i _ => (u i).1) (small j)).exists
  exact ⟨⟨_, _, a, b⟩, fun j => by rw [← (pr j).span, img_span, Submodule.span_singleton_le_iff_mem, e' j]; exact l j⟩

abbrev marksOf (f : Option J → F) (j : Option J) := pre ⊥ (f none) ⊓ pre ⊥ (f j)

theorem hasType_marksOf (f : Option J → F) : HasType (marksOf f) (pair · · f) := by
  obtain ⟨T, c, l⟩ := exists_lies f
  obtain ⟨e, r⟩ := Angles.Exact.exists_onto_compl c
  refine hasType_of (by simp) e (by rw [r, compl_compl]; exact l.of fun g e => funext fun j => by simp [show ∀ j, g • f j = f j from congrFun e]) fun s w => ?_
  have o j : Lies Tᶜ (copyAlong e (w j)) := r ▸ RamanujanBound.lies_copyAlong ..
  refine .trans (congrArg (fun X : Submodule F F => rdim F X) (Submodule.ext fun x => ?_)) ((pair_eq ((lies_pi.2 o).apart l disjoint_compl_left)).symm.trans (Marked.solve_copy ..))
  by_cases z : x * f none = 0 <;> simp [z, fun j => (commute_lies (o j) (l.apply none)).right_comm]

variable [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R}

theorem hasType_lim {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] {x : ∀ i, Marked R R J (V i)} [∀ i, FinDim R (x i).top] {w c} {C : ℝ}
    (h : γ.IsModel w x c f) {m : Option J → ℕ → Submodule R R} [∀ j i, Module.Finite R (m j i)] (le : ∀ j i, m j i ≤ m none i) (e : Site ↪ Site)
    (l : Lies (.range e : Set Site)ᶜ (lim γ.filter <| m ·)) (eq : ∀ i s v, rdim R (solutions (m · i) s (copyAlong e <| v ·)) = rdim R ((x i).solve s v) / w i / C) :
    HasType (lim γ.filter <| m ·) (c * pair · · (γ.emb <| f ·) / C) := hasType_of (fun j => lim_mono (le j)) e l fun s v => by
  obtain ⟨v, rfl⟩ := (UltraPower.mk_surjective γ.filter).comp_left v
  rw [show solutions _ s _ = lim γ.filter fun i => solutions (m · i) s (copyAlong e <| v · i) by simp [lim_iInf, Marked.mk_copyAlong]]
  refine tendsto_nhds_unique ((tendsto_realDim ..).congr fun i => eq ..) (.div_const (((γ.tendsto_pair s (fun i j => v j i) f).const_mul c).congr_dist ?_) _)
  exact Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (Germs.isNear_iff.1 (h.2 s ε p)).mono fun i k => by simpa [Real.dist_eq, abs_sub_comm] using k (v · i)

theorem isRat_marksOf (φ : F →ₒ U) (j) : IsRat φ (marksOf (φ <| f ·) j) := .inf (.pre _ .bot) (.pre _ .bot)

omit [Algebra Qbar R] in
theorem exists_unit_lift {𝒰 : Ultrafilter ℕ} (θ : (UltraPower R 𝒰)ˣ) : ∃ u : ℕ → Rˣ, UltraPower.mk 𝒰 (u · |>.1) = θ := by
  obtain ⟨x, e⟩ := UltraPower.mk_surjective 𝒰 θ.1
  choose u l using fun i => Marked.exists_unit 0 (x i)
  have z : UltraPower.mk 𝒰 (Marked.proj 0 <| x ·) = 0 := θ.mul_left_eq_zero.1 (by rw [← e, ← map_mul]; exact (congrArg _ (funext fun _ => Marked.proj_right)).trans (map_zero _))
  have one : Marked.proj (0 : R) 0 = 1 := by simpa using Marked.proj_eq (0 : R) 0
  exact ⟨u, ((UltraPower.mk_eq_mk _).2 (squeeze_zero (fun _ => norm_nonneg _) (by simpa [one] using l) (tendsto_zero_iff_norm_tendsto_zero.1 ((UltraPower.mk_eq_zero _).1 z)))).trans e⟩

variable {S : Blocks}

def Model.Rational (M : Model R S γ.n) (a : S.ι → ℝ) (A : Set S.Mark) : Prop :=
  IsRat γ.emb.toOpHom (M.deg _ a) ∧ ∀ m ∈ A, IsRat γ.emb.toOpHom (M.deg _ a ⊓ M.mark _ m)

set_option backward.isDefEq.respectTransparency false in
variable (γ) in
theorem exists_rational [IsHard (lin F)] [γ.HasSections] (l : Frame) (a : S.ι → ℝ) {L : ℕ} {s : ℤ} (mem : s ∈ Finset.Icc (0 : ℤ) L) (pos : ∀ k, 0 < a k + s)
    {A : Set S.Mark} (count : A.Countable) : ∃ M : Window R S γ.n, M.sites = .range l ∧ M.a = a ∧ M.L = L ∧ M.Rational (a · + s) A := by
  have := count.to_subtype
  have : IsHard (lin (UltraPower R γ.filter)) := .map γ.emb.toLin.toEmb
  obtain ⟨C, ⟨M, sites, rfl, rfl, rfl⟩, f, model⟩ := ((exists_window γ l.fst a L).and
    (tendsto_natCast_atTop_atTop.eventually (Germs.isRational_of_finite (x := fun i => (S.lineSpace R (γ.un S i) (γ.round (a · + s) i)).reindex (Subtype.val : A → _))
      fun t => Germs.HasSections.out (γ := γ) (fun j : t => j.1.1) pos).eventually_isModel)).exists
  obtain ⟨e, r⟩ := Angles.Exact.exists_onto_compl M.countable
  let I (j : Option A) i : Submodule Qbar S.Ring := j.elim ⊤ (markSpace ·.1 (γ.n i))
  have top i : (M.real i).cond (I none i) = ⊤ := eq_top_iff.2 fun _ _ => (Real.mem_cond _).2 fun _ => trivial
  have type := hasType_lim (C := M.C) model (m := fun j i => M.degAt (M.a · + s) i ⊓ (M.real i).cond (I j i)) (by simp only [top]; simp [-le_inf_iff]) e
    (by rw [r, compl_compl]; exact (lies_iff M.countable).2 fun g e => funext fun a => (by
      simp only [Pi.smul_apply, copy_lim, copy_inf, copy_span, (Real.lies_cond _).fixed e, (Real.lies_top _).fixed e])) fun i t v => by
      have o j : Lies M.sitesᶜ (copyAlong e (v j)) := r ▸ RamanujanBound.lies_copyAlong ..
      let x := (S.lineSpace R (γ.un S i) (γ.round (M.a · + s) i)).reindex (Subtype.val : A → _)
      have := (M.real i).push_comap (Y := x.solve t (copyAlong e <| v ·)) fun c l y m => by
        rw [right_eq]; rw [Marked.mem_solve] at m ⊢
        exact ⟨x.act_top (.op c) m.1, fun j k => by simpa [x, mul_assoc, (commute_lies l (o j)).eq] using x.act_cond (.op c) (m.2 j k)⟩
      rw [inf_of_le_right (b := x.solve ..) (inf_le_left.trans (Submodule.baseChange_mono R (M.has mem i)))] at this
      rw [← Marked.solve_copy _ e, ← this, Unfolds.rdim_push_eq_mul _ inf_le_left, div_div, mul_comm _ (M.C : ℝ), ← Nat.cast_mul,
        mul_div_cancel_left₀ _ (by have := M.pos; have := γ.volume_pos S i; push_cast; positivity)]
      refine congrArg (fun X : Submodule R R => rdim R X) (Submodule.ext fun y => ?_)
      have k j := keeping_inf (keeps_apart (span_apart ((M.real i).lies_top.apart (o j) disjoint_compl_right))) ((M.real i).keeps_cond (I := S.sections (rounded (M.a · + s) (γ.n i))) (o j)) y
      by_cases m : y ∈ M.degAt (M.a · + s) i
      · have z := (M.real i).vector_eq_zero (k none m).1
        replace k j := k j m
        simp only [Submodule.mem_inf, Real.cond_eq, Submodule.mem_comap, Real.vector_off _ (o _), right_eq] at k m z
        simp [Marked.mem_solve, Option.forall, x, I, Real.cond_eq, Real.vector_off _ (o _), right_eq, k, m, z, -Subtype.forall]
        exact fun _ => Subtype.forall
      · exact iff_of_false (m ·.1.1.1) fun h => m ⟨h.1, (Real.cond_eq _).ge h.2.1⟩
  simp only [mul_div_cancel_left₀ _ model.1.ne'] at type
  obtain ⟨θ, eq⟩ := (hasType_marksOf _).exists_unit type
  obtain ⟨u, lift⟩ := exists_unit_lift θ
  obtain ⟨g, fix, lies⟩ := exists_move_into (Nominal.lies fun i => ((u i).1, (u i).2)) M.countable (Set.infinite_range_of_injective l.snd.injective)
    (sites ▸ disjoint_frames.1 Frame.fst_apart_snd)
  have sub : M.sites ⊆ .range l := sites ▸ Set.range_comp_subset_range _ l
  replace lies i := lies_prod.1 ((lies.mono (Set.union_subset (Set.inter_subset_right.trans sub) (Set.range_comp_subset_range _ l))).apply i)
  let M' : Window R S γ.n := { M with
    sites := .range l, countable := Set.countable_range _, real i := ((M.real i).mono sub).conj ((u i).map (MulDistribMulAction.toMonoidHom R g)) (by exact lies i) }
  have rat j : IsRat γ.emb.toOpHom (lim γ.filter fun i => M'.degAt (M.a · + s) i ⊓ (M'.real i).cond (I j i)) := by
    convert (isRat_marksOf (f := f) γ.emb.toOpHom j).smul g
    rw [show marksOf _ j = pre (img (marksOf (γ.emb <| f ·) j) θ) θ by ext; simp, eq, ← lift, ← lim_pre, copy_lim]
    simp only [copy_pre, copy_inf, copy_span, (Real.lies_cond _).fixed fix, (Real.lies_top _).fixed fix, Model.degAt, M', Real.cond_conj, Real.top_conj]; rfl
  exact ⟨M', rfl, rfl, rfl, by simpa only [show ∀ i, (M'.real i).cond (I none i) = ⊤ from fun _ => eq_top_iff.2 fun _ _ => (Real.mem_cond _).2 fun _ => trivial, inf_top_eq] using rat none,
    fun m k => by rw [← lim_inf]; exact rat (some ⟨m, k⟩)⟩
end GaussianVarieties.Descent
