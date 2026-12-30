import Gln.GaussianModel.Foundations.SlidingFunctions.Consequences.Functoriality

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Consequences
open Systems Matrix MeasureTheory Function
variable {G G' : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group G'] [TopologicalSpace G'] [T2Space G'] {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : ℚ_[ℓ] →+* ℂ} {H : Subgroup GalQ} {φ : G → ℂ} {k : IntermediateField ℚ Qbar} [NumberField k] {S : System k ℓ}

theorem exists_descend {M : Type} [Group M] [TopologicalSpace M] (q : G →ₜ* G') (s : Surjective q) (f : G →ₜ* M) (h : ∀ g, q g = 1 → f g = 1) :
    ∃ f' : G' →ₜ* M, ∀ g, f' (q g) = f g :=
  let f' := q.toMonoidHom.liftOfSurjective s ⟨f.toMonoidHom, h⟩
  have e (g) : f' (q g) = f g := MonoidHom.liftOfRightInverse_comp_apply ..
  ⟨⟨f', (q.continuous.isClosedMap.isQuotientMap q.continuous s).continuous_iff.2 (f.continuous.congr fun g => (e g).symm)⟩, e⟩

variable [IsTopologicalGroup G] [IsTopologicalGroup G'] [Calculus]

theorem mem_of_separates {X : Set (G → ℂ)} (irr : ∀ ψ ∈ X, IsIrr ⊤ ψ ∧ Continuous ψ ∧ star ψ ∈ X) (one : 1 ∈ X)
    (mul : ∀ ψ ∈ X, ∀ χ ∈ X, ∀ u ∈ pieces ⊤ (ψ * χ), u ∈ X) (sep : ∀ g, (∀ ψ ∈ X, g ∈ kernel ψ) → g = 1) (i : IsIrr ⊤ φ) (c : Continuous φ) : φ ∈ X := by
  let 𝒞 : Subsemiring (G → ℂ) :=
    { carrier := {f | IsChar ⊤ f ∧ Continuous f ∧ ∀ u ∈ pieces ⊤ f, u ∈ X}
      zero_mem' := ⟨.zero, continuous_const, by simp⟩
      one_mem' := ⟨(irr 1 one).1.isChar, continuous_const, by simpa [(irr 1 one).1.pieces_eq]⟩
      add_mem' a b := ⟨a.1.add b.1, a.2.1.add b.2.1, fun u m => (Multiset.mem_add.1 (a.1.pieces_add b.1 ▸ m)).elim (a.2.2 u) (b.2.2 u)⟩
      mul_mem' a b := ⟨a.1.mul b.1, a.2.1.mul b.2.1, fun u m => by
        simp only [a.1.pieces_mul b.1, Multiset.mem_bind] at m
        obtain ⟨x, i, y, j, m⟩ := m; exact mul x (a.2.2 x i) y (b.2.2 y j) u m⟩ }
  have mem {ψ} (m : ψ ∈ X) : ψ ∈ 𝒞 := ⟨(irr ψ m).1.isChar, (irr ψ m).2.1, by simpa [(irr ψ m).1.pieces_eq]⟩
  let A : StarSubalgebra ℂ C(G, ℂ) := ⟨(coefs 𝒞 fun _ h => h.1).comap (ContinuousMap.coeFnAlgHom ℂ), star_mem_coefs (𝒞 := 𝒞) (c := fun _ h => h.1) fun f h => by
    rw [← h.1.sum_pieces]; exact Multiset.sum_induction (star · ∈ coefs 𝒞 fun _ h => h.1) _ (fun _ _ a b => by rw [star_add]; exact add_mem a b) (by simp)
      fun u m => ⟨_, mem (irr u (h.2.2 u m)).2.2, self_mem_translates⟩⟩
  have dense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A fun x y ne => by
    obtain ⟨ψ, m, g, n⟩ : ∃ ψ ∈ X, ∃ g, ψ (g * (x⁻¹ * y)) ≠ ψ g := by contrapose! ne; exact inv_mul_eq_one.1 (sep _ ne)
    refine ⟨_, ⟨⟨fun z => ψ (z * (g * x⁻¹)), (irr ψ m).2.1.comp (by fun_prop)⟩, ⟨ψ, mem m, translate_mem ψ trivial⟩, rfl⟩, ?_⟩
    simp only [ContinuousMap.coe_mk, ← (irr ψ m).1.isChar.mem_classes.2 (g * x⁻¹) trivial]; simpa [mul_assoc] using n.symm
  borelize G
  let μ : Measure G := .haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have d : Continuous (dual φ) := c.comp continuous_inv
  by_contra n
  have closed : IsClosed {y : C(G, ℂ) | ∫ g, y g * dual φ g ∂μ = 0} := isClosed_eq (by
    simpa using continuousOn_integral_of_compact_support (μ := μ) (s := .univ) (f := fun (y : C(G, ℂ)) g => y g * dual φ g) isCompact_univ
      (Continuous.continuousOn (by fun_prop)) (by simp)) continuous_const
  suffices sub : (A : Set C(G, ℂ)) ⊆ {y | ∫ g, y g * dual φ g ∂μ = 0} by
    have := closure_minimal sub closed (show star ⟨_, d⟩ ∈ A.topologicalClosure from dense.ge trivial)
    simp only [Set.mem_ofPred_eq, ContinuousMap.star_apply, ContinuousMap.coe_mk, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, integral_complex_ofReal] at this
    exact ((Complex.continuous_normSq.comp d).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := 1) (.of_compactSpace _)
      (fun _ => Complex.normSq_nonneg _) (by simpa [dual] using i.one_ne_zero)).ne' (Complex.ofReal_eq_zero.1 this)
  rintro y ⟨f, h, t⟩
  have ch := h.1.mul i.isChar.dual
  have cont := h.2.1.mul d
  suffices ∀ x ∈ translates ⊤ (f * dual φ), ∫ g, x g ∂μ = 0 from this _ (Products.translates_mul h.1 i.isChar.dual ▸ Submodule.mul_mem_mul t self_mem_translates)
  have int {x} (m : x ∈ translates ⊤ _) : Integrable x μ := (continuous_of_mem_translates m cont).integrable_of_hasCompactSupport (.of_compactSpace x)
  intro x m
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨g, m, rfl⟩ := m
    simp only [← ch.mem_classes.2 g m]
    rw [integral_mul_left_eq_self, integral_char μ ch cont, ← unit_top, Products.mult_mul_dual h.1 i, mult_eq_zero.2 (mt (h.2.2 φ) n), Nat.cast_zero]
  | zero => simp
  | add _ _ a b c d => rw [integral_add' (int a) (int b), c, d, add_zero]
  | smul _ _ _ e => simp [integral_const_mul, e]

namespace Lift
variable [Weights] (𝒢 : Lift G) [𝒢.IsDense] [𝒢.Carries ι]

theorem exists_real (null : 𝒢.null ι = ⊥) (o : IsOpen (H : Set GalQ)) (i : IsIrr (𝒢.pre H) φ) (c : Continuous φ) : ∃ u, IsMotive ι H u ∧ 𝒢.real H u = φ := by
  have := finiteIndex_of_isOpen o
  have ch := i.isChar.induce le_top
  obtain ⟨ψ, m, n⟩ := Multiset.mem_bind.1 (ch.pieces_restrict le_top ▸ i.mem_restrict_induce le_top)
  obtain ⟨u, h, rfl⟩ : ψ ∈ 𝒢.real ⊤ '' {u | IsMotive ι ⊤ u} := by
    refine mem_of_separates (Set.forall_mem_image.2 fun u h => ⟨𝒢.isIrr_real h, 𝒢.continuous_real h, ?_⟩)
      ⟨_, .unit isOpen_univ, (Gives.unit 𝒢 isOpen_univ).real_eq.trans unit_top⟩ ?_ (fun g h => null.le (𝒢.mem_null.2 fun u m => h _ ⟨u, m, rfl⟩)) (isIrr_of_mem m)
      (continuous_of_mem_translates (ch.mem_translates m) ((continuous_finsetSum _ fun g _ => c.comp (by fun_prop)).congr fun _ => induce_apply.symm))
    · obtain ⟨w, -, p⟩ := PureMotives.exists_weight h
      exact ⟨_, isMotive_dual h p, (𝒢.real_dual h (isMotive_dual h p)).trans (𝒢.star_real h).symm⟩
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩ ψ m
      exact (Multiset.mem_map.1 (𝒢.pieces_mul a b ▸ m)).imp fun _ => And.imp_left (a.of_mul b)
  exact (Multiset.mem_map.1 (𝒢.pieces_restrict h o ▸ n)).imp fun _ => And.imp_left (h.of_restrict le_top o)

theorem describes (null : 𝒢.null ι = ⊥) (k : IntermediateField ℚ Qbar) [NumberField k] : ∃ π, 𝒢.Describes k ι @π := by
  choose π m irr _ using fun {S : System k ℓ} (U : Motive S ι) => Carries.out (𝒢 := 𝒢) U
  have val {S} (U : Motive S ι) (g) : (π U g).1.trace = 𝒢.real k.fixingSubgroup U.char g := by rw [(m U).real_eq, char_coe]; rfl
  refine ⟨π, m, irr, fun U U' => ?_, fun ρ i => ?_, fun {S S'} U U' => ?_, fun {S} U => ?_⟩
  · obtain ⟨_, -, p⟩ := PureMotives.exists_weight U.isMotive
    obtain ⟨_, -, p'⟩ := PureMotives.exists_weight U'.isMotive
    rw [U.isTwist_iff, ← (𝒢.gives_real U.isMotive p).eq_iff (𝒢.gives_real U'.isMotive p') U.isMotive U'.isMotive]
    exact ⟨fun e => (m U).real_eq.trans (char_eq (fun _ => (𝒢.isIrr_real U'.isMotive).isChar.eq_zero) fun g => (e g).trans (val U' g)), fun e g => by rw [val, val, e]⟩
  · obtain ⟨u, ⟨f, s, m⟩, e⟩ := 𝒢.exists_real null k.fixingSubgroup_isOpen ⟨_, ρ.toMonoidHom, i, rfl⟩
      (continuous_extend (𝒢.isOpen_pre k.fixingSubgroup_isOpen) (fun _ => char_of_notMem _) (by simp only [char_coe]; exact ρ.continuous.matrix_trace))
    obtain ⟨S, rfl⟩ := s.exists_system rfl
    obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
    exact ⟨S, U, fun g => by rw [val, e, char_coe]; rfl⟩
  · obtain ⟨S'', e⟩ := ((S.isSystem ι).mul (S'.isSystem ι)).exists_system rfl
    obtain ⟨n, v, list⟩ : ∃ n, ∃ v : Fin n → _, pieces k.fixingSubgroup (U.char * U'.char) = Finset.univ.1.map v :=
      ⟨_, (pieces k.fixingSubgroup (U.char * U'.char)).toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩
    choose V eq using fun i => (Links.mem_pieces (S := S'') (ι := ι) (u := v i)).1 (by
      simp only [e, (S.isChar ι).pieces_mul (S'.isChar ι), Multiset.mem_bind]; exact ⟨_, U.char_mem, _, U'.char_mem, by simp [list]⟩)
    refine ⟨S'', n, V, fun σ => ?_, fun g => ?_⟩
    · have := congrFun (U.isMotive.isChar.mul U'.isMotive.isChar).sum_pieces σ
      rw [list, Finset.sum_map_val] at this; simpa [← eq] using this.symm
    · have := congrFun ((𝒢.isIrr_real U.isMotive).isChar.mul (𝒢.isIrr_real U'.isMotive).isChar).sum_pieces g
      rw [𝒢.pieces_mul U.isMotive U'.isMotive, list, Multiset.map_map, Finset.sum_map_val] at this; simpa [val, eq] using this.symm
  · obtain ⟨w, -, p⟩ := PureMotives.exists_weight U.isMotive
    obtain ⟨f, s, m⟩ := isMotive_dual U.isMotive p
    obtain ⟨S, rfl⟩ := s.exists_system rfl
    obtain ⟨V, e⟩ := Links.mem_pieces.1 m
    exact ⟨S, V, w, fun σ => by rw [← char_coe, ← char_coe U.ρ]; exact congrFun e σ,
      fun g => by rw [val, val, e, 𝒢.real_dual U.isMotive (e ▸ V.isMotive)]; rfl⟩

theorem components [T2Space G] (null : 𝒢.null ι = ⊥) : {g | 𝒢.galois g = 1} = connectedComponent 1 := by
  refine subset_antisymm (fun g (e : _ = _) => ?_) fun g m => by
    simpa using (map_continuous 𝒢.galois).image_connectedComponent_subset 1 ⟨g, m, rfl⟩
  rw [connectedComponent_eq_iInter_isClopen, Set.mem_iInter]; intro C
  obtain ⟨⟨⟨O, o⟩, (_ : O.Normal)⟩, sub⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one C.2.1 C.2.2
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  have ch := (isChar_unit (K := ℂ) (H := O)).induce le_top
  rw [induce_unit] at ch
  have same (φ) (m : φ ∈ pieces ⊤ (O.relIndex ⊤ • unit O)) : φ g = φ 1 := by
    have le : O ≤ kernel φ := fun x i => ch.kernel_le_of_mem m fun y => by classical simp [unit_apply, O.mul_mem_cancel_right i]
    have fin : (Set.range φ).Finite := (Set.finite_range fun x : G ⧸ O => φ x.out).subset
      (Set.range_subset_iff.2 fun x => ⟨x, eq_of_mk_eq le (Quotient.out_eq _)⟩)
    obtain ⟨u, ⟨f, ⟨k, _, S, top, rfl⟩, i⟩, eq⟩ := 𝒢.exists_real null (H := ⊤) isOpen_univ (isIrr_of_mem m) (continuous_of_mem_translates (ch.mem_translates m)
      ((continuous_extend o (fun _ => unit_of_notMem) (by simpa using continuous_const)).const_smul _))
    obtain ⟨U, rfl⟩ := Links.mem_pieces.1 (top ▸ i :)
    obtain ⟨π, h, -, N, -, c⟩ := Carries.out (𝒢 := 𝒢) U
    rw [← h.real_eq, top, eq] at c
    exact Set.not_nontrivial_iff.1 (fun n => c.infinite_of_nontrivial n (fin.subset (Set.image_subset_range ..))) ⟨g, by simp [e], rfl⟩ ⟨1, one_mem _, rfl⟩
  have := congrArg Multiset.sum (Multiset.map_congr rfl same)
  simp only [← Pi.multiset_sum_apply, ch.sum_pieces] at this
  exact sub (by_contra fun n : g ∉ O => relIndex_ne_zero O ⊤ (by simpa [n] using this.symm))

variable {𝒢} in
theorem Matches.descend {𝒢' : Lift G'} {q : G →ₜ* G'} (s : Surjective q) (ker : ∀ g, q g = 1 → g ∈ 𝒢.null ι) (galois : ∀ g, 𝒢'.galois (q g) = 𝒢.galois g)
    (frob : ∀ p, 𝒢'.frob p = q (𝒢.frob p)) {U : Motive S ι} {π : 𝒢.above k →ₜ* unitaryGroup (Fin U.d) ℂ} (h : 𝒢.Matches U.ρ π) (i : IsIrreducible (matrices π)) :
    ∃ π' : 𝒢'.above k →ₜ* unitaryGroup (Fin U.d) ℂ, 𝒢'.Matches U.ρ π' ∧ IsIrreducible (matrices π') ∧ ∀ g, char (matrices π') (q g) = char (matrices π) g := by
  have mem (g) : q g ∈ 𝒢'.above k ↔ g ∈ 𝒢.above k := Iff.of_eq (congrArg (· ∈ k.fixingSubgroup) (galois g))
  let r : 𝒢.above k →ₜ* 𝒢'.above k :=
    ⟨(q.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun g => (mem g).2 g.2, (q.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have onto : Surjective r := fun ⟨g, m⟩ => by obtain ⟨g, rfl⟩ := s g; exact ⟨⟨g, (mem g).1 m⟩, rfl⟩
  have : CompactSpace (𝒢.above k) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (𝒢.isOpen_pre k.fixingSubgroup_isOpen)).isCompact
  obtain ⟨π', e⟩ := exists_descend r onto π fun g e => Subtype.ext <| (mem_kernel_char (isSemisimple_of_irreducible i)).1
    (h.real_eq ▸ 𝒢.null_le U.isMotive (ker g (congrArg Subtype.val e)))
  refine ⟨π', h.mono fun p h prime j g c => ?_, (isIrreducible_comp (ρ := matrices π') onto).1 (by simp only [comp_def, matrices_apply, e]; exact i), fun g => ?_⟩
  · obtain ⟨x, c⟩ := s.exists.1 (isConj_iff.1 c)
    replace c : q (x * 𝒢.frob p ^ j * x⁻¹) = g := by simpa [frob] using c
    obtain ⟨y, rfl, conj⟩ : ∃ y, r y = g ∧ IsConj (𝒢.frob p ^ j) y := ⟨⟨_, (mem _).1 (c ▸ g.2)⟩, Subtype.ext c, isConj_iff.2 ⟨x, rfl⟩⟩
    rw [e, h prime j y conj]; exact congrArg (angles <| U.ρ ·) (Subtype.ext (galois y).symm)
  by_cases m : g ∈ 𝒢.above k
  · rw [char_of_mem _ m, char_of_mem _ ((mem g).2 m)]; exact congr($(e ⟨g, m⟩).1.trace)
  · rw [char_of_notMem _ m, char_of_notMem _ (mt (mem g).1 m)]

theorem exists_oneGroup (q : G →ₜ* G') (s : Surjective q) (ker : ∀ g, q g = 1 ↔ g ∈ 𝒢.null ι) : ∃ 𝒢' : Lift G', 𝒢'.IsOneGroup ι ∧
    (∀ g, 𝒢'.galois (q g) = 𝒢.galois g) ∧ (∀ p, 𝒢'.frob p = q (𝒢.frob p)) ∧ ∀ H u, IsMotive ι H u → ∀ g, 𝒢'.real H u (q g) = 𝒢.real H u g := by
  obtain ⟨γ, e⟩ := exists_descend q s 𝒢.galois fun g h => 𝒢.galois_null ((ker g).1 h)
  let 𝒢' : Lift G' := ⟨γ, 𝒢.surjective.forall.2 fun g => ⟨_, e g⟩, q ∘ 𝒢.frob, by simpa only [Function.comp, e] using @𝒢.isFrobenius⟩
  have dense : 𝒢'.IsDense := ⟨fun N => (s.denseRange.dense_image q.continuous (IsDense.out (𝒢 := 𝒢) N)).mono
    (by rintro _ ⟨g, ⟨p, l, prime, c⟩, rfl⟩; exact ⟨p, l, prime, q.toMonoidHom.map_isConj c⟩)⟩
  have : 𝒢'.Carries ι := ⟨fun U => by
    obtain ⟨π, h, i, N, le, c⟩ := Carries.out (𝒢 := 𝒢) U
    obtain ⟨π', h, i, eq⟩ := h.descend (𝒢' := 𝒢') s (ker · |>.1) e (fun _ => rfl) i
    refine ⟨π', h, i, N, le, ?_⟩
    rw [← s.image_preimage (𝒢'.pre N), Set.image_image]; simpa [eq, Set.preimage, 𝒢', e] using c⟩
  have real (H u) (m : IsMotive ι H u) (g) : 𝒢'.real H u (q g) = 𝒢.real H u g := by
    obtain ⟨f, ⟨k, _, S, rfl, rfl⟩, m⟩ := m
    obtain ⟨U, rfl⟩ := Links.mem_pieces.1 m
    obtain ⟨π, h, i, -⟩ := Carries.out (𝒢 := 𝒢) U
    obtain ⟨π', h', -, eq⟩ := h.descend (𝒢' := 𝒢') s (ker · |>.1) e (fun _ => rfl) i
    rw [h.real_eq, h'.real_eq, eq]
  have null : 𝒢'.null ι = ⊥ := (Subgroup.eq_bot_iff_forall _).2 <| s.forall.2 fun g h => (ker g).2 <| 𝒢.mem_null.2 fun u m x => by
    simpa only [← map_mul, real _ u m] using 𝒢'.mem_null.1 h u m (q x)
  have := s.compactSpace q.continuous
  exact ⟨𝒢', ⟨dense.out, 𝒢'.components null, 𝒢'.describes null⟩, e, fun _ => rfl, real⟩

end GaussianFoundations.SlidingFunctions.Consequences.Lift
