import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.RegularSequence
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Families
import Gln.GaussianModel.Ramanujan.Variety.Dimension.SerreLemma
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

noncomputable section
namespace RamanujanBound.Variety.Params
open Hyper TensorProduct CategoryTheory
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {B : X.Params} {y z : X.Point} {ω : X.G}

theorem Transverse.exists_equations (h : B.Transverse y) (le : B.ideal ≤ z.ideal) (hy : z ≤ y) {l} (E : y.Equations z.ideal l) :
    ∃ l, y.Equations z.ideal (B.forms ++ l) := by
  classical
  suffices ∀ t : List B.τ, t.Nodup → ∃ l, y.Equations z.ideal (t.map B.form ++ l) from this _ (Finset.nodup_toList _)
  intro t n
  induction t using List.reverseRecOn with
  | nil => exact ⟨l, E⟩
  | append_singleton t v ih =>
    obtain ⟨l, E⟩ := ih n.of_append_left
    suffices ∃ l, y.Equations z.ideal (t.map B.form ++ B.form v :: l) by simpa
    refine E.next hy (B.ideal_le.1 le v) fun b hb m => hb ?_
    obtain ⟨u, hu, a, ha, e⟩ := Submodule.mem_sup.1 m
    rw [show Ideal.ofList ((t.map B.form).map Form.val) = Submodule.span X.A (B.eqn '' {i | i ∈ t}) by simp [Ideal.ofList, Set.image]] at hu
    obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 hu
    have := h (fun i => (if i = v then b else 0) - c i) (by
      convert Ideal.mul_mono_right hy ha using 1
      · exact sq _
      · simpa [sub_mul, sub_eq_iff_eq_add', Finsupp.linearCombination_apply, Finsupp.sum_fintype] using e.symm) v
    simpa [(Finsupp.mem_supported' _ _).1 hc v (by grind)] using this

theorem exists_special [Infinite k] [X.Integral] (le : B.ideal ≤ z.ideal) (small : 2 * z.dim + Fintype.card B.τ < X.dim)
    (generate : ∀ y, z ≤ y → ∀ a ∈ z.ideal, ∃ b ∉ y.ideal, b * a ∈ Ideal.span (X.deg ω ∩ z.ideal : Set X.A)) :
    ∃ w ∈ X.deg ω, w ∈ z.ideal ∧ ∀ y, z ≤ y → ∀ b ∉ y.ideal, b * w ∉ B.ideal ⊔ y.ideal * z.ideal := by
  obtain ⟨N, π, surj, ker⟩ : ∃ (N : X.Mod) (π : X.O.sub z.ideal ⟶ N), Function.Surjective π ∧ ∀ a, π a = 0 ↔ a.1 ∈ B.ideal :=
    let u := X.O.incl z.ideal ≫ X.O.toQuot B.ideal
    ⟨Mod.image u, ⟨u.hom.rangeRestrict, u.map_mem⟩, u.hom.surjective_rangeRestrict, fun a => Subtype.ext_iff.trans (Submodule.Quotient.mk_eq_zero _)⟩
  have : Module.Finite X.A N := .of_surjective π.hom surj
  obtain ⟨v, hv, H⟩ := N.exists_nowhere_zero (g := ω) le_rfl (isClosed_zeros z.ideal) fun y hy => by
    by_contra! d
    let e := TensorProduct.mk X.A y.ideal.ResidueField N 1
    obtain ⟨f, m, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq y.ideal.ResidueField (e '' N.deg ω)
    replace m i : ∃ a ∈ (X.O.sub z.ideal).deg ω, e (π a) = f i := by
      obtain ⟨v, h, q⟩ := m i
      obtain ⟨a, ha, rfl⟩ := Mod.exists_preimage π h (surj v)
      exact ⟨a, ha, q⟩
    choose a ha q using m
    let P := Submodule.span X.A (.range fun i => π (a i))
    have zero : Submodule.span _ (e '' N.deg ω) ≤ (P.mkQ.baseChange y.ideal.ResidueField).ker :=
      span.ge.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => by
        simp [← q, e, (Submodule.Quotient.mk_eq_zero P).2 (Submodule.subset_span ⟨i, rfl⟩)]
    have out : y ∉ X.supp (N ⧸ P) := fun h => by
      refine not_subsingleton_iff_nontrivial.2 ((Module.mem_support_iff_nontrivial_residueField_tensorProduct y.toSpec).1 h)
        (subsingleton_of_forall_eq 0 fun t => ?_)
      induction t with
      | tmul r v =>
        obtain ⟨c, rfl⟩ := (P.mkQ_surjective.comp surj) v
        obtain ⟨b, n, m⟩ := generate y hy c c.2
        let φ := TensorProduct.mk X.A y.ideal.ResidueField _ 1 ∘ₗ P.mkQ ∘ₗ π.hom
        obtain ⟨_, h, e⟩ := (Ideal.span_le (I := φ.ker.map z.ideal.subtype)).2
          (fun u (h : u ∈ (X.deg ω ∩ z.ideal : Set X.A)) => ⟨⟨u, h.2⟩, zero (Submodule.subset_span ⟨_, π.map_mem (m := ⟨u, h.2⟩) h.1, rfl⟩), rfl⟩) m
        obtain rfl : _ = b • c := Subtype.ext e
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, ← algebraMap_smul y.ideal.ResidueField, smul_eq_zero_iff_right (by simpa)] at h
        rw [tmul_eq_smul_one_tmul]
        exact smul_eq_zero_of_right r h
      | _ => simp_all
    obtain ⟨x, -, l, m, dim⟩ := Point.krull (Sum.elim B.form fun i => ⟨ω, a i, ha i⟩) (generic_le z) (Sum.rec (B.ideal_le.1 le) fun i => (a i).2)
    obtain rfl : x = z := l.antisymm fun c hc => by
      obtain ⟨b, n, h⟩ := notMem_supp_quot.1 out (π ⟨c, hc⟩)
      obtain ⟨r, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h
      have : b * c - ∑ i, r i * a i ∈ B.ideal := by
        simpa using (ker (b • ⟨c, hc⟩ - ∑ i, r i • a i)).1 (by simp only [map_sub, map_sum, map_smul, e, sub_self])
      exact (x.isPrime.mem_or_mem ((Submodule.sub_mem_iff_left _ (sum_mem fun i _ => Ideal.mul_mem_left _ _ (m (.inr i)))).1
        (B.ideal_le.2 (fun v => m (.inl v)) this))).resolve_left fun h => n (hy (l h))
    rw [dim_generic, Fintype.card_sum, Fintype.card_fin] at dim
    grw [d.trans (Point.dim_anti (x := x) hy)] at dim
    omega
  obtain ⟨w, hw, rfl⟩ := Mod.exists_preimage π hv (surj v)
  refine ⟨w, hw, w.2, fun y hy b n m => H y hy ?_⟩
  let φ := TensorProduct.mk X.A y.ideal.ResidueField _ 1 ∘ₗ π.hom
  obtain ⟨_, h, e⟩ := sup_le (c := φ.ker.map z.ideal.subtype) (fun a h => ⟨⟨a, le h⟩, by simp [φ, (ker ⟨a, le h⟩).2 h], rfl⟩)
    (Ideal.mul_le.2 fun r hr a h => ⟨r • ⟨a, h⟩, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_smul, ← algebraMap_smul y.ideal.ResidueField, Ideal.algebraMap_residueField_eq_zero.2 hr, zero_smul],
      rfl⟩) m
  obtain rfl : _ = b • w := Subtype.ext e
  rwa [SetLike.mem_coe, LinearMap.mem_ker, map_smul, ← algebraMap_smul y.ideal.ResidueField, smul_eq_zero_iff_right (by simpa)] at h

omit [X.Projective] in
theorem Regular.snoc (h : B.Regular) [(X.cut B.ideal).Integral] {w : X.A} (n : ∀ b ∉ z.ideal, b * w ∉ B.ideal) :
    X.RegularSeq X.A (B.forms.map Form.val ++ [w]) := by
  have key (x : X.Point) {a} (h : (X.cutMap B.ideal).ring a ∈ (X.cut B.ideal).generic.ideal) : ∃ b ∉ x.ideal, b * a ∈ B.ideal := by
    obtain ⟨s, m, n⟩ := x.exists_form
    obtain ⟨i, e⟩ := (generic_ideal _).le h _ (Ideal.mem_map_of_mem _ m)
    exact ⟨s.val ^ i, mt (x.isPrime.mem_of_pow_mem i) n, Ideal.Quotient.eq_zero_iff_mem.1 e⟩
  rw [Regular, regularSeq_iff_seqAt] at h
  refine regularSeq_iff_seqAt.2 fun x hx => seqAt_snoc.2 ⟨h x (zeros_anti (by simp) hx), fun m e => ?_⟩
  rw [ofList_forms] at e ⊢
  exact key x (((Point.isPrime _).mem_or_mem_of_mul_eq_zero (x := (X.cutMap B.ideal).ring w) (Ideal.Quotient.eq_zero_iff_mem.2 e)).resolve_left
    fun h => let ⟨b, a, c⟩ := key z h; n b a c)

end RamanujanBound.Variety.Params
