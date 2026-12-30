import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.RegularSequence
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Universal
import Gln.GaussianModel.Ramanujan.Variety.Dimension.RegularSequences
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

noncomputable section
namespace RamanujanBound.Variety.System
open Hyper RingTheory.Sequence
variable {k : Type} [CommRing k] {X : Variety k} {σ : Type} [Fintype σ]

theorem mem_pt_hyper (S : X.System σ) {y : S.hyper.Point} {a : X.A} : a ∈ (S.hyperMap.pt y).ideal ↔ S.hyperMap.ring a ∈ y.ideal :=
  ⟨(core_le (X := X) ·), fun h => X.O.mem_of_proj_mem fun g => (S.hyperMap.mem_pt (X.O.proj_mem g a)).2 <|
    X.O.proj_comm S.hyper.O S.hyperMap.ring (e := S.hyperMap.deg) (fun _ _ => congrArg Prod.fst) (fun _ _ => S.hyperMap.map_mem) g a ▸
      S.hyper.O.proj_mem_of_mem h _⟩

variable (S : X.System (Option σ)) (B : X.Params) {z : X.Point} {y : S.hyper.Point}

abbrev params : S.hyper.Params := (B.comap S.hyperMap).sum (.single S.dual)

theorem exists_sub_mem {g} {a : S.hyper.A} (h : a ∈ S.hyper.deg g) :
    ∃ (n : ℕ) (b : X.A), a - S.hyperMap.ring b * S.dual.val none ^ n ∈ (Params.single S.dual).ideal := by
  let q := Ideal.Quotient.mk (Params.single S.dual).ideal
  let t : MvPolynomial (Option σ) k →ₐ[k] S.hyper.A := ((X.snd (space k _)).comp (cutMap _ _)).alg
  have key (p : MvPolynomial (Option σ) k) (n : ℤ) (h : p.IsWeightedHomogeneous (fun _ => 1) n) :
      ∃ c : k, q (t p) = q (algebraMap k _ c * S.dual.val none ^ n.toNat) := by
    induction h using MvPolynomial.IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨0, by simp only [map_zero, zero_mul]⟩
    | add _ _ _ _ a b => exact let ⟨c, a⟩ := a; let ⟨d, b⟩ := b; ⟨c + d, by simp only [map_add, add_mul, a, b]⟩
    | monomial d c e =>
      by_cases! z : ∀ i, d (some i) = 0
      · obtain ⟨m, rfl⟩ : ∃ m, d = .single none m := ⟨d none, by ext (_ | i) <;> simp [z]⟩
        obtain rfl : m = n := by simpa [Finsupp.weight_single] using e
        exact ⟨c, by rw [← MvPolynomial.C_mul_X_pow_eq_monomial, map_mul t, map_pow t, MvPolynomial.algHom_C]; rfl⟩
      obtain ⟨i, z⟩ := z
      refine ⟨0, ?_⟩
      rw [map_zero, zero_mul, map_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_of_dvd _ (map_dvd t (MvPolynomial.X_dvd_monomial.2 (.inr z))) ((Params.single S.dual).ideal_le.1 le_rfl i)
  obtain ⟨a, h, rfl⟩ := h
  let φ : X.A →ₗ[k] S.hyper.A := .mulRight k (S.dual.val none ^ Int.toNat g.2) ∘ₗ S.hyperMap.alg.toLinearMap
  let ψ := (Ideal.Quotient.mkₐ k (Params.single S.dual).ideal).toLinearMap
  obtain ⟨b, e⟩ := (Submodule.map₂_le (r := (ψ ∘ₗ φ).range.comap (ψ ∘ₗ (cutMap _ (.span {S.universal.val})).alg.toLinearMap))).2 (fun b _ p h => by
    obtain ⟨c, e⟩ := key p _ h
    refine ⟨c • b, Eq.trans (b := q (S.hyperMap.alg b * t p)) ?_ (congrArg (fun a => q ((cutMap _ _).ring a))
      ((Algebra.TensorProduct.tmul_mul_tmul (R := k) b 1 1 p).trans (by rw [mul_one, one_mul]; rfl)))⟩
    show q (S.hyperMap.alg (c • b) * S.dual.val none ^ Int.toNat g.2) = q _
    rw [map_mul q _ (t p), e, ← map_mul, map_smul, Algebra.smul_def, mul_assoc, mul_left_comm]) h
  exact ⟨_, b, Ideal.Quotient.eq.1 e.symm⟩

theorem exists_lift (h : S.val none ∈ z.ideal) : ∃ i : Map (X.cut z.ideal) S.hyper, i.Linear ∧ S.hyperMap.comp i = X.cutMap _ ∧
    (i.pt (generic _)).ideal = z.ideal.map S.hyperMap.ring ⊔ (Params.single S.dual).ideal := by
  obtain ⟨i, l, e, one, zero⟩ : ∃ i : Map (X.cut z.ideal) S.hyper, i.Linear ∧ S.hyperMap.comp i = X.cutMap _ ∧ i.ring (S.dual.val none) = 1 ∧
      ∀ j, i.ring (S.dual.val (some j)) = 0 := by
    let T : (X.cut z.ideal).System (Option σ) := ⟨0, fun j => j.elim 1 0, Option.rec (one_mem _) fun _ => zero_mem _,
      fun a _ => Ideal.le_radical (Ideal.mem_of_dvd _ (one_dvd a) (Ideal.subset_span ⟨none, rfl⟩))⟩
    let f := (X.cutMap z.ideal).pair T.map
    have a b : f.ring ((X.fst _).ring b) = (X.cutMap z.ideal).ring b := Algebra.TensorProduct.productMap_left_apply (X.cutMap _).alg T.map.alg b
    have b j : f.ring ((X.snd (space k _)).ring (.X j)) = T.val j :=
      (Algebra.TensorProduct.productMap_right_apply (X.cutMap _).alg T.map.alg _).trans (MvPolynomial.aeval_X T.val j)
    have : f.ring S.universal.val = 0 := by
      simp only [universal_eq, map_sum, map_mul, a, b]
      exact Fintype.sum_eq_zero _ (Option.rec (mul_eq_zero_of_left (Ideal.Quotient.eq_zero_iff_mem.2 h) _) fun _ => mul_zero _)
    exact ⟨f.toCut _ ((Ideal.span_singleton_le_iff_mem (RingHom.ker f.ring)).2 this), ⟨Map.Linear.commutes (f := f)⟩,
      Map.ext (RingHom.ext a) (AddMonoidHom.ext fun g => (congrArg (g + ·) (zero_zsmul (0 : X.G))).trans (add_zero g)), b none, fun j => b j⟩
  have pt : S.hyperMap.pt (i.pt (generic _)) = z := by rw [← Map.pt_comp, e, pt_generic_cut]
  have le : (Params.single S.dual).ideal ≤ (i.pt (generic _)).ideal :=
    (Params.single S.dual).ideal_le.2 fun j => (i.mem_pt (S.dual.mem _)).2 (zero j ▸ zero_mem _)
  refine ⟨i, l, e, le_antisymm (le_of_forms fun s m => ?_) (sup_le (S.hyperMap.le_pt.1 pt.ge) le)⟩
  obtain ⟨n, b, d⟩ := S.exists_sub_mem s.mem
  refine (Submodule.sub_mem_iff_left _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (pt.le (S.mem_pt_hyper.2 ?_)))))).1
    (Ideal.mem_sup_right d)
  exact ((Point.isPrime _).mem_or_mem ((Submodule.sub_mem_iff_right _ m).1 (le d))).resolve_right fun m =>
    Ideal.one_notMem _ (one ▸ (i.mem_pt (S.dual.mem _)).1 ((Point.isPrime _).mem_of_pow_mem n m))

theorem lead_notMem (h : (Params.single S.dual).ideal ≤ y.ideal) : S.dual.val none ∉ y.ideal := fun m =>
  let ⟨v, _, n⟩ := (Params.single S.dual).free y () m
  n ((Params.ideal_le _).1 h v)

theorem special_mem (h : (Params.single S.dual).ideal ≤ y.ideal) : S.val none ∈ (S.hyperMap.pt y).ideal := by
  refine S.mem_pt_hyper.2 ((y.isPrime.mem_or_mem ?_).resolve_right (S.lead_notMem h))
  rw [eq_neg_of_add_eq_zero_left ((Fintype.sum_option _).symm.trans S.sum_dual)]
  exact neg_mem (sum_mem fun i _ => Ideal.mul_mem_left _ _ ((Params.ideal_le _).1 h i))

variable [X.Projective]

theorem isWeaklyRegular_hyper (le : (Params.single S.dual).ideal ≤ y.ideal) {l : List X.Form} (m : ∀ s ∈ l, s.val ∈ (S.hyperMap.pt y).ideal)
    (h : IsWeaklyRegular (S.hyperMap.pt y).Ring (l.map Form.val ++ [S.val none])) :
    IsWeaklyRegular y.Ring (((Params.single S.dual).forms ++ l.map S.hyperMap.form).map Form.val) := by
  let q := y.ideal.comap S.toHyper
  let t := (Finset.univ : Finset σ).toList.map some
  have a : SeqAt q.primeCompl (MvPolynomial (Option σ) X.A) ⊥ (t.map .X ++ (l.map Form.val).map MvPolynomial.C ++ [.C (S.val none)]) := by
    rw [List.append_assoc, seqAt_append, ofList_X]
    exact ⟨seqAt_X ((Finset.nodup_toList _).map (Option.some_injective _)), by
      simpa only [Ideal.map_bot, sup_bot_eq, bot_sup_eq, List.map_append, List.map_singleton] using seqAt_C (T := (S.hyperMap.pt y).ideal.primeCompl) (U := q.primeCompl) {i | i ∈ t}
        (fun b n z => n (S.mem_pt_hyper.2 (S.toHyper_C b ▸ z))) ((regular_iff _).1 h)⟩
  replace a := seqAt_exchange (a' := linear S.val) (b := 1) (c := .X none) a (fun z => S.lead_notMem le (S.toHyper_X _ ▸ z)) <| by
    rw [one_mul, linear, Fintype.sum_option, mul_comm, add_sub_cancel_left]
    exact sum_mem fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp [t]))
  have zero := S.toHyper_eq_zero.2 dvd_rfl
  replace a := (regular_iff q).1 <| regular_perm ((regular_iff q).2 a) (List.perm_append_singleton ..) <| by
    simp only [t, q, List.forall_mem_append, List.forall_mem_map, List.forall_mem_singleton, Ideal.mem_comap, zero, toHyper_X, toHyper_C]
    exact ⟨⟨fun i _ => (Params.ideal_le _).1 le i, fun s h => S.mem_pt_hyper.1 (m s h)⟩, zero_mem _⟩
  replace a := seqAt_map (U := y.ideal.primeCompl) S.toHyper_surjective
    (fun _ z => Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (S.toHyper_eq_zero.1 z))) (fun _ => id) a.2
  simpa only [regular_iff, t, bot_sup_eq, Ideal.map_span, Set.image_singleton, zero, Ideal.span_singleton_zero, List.map_append, List.map_map,
    Params.forms, Function.comp_def, toHyper_X, toHyper_C, Params.form_val, Map.form_val] using a

variable {B}

theorem regular_params (h : X.RegularSeq X.A (B.forms.map Form.val ++ [S.val none])) : (S.params B).Regular := by
  have := Projective.noetherian X
  refine RegularSeq.perm (fun y hy => ?_) (((Params.forms_sum ..).trans List.perm_append_comm).symm.map _)
  rw [mem_zeros, List.map_append, Ideal.ofList_append, Params.ofList_forms, Params.ofList_forms, sup_le_iff, B.ideal_comap, ← Map.le_pt] at hy
  rw [y.isWeaklyRegular_iff_seqAt, ← regular_iff, B.forms_comap]
  refine S.isWeaklyRegular_hyper hy.1 (List.forall_mem_map.2 fun v _ => B.ideal_le.1 hy.2 v) ((regular_iff _).2 (regularSeq_iff_seqAt.1 h _ ?_))
  rw [mem_zeros, Ideal.ofList_append, B.ofList_forms, Ideal.ofList_singleton]
  exact sup_le hy.2 ((Ideal.span_singleton_le_iff_mem _).2 (S.special_mem hy.1))

theorem equations_params {J : Ideal X.A} [X.Homog J] (le : J.map S.hyperMap.ring ⊔ (Params.single S.dual).ideal ≤ y.ideal) {l}
    (h : (S.hyperMap.pt y).Equations J (B.forms ++ S.form none :: l)) :
    y.Equations (J.map S.hyperMap.ring ⊔ (Params.single S.dual).ideal) ((S.params B).forms ++ l.map S.hyperMap.form) := by
  have := Projective.noetherian X
  obtain ⟨a, b⟩ := sup_le_iff.1 le
  rw [← Map.le_pt] at a
  replace h := h.reorder a (List.perm_middle.trans (List.perm_append_singleton ..).symm)
  refine .reorder (l := (Params.single S.dual).forms ++ (B.forms ++ l).map S.hyperMap.form) ?_ le <| by
    rw [List.map_append, ← List.append_assoc, ← B.forms_comap]
    exact (((Params.forms_sum ..).trans List.perm_append_comm).symm).append_right _
  generalize B.forms ++ l = l at h
  have mem s (m : s ∈ l) := h.mem s (by simp [m])
  refine ⟨?_, S.isWeaklyRegular_hyper b (fun s m => a (mem s m)) (by simpa using h.regular), ?_⟩
  · simp only [Params.forms, List.forall_mem_append, List.forall_mem_map]
    exact ⟨fun v _ => Ideal.mem_sup_right ((Params.single S.dual).ideal_le.1 le_rfl v), fun s m => Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (mem s m))⟩
  rw [List.map_append, Ideal.ofList_append, Params.ofList_forms]
  set I := (Params.single S.dual).ideal ⊔ Ideal.ofList ((l.map S.hyperMap.form).map Form.val)
  let K := (I.map (algebraMap _ y.Ring)).comap (algebraMap S.hyper.A y.Ring)
  have cancel {u v} (n : u ∉ y.ideal) (m : u * v ∈ K) : v ∈ K :=
    (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units y.Ring (⟨u, n⟩ : y.ideal.primeCompl))).1 (map_mul (algebraMap _ y.Ring) u v ▸ Ideal.mem_comap.1 m)
  obtain ⟨c, d⟩ := sup_le_iff.1 (Ideal.le_comap_map : I ≤ K)
  suffices _ ≤ K from fun v m => (IsLocalization.algebraMap_mem_map_algebraMap_iff y.ideal.primeCompl y.Ring I v).1 (this m)
  refine sup_le (Ideal.map_le_iff_le_comap.2 fun v m => ?_) c
  obtain ⟨u, n, m⟩ := h.span v m
  refine cancel (mt S.mem_pt_hyper.2 n) (map_mul S.hyperMap.ring u v ▸ (?_ : _ ≤ K.comap S.hyperMap.ring) m)
  refine Ideal.span_le.2 (List.forall_mem_map.2 (List.forall_mem_append.2 ⟨fun s m => d (Ideal.subset_span ?_),
    List.forall_mem_singleton.2 (cancel (S.lead_notMem b) ?_)⟩))
  · exact List.mem_map_of_mem (f := Form.val) (List.mem_map_of_mem (f := S.hyperMap.form) m)
  rw [mul_comm, form_val, eq_neg_of_add_eq_zero_left ((Fintype.sum_option _).symm.trans S.sum_dual)]
  exact neg_mem (sum_mem fun i _ => Ideal.mul_mem_left _ _ ((Params.ideal_le _).1 c i))

end RamanujanBound.Variety.System
