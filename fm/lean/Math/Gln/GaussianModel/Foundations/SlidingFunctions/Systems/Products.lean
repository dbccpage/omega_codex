import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Characters
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Chevalley.Main

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix Module MonoidAlgebra
open scoped Classical Kronecker
variable {G K : Type} [Group G] [Field K] [CharZero K] {H H' : Subgroup G} {d r : ℕ}

def tensor (ρ : H →* Matrix (Fin d) (Fin d) K) (π : H →* Matrix (Fin r) (Fin r) K) : H →* Matrix (Fin d × Fin r) (Fin d × Fin r) K where
  toFun g := ρ g ⊗ₖ π g
  map_one' := by simp
  map_mul' := by simp [mul_kronecker_mul]

theorem Tight.tensor {ρ : H →* Matrix (Fin d) (Fin d) K} {π : H →* Matrix (Fin r) (Fin r) K} (h : Tight ρ) (k : Tight π) (ι : K →+* ℂ) :
    Tight (tensor ρ π) := by
  rw [← tight_map _ ι, ← isSemisimple_iff] at h k
  rw [← tight_map _ ι, ← tight_resize _ finProdFinEquiv, ← isSemisimple_iff]
  refine Chevalley.semisimple _ fun i j => ?_
  convert Subalgebra.mul_mem _ (Algebra.subset_adjoin ?_ : (fun g => ι (ρ g i.divNat j.divNat)) ∈ _)
    (Algebra.subset_adjoin ?_ : (fun g => ι (π g i.modNat j.modNat)) ∈ _)
  exacts [map_mul ι .., ⟨_, _, _, _, h, rfl⟩, ⟨_, _, _, _, k, rfl⟩]

theorem Tight.normal {ρ : H' →* Matrix (Fin d) (Fin d) K} (h : Tight ρ) [H.FiniteIndex] [n : H.Normal] (l : H ≤ H') :
    Tight (ρ.comp (Subgroup.inclusion l)) := fun a z => by
  set π := ρ.comp (Subgroup.inclusion l)
  have e : alg π = (alg ρ).comp (mapDomainAlgHom K K (Subgroup.inclusion l)) := (lift K _ H).symm.injective (by ext; simp [π])
  have c (g : H') b : ∃ b', alg π b * ρ g = ρ g * alg π b' := by
    induction b using induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add _ _ h k => obtain ⟨x, h⟩ := h; obtain ⟨y, k⟩ := k; exact ⟨x + y, by simp [add_mul, mul_add, h, k]⟩
    | single s c =>
      refine ⟨.single ⟨_, n.conj_mem' _ s.2 g⟩ c, ?_⟩
      simp only [alg_single, π, MonoidHom.comp_apply, smul_mul_assoc, mul_smul_comm, ← map_mul]
      congr 2; ext; simp [mul_assoc]
  have p g (j : ℕ) : ∃ b, (ρ g * alg π a) ^ j = ρ (g ^ j) * alg π b := by
    induction j with
    | zero => exact ⟨1, by simp⟩
    | succ j ih =>
      obtain ⟨b, ih⟩ := ih; obtain ⟨b', k⟩ := c g b
      exact ⟨b' * a, by rw [pow_succ, ih, mul_assoc, ← mul_assoc _ (ρ g), k]; simp [pow_succ, mul_assoc]⟩
  rw [e]
  refine h _ (entry_eq _ (by simp) fun g => ?_)
  obtain ⟨j, i⟩ := Nat.exists_eq_add_one_of_ne_zero H.index_ne_zero_of_finite
  obtain ⟨b, p⟩ := p g j; obtain ⟨b', k⟩ := c g b
  obtain ⟨t, z⟩ := entry_alg_eq_zero.1 z (.single ⟨_, H.pow_index_mem g⟩ 1 * b')
  suffices IsNilpotent (ρ g * alg π a) by simpa [e] using (isNilpotent_trace_of_isNilpotent this).eq_zero
  refine ⟨(j + 1) * t, Eq.trans ?_ z⟩
  rw [pow_mul, pow_succ, p, mul_assoc, ← mul_assoc _ (ρ g), k]
  simp only [map_pow, map_mul, alg_single, one_smul]
  rw [show π _ = ρ (g ^ H.index) from rfl, i]; simp [pow_succ, mul_assoc]

theorem semisimple_of_restrict {ρ : H' →* Matrix (Fin d) (Fin d) K} [H.FiniteIndex] (l : H ≤ H') (h : IsSemisimple (ρ.comp (Subgroup.inclusion l))) :
    IsSemisimple ρ := fun V s => by
  obtain ⟨W, t, c⟩ := h V fun _ => s _
  obtain ⟨P, a, b, z⟩ := exists_projection c
  have k (g : H') (m : g.1 ∈ H) : ρ g * P = P * ρ g := ext_iff_mulVec.2 fun x => by
    obtain ⟨x, y, i, j, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 c.2 x
    simp only [← mulVec_mulVec, mulVec_add, b x i, z y j, b _ (s g x i), z (ρ g *ᵥ y) (t ⟨g, m⟩ y j), mulVec_zero, add_zero]
  let I := H' ⧸ H.subgroupOf H'
  let _ := Fintype.ofFinite I
  let F : I → Matrix _ _ K := Quotient.lift (fun g => ρ g * P * ρ g⁻¹) fun g g' m => by
    obtain ⟨u, rfl⟩ := mul_left_surjective g g'
    dsimp only
    rw [map_mul ρ g u, mul_assoc (ρ g) (ρ u), k u (by simpa using! QuotientGroup.leftRel_apply.1 m)]
    simp [mul_assoc, ← map_mul]
  have e g : (∑ i, F i) * ρ g = ρ g * ∑ i, F i := by
    rw [Finset.sum_mul, Finset.mul_sum, ← (MulAction.bijective g).sum_comp]
    exact Fintype.sum_congr _ _ (Quotient.ind fun u => by change ρ (g * u) * P * ρ (g * u)⁻¹ * _ = ρ g * (ρ u * P * ρ u⁻¹); rw [mul_assoc, ← map_mul]; simp [mul_assoc])
  have m x : (∑ i, F i) *ᵥ x ∈ V := by
    rw [sum_mulVec]; exact sum_mem (Quotient.ind fun g _ => by simpa [F, mul_assoc] using s g _ (a (ρ g⁻¹ *ᵥ x)))
  have o x (i : x ∈ V) : (∑ i, F i) *ᵥ x = (Fintype.card I : K) • x := by
    rw [sum_mulVec, Nat.cast_smul_eq_nsmul]
    refine Finset.sum_eq_card_nsmul (Quotient.ind fun g _ => ?_)
    change (ρ g * P * ρ g⁻¹) *ᵥ x = x
    rw [← mulVec_mulVec, ← mulVec_mulVec, b _ (s _ x i)]; simp [← map_mul]
  refine ⟨(∑ i, F i).toLin'.ker, fun g x (i : _ *ᵥ x = 0) => ?_, Submodule.disjoint_def.2 fun x i (j : _ *ᵥ x = 0) => by simpa [o x i] using j,
    Submodule.codisjoint_iff_exists_add_eq.2 fun x => ⟨_, _, V.smul_mem (Fintype.card I : K)⁻¹ (m x), ?_, add_sub_cancel ..⟩⟩ <;>
    rw [LinearMap.mem_ker, toLin'_apply]
  · rw [mulVec_mulVec, e, ← mulVec_mulVec, i, mulVec_zero]
  · rw [mulVec_sub, mulVec_smul, o _ (m x)]; simp

theorem semisimple_restrict {ρ : H' →* Matrix (Fin d) (Fin d) K} [H.FiniteIndex] (l : H ≤ H') (h : IsSemisimple ρ) :
    IsSemisimple (ρ.comp (Subgroup.inclusion l)) :=
  semisimple_of_restrict H.normalCore_le (isSemisimple_iff.2 ((isSemisimple_iff.1 h).normal (H.normalCore_le.trans l)))

variable {f f' u v x : G → ℂ}

theorem Proof.translates_mul (h : IsChar H f) (k : IsChar H f') : translates H (f * f') = translates H f * translates H f' := by
  refine le_antisymm (translates_le.2 fun g m => Submodule.mul_mem_mul (translate_mem f m) (translate_mem f' m)) (Submodule.mul_le.2 fun x i y j => ?_)
  obtain ⟨_, ρ, s, rfl⟩ := h.exists_tight; obtain ⟨_, π, t, rfl⟩ := k.exists_tight
  obtain ⟨a, rfl⟩ := mem_translates.1 i; obtain ⟨b, rfl⟩ := mem_translates.1 j
  have e A B : entry (tensor ρ π) (A ⊗ₖ B) = entry ρ A * entry π B :=
    entry_eq _ (by simp +contextual [entry_of_notMem]) (by simp [tensor, ← mul_kronecker_mul, trace_kronecker])
  rw [shift_char, shift_char, ← entry_one, ← entry_one, ← e, ← e, one_kronecker_one, entry_one]
  exact tight_iff.1 (s.tensor t (.id ℂ)) _

def IsMean (H : Subgroup G) (μ : (G → ℂ) →ₗ[ℂ] ℂ) : Prop := ∀ f, IsChar H f → ∀ x ∈ translates H f, ∀ g ∈ H, μ (fun σ => x (σ * g)) = μ x

theorem exists_mean (H : Subgroup G) : ∃ μ, IsMean H μ ∧ μ (unit H) ≠ 0 := by
  let V (f : {f : G → ℂ // IsChar H f}) := Submodule.span ℂ {y | ∃ x ∈ translates H f.1, ∃ g ∈ H, (fun σ => x (σ * g)) - x = y}
  have : Nonempty {f : G → ℂ // IsChar H f} := ⟨0, .zero⟩
  have mono f f' (l : pieces H f.1 ≤ pieces H f'.1) : V f ≤ V f' := Submodule.span_mono fun y ⟨x, m, e⟩ => ⟨x, by
    rw [Proof.translates_eq f.2 le_rfl] at m; rw [Proof.translates_eq f'.2 le_rfl]; exact biSup_mono (f := translates H) (fun _ => Multiset.mem_of_le l) m, e⟩
  obtain ⟨μ, n, z⟩ := Submodule.exists_le_ker_of_notMem (p := ⨆ f, V f) (v := unit H) fun m => by
    obtain ⟨⟨f, h⟩, m⟩ := (Submodule.mem_iSup_of_directed V fun f f' => ⟨⟨_, f.2.add f'.2⟩, mono _ _ (by simp [f.2.pieces_add f'.2]),
      mono _ _ (by simp [f.2.pieces_add f'.2])⟩).1 m
    obtain ⟨a, o, z⟩ := (isIrr_unit (H := H)).exists_shift (pieces H f)
    refine isIrr_unit.ne_zero (o.symm.trans ((Submodule.span_le (p := (shift a).ker)).2 ?_ m))
    rintro _ ⟨x, m, g, i, rfl⟩
    rw [Proof.translates_eq h le_rfl] at m
    refine iSup₂_le (a := (shift a ∘ₗ (.funLeft ℂ ℂ (· * g) - .id)).ker) (fun u m => translates_le.2 fun g' j => ?_) m
    change shift a ((fun σ => u (σ * g * g')) - fun σ => u (σ * g')) = 0
    obtain rfl | ne := eq_or_ne u (unit H)
    · simp [unit_apply, H.mul_mem_cancel_right, i, j]
    exact (isIrr_of_mem m).isChar.shift_eq_zero (z u m (isIrr_of_mem m) ne) (sub_mem (translate_mem_of_mem (translate_mem u j) i) (translate_mem u j))
  exact ⟨μ, fun f h x m g i => sub_eq_zero.1 ((map_sub ..).symm.trans (z (le_iSup V ⟨f, h⟩ (Submodule.subset_span ⟨x, m, g, i, rfl⟩)))), n⟩

namespace IsMean
variable {μ : (G → ℂ) →ₗ[ℂ] ℂ}

theorem shift_mul_dual (M : IsMean H μ) (ρ : H →* Matrix (Fin d) (Fin d) ℂ) (π : H →* Matrix (Fin r) (Fin r) ℂ) (a b c : ℂ[H]) :
    μ (shift (a * b) (char ρ) * dual (shift c (char π))) = μ (shift b (char ρ) * dual (shift (c * a) (char π))) := by
  have add (x y : G → ℂ) : dual (x + y) = dual x + dual y := rfl
  have zero : dual (0 : G → ℂ) = 0 := rfl
  induction a using induction_linear with
  | zero => simp [zero]
  | add _ _ h k => simp only [add_mul, mul_add, map_add, LinearMap.add_apply, add, h, k]
  | single g s =>
  induction c using induction_linear with
  | zero => simp [zero]
  | add _ _ h k => simp only [add_mul, mul_add, map_add, LinearMap.add_apply, add, h, k]
  | single g' t =>
  have k := (isChar_char π).mem_classes.2
  have := M _ ((isChar_char ρ).mul (isChar_char π).dual) _ (Submodule.smul_mem _ (s * t) ((Proof.translates_mul (isChar_char ρ) (isChar_char π).dual).ge
    (Submodule.mul_mem_mul (mem_translates.2 ⟨b, rfl⟩) (translate_mem _ (g' * g)⁻¹.2)))) g g.2
  convert this using 2 <;> ext σ
  · rw [map_mul]; simp [dual, ← k _ g'.2, mul_assoc]; left; ring
  · simp [dual, ← k _ (mul_mem g'.2 g.2)]; ring

theorem schur (M : IsMean H μ) (h : IsIrr H u) (k : IsIrr H v) : μ (u * dual v) = if v = u then μ (unit H) else 0 := by
  obtain ⟨d, ρ, i, rfl⟩ := h
  split_ifs with e
  · choose a o using alg_surjective i
    have s j := M.shift_mul_dual ρ ρ (a (.single ⟨0, i.1⟩ j 1)) 1 (a (.single j ⟨0, i.1⟩ 1))
    simp only [shift_char] at s
    simp only [map_mul, map_one, mul_one, o, Matrix.single_mul_single_same, entry_one] at s
    have := Fintype.sum_congr _ _ s
    rw [← map_sum, ← map_sum] at this
    convert this.symm using 2 <;> ext σ
    · rw [← Finset.mul_sum, e]
      simp only [Pi.mul_apply, Finset.sum_apply, dual]
      rw [← Finset.sum_apply, ← map_sum, sum_single_one, entry_one]
    by_cases m : σ ∈ H
    · lift σ to H using m
      have := congrFun₂ (map_mul ρ σ⁻¹ σ) ⟨0, i.1⟩ ⟨0, i.1⟩
      simp only [Finset.sum_apply, Pi.mul_apply, dual, ← H.coe_inv, entry_coe]
      simpa [Matrix.mul_apply, trace_mul_single, mul_comm] using this
    · simp [m, entry_of_notMem]
  · obtain ⟨_, π, j, rfl⟩ := k
    obtain ⟨a, o, z⟩ := exists_alg_eq_one i j e
    simpa [shift_char, o, z, show dual (0 : G → ℂ) = 0 from rfl] using M.shift_mul_dual ρ π a 1 1

theorem mul_dual (M : IsMean H μ) (h : IsChar H f) (k : IsIrr H v) : μ (f * dual v) = mult H f v * μ (unit H) := by
  rw [h.map_eq (fun f => μ (f * dual v)) (by simp [add_mul]),
    Multiset.sum_map_eq_nsmul_single v fun u n m => by simp [M.schur (isIrr_of_mem m) k, n.symm]]
  simp [M.schur k k, mult]

theorem apply (M : IsMean H μ) (h : IsChar H f) : μ f = mult H f (unit H) * μ (unit H) := by
  simpa [mul_comm f, h.unit_mul] using M.mul_dual h isIrr_unit

theorem map_conjugate (M : IsMean H μ) (h : IsChar H f) (m : x ∈ translates H f) {g} (i : g ∈ H) : μ (conjugate g x) = μ x := by
  refine (translates_le (V := (μ ∘ₗ .funLeft ℂ ℂ (g⁻¹ * · * g)).eqLocus μ)).2 (fun a j => ?_) m
  refine Eq.trans (congrArg μ ?_) ((M f h f self_mem_translates _ (mul_mem (mul_mem i j) (inv_mem i))).trans (M f h f self_mem_translates a j).symm)
  ext; simp [mul_assoc, h.mem_classes.2 _ (inv_mem i)]

end IsMean

theorem sum_unit [H.FiniteIndex] (l : H ≤ H') : ∑ g ∈ reps H H', (fun σ => unit H (σ * g)) = (unit H' : G → ℂ) := by
  ext σ
  rw [Finset.sum_apply]
  by_cases m : σ ∈ H'
  · obtain ⟨g, ⟨a, b⟩, u⟩ := existsUnique_reps (relIndex_ne_zero H H') (inv_mem m)
    rw [Finset.sum_eq_single_of_mem g a fun g' i n => unit_of_notMem fun k => n (u _ ⟨i, by simpa using inv_mem k⟩), unit_of_mem m,
      unit_of_mem (by simpa using inv_mem b)]
  · rw [unit_of_notMem m]
    exact Finset.sum_eq_zero fun g i => unit_of_notMem fun k => m ((H'.mul_mem_cancel_right (mem_of_mem_reps i)).1 (l k))

theorem IsChar.exists_above [H.FiniteIndex] (h : IsChar H f) (l : H ≤ H') : ∃ F, IsChar H' F ∧ f ∈ translates H' F := by
  let N := H.normalCore
  have c := (isChar_unit (K := ℂ)).induce H.normalCore_le
  rw [induce_unit] at c
  have k := (h.restrict H.normalCore_le).nsmul (N.relIndex H)
  have j g := k.conjugate (H' := N) (g := g) fun σ => by simp [N, H.normalCore_normal.mem_comm_iff (b := g)]
  refine ⟨_, k.induce (H.normalCore_le.trans l), translates_le_of_mem (x := N.relIndex H • (unit N * f)) ?_ (translates_mono l ?_)⟩
  · obtain ⟨g, ⟨a, b⟩, -⟩ := existsUnique_reps (relIndex_ne_zero N H') H'.one_mem
    refine (Proof.translates_eq k (H.normalCore_le.trans l)).trans_le (iSup₂_le fun u m => translates_le_of_mem
      ((Proof.mem_pieces_iff (.sum fun g _ => j g) (H.normalCore_le.trans l)).1 ?_).2) self_mem_translates
    rw [pieces_sum fun g _ => j g, Multiset.mem_sum]
    exact ⟨g, a, by rwa [conjugate_of_mem k.mem_classes (by simpa using b)]⟩
  · rw [← smul_mul_assoc, Proof.translates_mul c h]
    convert Submodule.mul_mem_mul (m := unit H) ?_ (self_mem_translates (H := H) (f := f)) using 1
    · exact h.unit_mul.symm
    rw [← sum_unit H.normalCore_le]
    refine sum_mem fun g m => (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (relIndex_ne_zero N H))).1 ?_
    rw [Nat.cast_smul_eq_nsmul]; exact translate_mem (N.relIndex H • unit N) (mem_of_mem_reps m)

instance products : Products G where
  translates_mul := Proof.translates_mul
  mult_mul_dual {H f u} h k := by
    obtain ⟨μ, M, n⟩ := exists_mean H
    simpa [M.apply (h.mul k.isChar.dual), n] using M.mul_dual h k
  mult_induce {H H' _ f v} h l k := by
    obtain ⟨μ, M, n⟩ := exists_mean H'
    have inv f (h : IsChar H f) x (m : x ∈ translates H f) : ∀ g ∈ H', μ (fun σ => x (σ * g)) = μ x :=
      let ⟨F, c, i⟩ := h.exists_above l; M F c x (translates_le_of_mem i (translates_mono l m))
    have c := h.mul (k.isChar.dual.restrict l)
    rw [← mul_assoc, mul_comm f, h.unit_mul] at c
    obtain ⟨F, a, b⟩ := c.exists_above l
    refine Nat.cast_injective (mul_right_cancel₀ n ?_)
    rw [← M.mul_dual (h.induce l) k, ← induce_mul k.isChar.dual.mem_classes, ← sum_unit l, induce, map_sum, map_sum,
      Finset.sum_eq_card_nsmul fun g m => M.map_conjugate a b (mem_of_mem_reps m),
      Finset.sum_eq_card_nsmul fun g m => inv _ isChar_unit _ self_mem_translates g (mem_of_mem_reps m),
      IsMean.apply (fun f h x m g i => inv f h x m g (l i)) c, mul_smul_comm]

end GaussianFoundations.SlidingFunctions.Systems
