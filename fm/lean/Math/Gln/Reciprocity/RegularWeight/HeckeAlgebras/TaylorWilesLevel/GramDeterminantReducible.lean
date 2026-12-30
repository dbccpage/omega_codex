import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.NumberTheory.Padics.Complex
import Gln.Reciprocity.RegularWeight.GaloisCohomology.GreenbergWiles.Approximation
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.ReducibleTraceGramZero
variable {m : ℕ} {A : Type} [Field A]

def subspacePreservingMatrices (V : Submodule A (Fin m → A)) : Submodule A (Matrix (Fin m) (Fin m) A) where
  carrier := {M | ∀ v ∈ V, M *ᵥ v ∈ V}
  add_mem' {M N} hM hN v hv := by rw [Matrix.add_mulVec]; exact V.add_mem (hM v hv) (hN v hv)
  zero_mem' v _ := by rw [Matrix.zero_mulVec]; exact V.zero_mem
  smul_mem' c M hM v hv := by rw [Matrix.smul_mulVec]; exact V.smul_mem c (hM v hv)

theorem stb_ne_top_of_ne_bot_of_ne_top {V : Submodule A (Fin m → A)} (h0 : V ≠ ⊥) (h1 : V ≠ ⊤) : subspacePreservingMatrices V ≠ ⊤ := by
  intro htop
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  obtain ⟨w, hw⟩ : ∃ w, w ∉ V := by
    by_contra hc; push Not at hc; exact h1 (eq_top_iff.2 fun w _ => hc w)
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (funext hc)
  let M : Matrix (Fin m) (Fin m) A := fun i j => if j = k then w i / v k else 0
  have hM : M ∈ subspacePreservingMatrices V := htop ▸ Submodule.mem_top
  have hMv : M *ᵥ v = w := by
    funext i
    simp [M, Matrix.mulVec, dotProduct, hk]
  exact hw (hMv ▸ hM v hv)

theorem span_ne_top {S : Subgroup G} (ρ : Rep m A) (h : ¬ Irr S ρ) :
    Submodule.span A ((fun g => (ρ g).val) '' S) ≠ ⊤ := by
  unfold Irr at h
  push Not at h
  obtain ⟨V, hV, h0, h1⟩ := h
  intro htop
  refine stb_ne_top_of_ne_bot_of_ne_top h0 h1 (eq_top_iff.2 ?_)
  rw [← htop]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, hg, rfl⟩
  exact fun v hv => hV g hg v hv

theorem gram_zero {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Matrix (Fin m) (Fin m) A)
    (hX : ¬ LinearIndependent A X) : (Matrix.of fun i j => (X i * X j).trace).det = 0 := by
  rw [Fintype.linearIndependent_iff] at hX
  push Not at hX
  obtain ⟨c, hc, i, hi⟩ := hX
  refine (Matrix.exists_vecMul_eq_zero_iff).1 ⟨c, fun h => hi (congrFun h i), ?_⟩
  funext j
  have : (∑ i, c i • X i) * X j = 0 := by rw [hc, zero_mul]
  have h2 := congrArg Matrix.trace this
  rw [Finset.sum_mul, Matrix.trace_sum] at h2
  simpa [Matrix.vecMul, dotProduct, Matrix.trace_smul, smul_mul_assoc] using h2

theorem det_zero {S : Subgroup G} (ρ : Rep m A) (hρ : IsHom S ρ) (hirr : ¬ Irr S ρ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (hc : Fintype.card ι = m * m) (g : ι → S) :
    (Matrix.of fun i j => (ρ ((g i : G) * g j)).val.trace).det = 0 := by
  have hX : ¬ LinearIndependent A fun i => (ρ (g i)).val := by
    intro hli
    have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [hc, Module.finrank_matrix]; simp)
    refine span_ne_top ρ hirr (eq_top_iff.2 ?_)
    rw [← hsp]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨g i, (g i).2, rfl⟩
  have heq : (Matrix.of fun i j => (ρ ((g i : G) * g j)).val.trace) =
      Matrix.of fun i j => ((ρ (g i)).val * (ρ (g j)).val).trace := by
    ext i j; simp [hρ _ (g i).2 _ (g j).2]
  rw [heq]; exact gram_zero _ hX

end FramedDeformation.ReducibleTraceGramZero
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.DeterminantNearness₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem prod_near {ι : Type} (s : Finset ι) (a b : ι → Ql l) {ε : ℝ} (hε : 0 ≤ ε) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) (hab : ∀ i ∈ s, ‖a i - b i‖ ≤ ε) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ε := by
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hA : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i hi => ha i (by simp [hi])
    have h1 := ih (fun i hi => ha i (by simp [hi])) (fun i hi => hb i (by simp [hi])) (fun i hi => hab i (by simp [hi]))
    have hsp : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsp]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hA).trans (hab j (by simp))
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb j (by simp))).trans h1

theorem det_near {ι : Type} [Fintype ι] [DecidableEq ι] (P P' : Matrix ι ι (Ql l)) {ε : ℝ} (hε : 0 ≤ ε)
    (hP : ∀ i j, ‖P i j‖ ≤ 1) (hP' : ∀ i j, ‖P' i j‖ ≤ 1) (h : ∀ i j, ‖P i j - P' i j‖ ≤ ε) :
    ‖P.det - P'.det‖ ≤ ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε fun σ _ => ?_
  rw [← smul_sub]
  have h2 := prod_near Finset.univ (fun i => P (σ i) i) (fun i => P' (σ i) i) hε (fun i _ => hP _ _)
    (fun i _ => hP' _ _) (fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact h2
  · rw [hs, Units.neg_smul, one_smul, norm_neg]; exact h2

end FramedDeformation.DeterminantNearness₂
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.TraceGramBasis
variable {m : ℕ} {A : Type} [Field A]

theorem tr_single (Y : Matrix (Fin m) (Fin m) A) (a b : Fin m) : (Y * Matrix.single b a 1).trace = Y a b := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq]

theorem gram_ne {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Matrix (Fin m) (Fin m) A)
    (hX : LinearIndependent A X) (hc : Fintype.card ι = m * m) :
    (Matrix.of fun i j => (X i * X j).trace).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc0, hcv⟩ := (Matrix.exists_vecMul_eq_zero_iff).2 h0
  set Y := ∑ i, c i • X i with hY
  have hYX : ∀ j, (Y * X j).trace = 0 := by
    intro j
    have := congrFun hcv j
    rw [hY, Finset.sum_mul, Matrix.trace_sum]
    simpa [Matrix.vecMul, dotProduct, Matrix.trace_smul, smul_mul_assoc] using this
  have hsp := hX.span_eq_top_of_card_eq_finrank' (by rw [hc, Module.finrank_matrix]; simp)
  have hall : ∀ Z, (Y * Z).trace = 0 := by
    intro Z
    have hZ : Z ∈ Submodule.span A (Set.range X) := hsp ▸ Submodule.mem_top
    induction hZ using Submodule.span_induction with
    | mem z hz => obtain ⟨j, rfl⟩ := hz; exact hYX j
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add, Matrix.trace_add, hu, hv, add_zero]
    | smul a u _ hu => rw [Matrix.mul_smul, Matrix.trace_smul, hu, smul_zero]
  have hY0 : Y = 0 := by
    ext a b; rw [Matrix.zero_apply, ← tr_single Y a b]; exact hall _
  exact hc0 (funext fun i => (Fintype.linearIndependent_iff.1 hX c (hY ▸ hY0 : _)) i)

theorem basis_of {S : Subgroup G} (f : G → Matrix (Fin m) (Fin m) A)
    (hf : Submodule.span A {X | ∃ g ∈ S, X = f g} = ⊤) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → S), Fintype.card ι = m * m ∧ LinearIndependent A fun i => f (g i) := by
  obtain ⟨b, hbs, hbsp, hbli⟩ := exists_linearIndependent A {X | ∃ g ∈ S, X = f g}
  have hb : Submodule.span A (Set.range ((↑) : b → Matrix (Fin m) (Fin m) A)) = ⊤ := by
    rw [Subtype.range_coe, hbsp, hf]
  let bas := Module.Basis.mk hbli (hb ▸ le_refl _)
  letI : Fintype b := @Fintype.ofFinite _ (Module.Finite.finite_basis bas)
  have hcard : Fintype.card b = m * m := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_matrix]; simp
  choose g hg hgf using fun x : b => hbs x.2
  refine ⟨b, inferInstance, fun x => ⟨g x, hg x⟩, hcard, ?_⟩
  have he : (fun i : b => f ((⟨g i, hg i⟩ : S) : G)) = ((↑) : b → Matrix (Fin m) (Fin m) A) :=
    funext fun x => (hgf x).symm
  rw [he]; exact hbli

end FramedDeformation.TraceGramBasis
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace FramedDeformation.IntegralTraceSolve
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem sum_le1 {ι : Type} (s : Finset ι) (f : ι → Ql l) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem mul_le1 {a b : Ql l} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb

theorem det_le1 {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι (Ql l)) (hP : ∀ i j, ‖P i j‖ ≤ 1) :
    ‖P.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine sum_le1 _ _ fun σ _ => ?_
  have h2 : ‖∏ i, P (σ i) i‖ ≤ 1 := by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hP _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact h2
  · rw [hs, Units.neg_smul, one_smul, norm_neg]; exact h2

theorem tr_le1 (A B : Matrix (Fin m) (Fin m) (Ql l)) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖(A * B).trace‖ ≤ 1 := by
  unfold Matrix.trace Matrix.diag
  refine sum_le1 _ _ fun i _ => ?_
  rw [Matrix.mul_apply]
  exact sum_le1 _ _ fun j _ => mul_le1 (hA _ _) (hB _ _)

theorem solve {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → Matrix (Fin m) (Fin m) (Ql l))
    (hX : ∀ i a b, ‖X i a b‖ ≤ 1) (hc : Fintype.card ι = m * m)
    (hd : (Matrix.of fun i j => (X i * X j).trace).det ≠ 0) (Y : Matrix (Fin m) (Fin m) (Ql l))
    (hY : ∀ a b, ‖Y a b‖ ≤ 1) :
    ∃ y : ι → Ql l, ∑ i, y i • X i = Y ∧ ∀ i, ‖y i‖ ≤ ‖(Matrix.of fun i j => (X i * X j).trace).det‖⁻¹ := by
  set Γ := Matrix.of fun i j => (X i * X j).trace with hΓ
  have hli : LinearIndependent (Ql l) X := by
    by_contra h; exact hd (ReducibleTraceGramZero.gram_zero X h)
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by rw [hc, Module.finrank_matrix]; simp)
  have hYm : Y ∈ Submodule.span (Ql l) (Set.range X) := hsp ▸ Submodule.mem_top
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun (Ql l)).1 hYm
  refine ⟨y, hy, fun i => ?_⟩
  set bv : ι → Ql l := fun j => (Y * X j).trace with hbv
  have hyb : y ᵥ* Γ = bv := by
    funext j
    simp only [hbv, ← hy, Finset.sum_mul, Matrix.trace_sum, Matrix.vecMul, dotProduct, hΓ, Matrix.of_apply,
      smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  have hu : IsUnit Γ.det := isUnit_iff_ne_zero.2 hd
  have hyeq : y = bv ᵥ* Γ⁻¹ := by
    rw [← hyb, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one]
  have hyi : y i = Γ.det⁻¹ * ∑ j, bv j * Γ.adjugate j i := by
    rw [hyeq, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.vecMul_smul]
    simp [Matrix.vecMul, dotProduct]
  rw [hyi, norm_mul, norm_inv]
  refine mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) (sum_le1 _ _ fun j _ => mul_le1 ?_ ?_)
  · exact tr_le1 _ _ hY (hX j)
  · rw [Matrix.adjugate_apply]
    refine det_le1 _ fun a b => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs <;> simp
    · exact tr_le1 _ _ (hX _) (hX _)

end FramedDeformation.IntegralTraceSolve
end
end
section
open scoped NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison WeilDeligneTheory

noncomputable section
namespace FramedDeformation.LocalGenericFactor
variable {L : Fld} [NumberField L] {w : TameTaylorWilesSystems.Pl L}

lemma v_one {a b : TameTaylorWilesSystems.Fv w} (hb : Valued.v b = 1) (h : Valued.v (a - b) < 1) : Valued.v a = 1 := by
  have e : a = (a - b) + b := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [hb])]; exact hb

lemma v_ne {a : TameTaylorWilesSystems.Fv w} (h : Valued.v a = 1) : a ≠ 0 := by
  rintro rfl; simp at h

def UnitsCongruentToPowers (w : TameTaylorWilesSystems.Pl L) (M : ℕ) : Subgroup (TameTaylorWilesSystems.Fv w)ˣ where
  carrier := {z | ∃ y : TameTaylorWilesSystems.Fv w, Valued.v y = 1 ∧ Valued.v ((z : TameTaylorWilesSystems.Fv w) - y ^ M) < 1}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨y, hy, ey⟩ := ha
    obtain ⟨y', hy', ey'⟩ := hb
    refine ⟨y * y', by simp [hy, hy'], ?_⟩
    have va : Valued.v (a : TameTaylorWilesSystems.Fv w) = 1 := v_one (by simp [hy]) ey
    have e : ((a * b : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) - (y * y') ^ M =
        (a : TameTaylorWilesSystems.Fv w) * ((b : TameTaylorWilesSystems.Fv w) - y' ^ M) + ((a : TameTaylorWilesSystems.Fv w) - y ^ M) * y' ^ M := by
      push_cast; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, va, one_mul]; exact ey'
    · rw [map_mul, map_pow, hy', one_pow, mul_one]; exact ey
  inv_mem' {a} ha := by
    obtain ⟨y, hy, ey⟩ := ha
    have va : Valued.v (a : TameTaylorWilesSystems.Fv w) = 1 := v_one (by simp [hy]) ey
    refine ⟨y⁻¹, by simp [hy], ?_⟩
    have y0 := v_ne hy
    have a0 := v_ne va
    have e : ((a⁻¹ : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) - y⁻¹ ^ M =
        (y ^ M - (a : TameTaylorWilesSystems.Fv w)) * ((a : TameTaylorWilesSystems.Fv w)⁻¹ * (y ^ M)⁻¹) := by
      rw [Units.val_inv_eq_inv_val, inv_pow]; field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_inv₀, va, map_pow, hy, one_pow, inv_one, mul_one, mul_one,
      Valuation.map_sub_swap]
    exact ey

lemma hs_open (M : ℕ) : IsOpen (UnitsCongruentToPowers w M : Set (TameTaylorWilesSystems.Fv w)ˣ) := by
  refine Subgroup.isOpen_mono (H₁ := WeilDeligneTheory.F.PrincipalUnits₅ w (-1)) ?_ (WeilDeligneTheory.F.isOpen_principalUnits₃ w (-1))
  intro a ha
  refine ⟨1, by simp, ?_⟩
  rw [one_pow]
  exact lt_of_le_of_lt ha.2 (by rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))

variable {P : Ideal Zb} [P.IsMaximal]

lemma valuation_reciprocity_eq_one_of_mem_inertia (hc : WeilDeligneTheory.CFT) (h : TameTaylorWilesSystems.Ov w P) {g : G} (hg : g ∈ LocalInertiaGroup L P) :
    Valued.v ((WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) ⟨g, localInertiaGroup_le_weilGroup hg⟩ : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) = 1 := by
  have e := WeilDeligneTheory.F.rec_val hc (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) ⟨g, localInertiaGroup_le_weilGroup hg⟩
  rw [show deg L P g = 0 from deg_eq_zero_of_mem_localInertiaGroup hg, WithZero.exp_zero] at e
  exact e

lemma zpow_red {Δ : Type} [Group Δ] (t : Δ) (M : ℕ) (ht : t ^ M = 1) (k : ℤ) : t ^ k = t ^ (k % (M : ℤ)) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod k M]
  rw [zpow_add, zpow_mul, zpow_natCast, ht, one_zpow, one_mul]

open Classical in
def fc (h : TameTaylorWilesSystems.Ov w P) (M : ℕ) (g : G) : (TameTaylorWilesSystems.Fv w)ˣ ⧸ UnitsCongruentToPowers w M :=
  if hg : g ∈ WW L P then QuotientGroup.mk (WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) ⟨g, hg⟩) else 1

lemma fc_eq_mk_recL_of_mem_II (h : TameTaylorWilesSystems.Ov w P) (M : ℕ) {g : G} (hg : g ∈ LocalInertiaGroup L P) :
    fc h M g = QuotientGroup.mk (WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) ⟨g, localInertiaGroup_le_weilGroup hg⟩) :=
  by unfold fc; exact dif_pos (localInertiaGroup_le_weilGroup hg)

lemma gen (hc : WeilDeligneTheory.CFT) (h : TameTaylorWilesSystems.Ov w P) {F : Fld} (hle : F ≤ L) (hIL : Ine P ⊓ Gal F ≤ Gal L) {p n : ℕ}
    (hp : 0 < p) {τ : G} (hτ : FramedDeformation.TameGen p F P τ) (u : (TameTaylorWilesSystems.Fv w)ˣ) (hu : (u : TameTaylorWilesSystems.Fv w) = TameTaylorWilesSystems.rc w P τ)
    (y : TameTaylorWilesSystems.Fv w) (hy : Valued.v y = 1) :
    ∃ (a : ℕ) (y' : TameTaylorWilesSystems.Fv w), Valued.v y' = 1 ∧ Valued.v (y - u ^ a * y' ^ p ^ n) < 1 := by
  have hII : ∀ g ∈ Ine P ⊓ Gal F, g ∈ LocalInertiaGroup L P := fun g hg => ⟨hg.1, hIL hg⟩
  have hom : IsHom (Ine P ⊓ Gal F) (fc h (p ^ n)) := by
    intro a ha b hb
    rw [fc_eq_mk_recL_of_mem_II h _ (hII _ ha), fc_eq_mk_recL_of_mem_II h _ (hII _ hb), fc_eq_mk_recL_of_mem_II h _ (hII _ (mul_mem ha hb)),
      ← QuotientGroup.mk_mul, ← map_mul]
    rfl
  have sm : LocalLiftingRing.Sm (Ine P ⊓ Gal F) (fc h (p ^ n)) := by
    obtain ⟨N, hN, hN'⟩ := WeilDeligneTheory.F.rec_small hc (x := WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) (hs_open (p ^ n))
    refine ⟨N, hN, fun g hg hgN => ?_⟩
    rw [fc_eq_mk_recL_of_mem_II h _ (hII _ hg)]
    exact (QuotientGroup.eq_one_iff _).2 (hN' ⟨g, localInertiaGroup_le_weilGroup (hII _ hg)⟩ (hII _ hg) hgN)
  have tor : ∀ g ∈ Ine P ⊓ Gal F, fc h (p ^ n) g ^ p ^ n = 1 := by
    intro g hg
    rw [fc_eq_mk_recL_of_mem_II h _ (hII _ hg), ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨_, valuation_reciprocity_eq_one_of_mem_inertia hc h (hII _ hg), by rw [Units.val_pow_eq_pow_val, sub_self, map_zero]; exact zero_lt_one⟩
  obtain ⟨wg, ewg⟩ := WeilDeligneTheory.F.rec_surj hc (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) (Units.mk0 y (v_ne hy))
  have hwg : (wg : G) ∈ LocalInertiaGroup L P := by
    have e := WeilDeligneTheory.F.rec_val hc (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) wg
    rw [ewg, Units.val_mk0, hy, eq_comm, WithZero.exp_eq_one] at e
    exact (deg_eq_zero wg.2).1 e
  have hwgF : (wg : G) ∈ Ine P ⊓ Gal F := ⟨hwg.1, Gal_anti hle hwg.2⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1
    (hτ.2 _ (fc h (p ^ n)) hom sm (fun g hg => ⟨n, tor g hg⟩) wg hwgF)
  have hτI := hII _ hτ.1
  have M0 : ((p ^ n : ℕ) : ℤ) ≠ 0 := by positivity
  obtain ⟨a, ea⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k M0)
  have hka : fc h (p ^ n) τ ^ k = fc h (p ^ n) τ ^ a := by
    rw [zpow_red _ _ (tor τ hτ.1) k, ea, zpow_natCast]
  have eu : u = WeilDeligneTheory.weilReciprocityMap (WeilDeligneTheory.Pt.mk L inferInstance w P h.1 h.2) ⟨τ, localInertiaGroup_le_weilGroup hτI⟩ :=
    Units.ext (hu.trans (PlaceInertiaFrobeniusLemmas.rc_eq h _))
  rw [hka, fc_eq_mk_recL_of_mem_II h _ hτI, fc_eq_mk_recL_of_mem_II h _ hwg, ← QuotientGroup.mk_pow, QuotientGroup.eq, ewg, ← eu] at hk
  obtain ⟨y', hy', ey'⟩ := hk
  refine ⟨a, y', hy', ?_⟩
  have vu : Valued.v ((u ^ a : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) = 1 := by
    rw [eu, Units.val_pow_eq_pow_val, map_pow, valuation_reciprocity_eq_one_of_mem_inertia hc h hτI, one_pow]
  have e2 : y - (u : TameTaylorWilesSystems.Fv w) ^ a * y' ^ p ^ n = ((u ^ a : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) *
      ((((u ^ a)⁻¹ * Units.mk0 y (v_ne hy) : (TameTaylorWilesSystems.Fv w)ˣ) : TameTaylorWilesSystems.Fv w) - y' ^ p ^ n) := by
    rw [mul_sub, ← Units.val_mul, ← mul_assoc, mul_inv_cancel, one_mul, Units.val_mk0,
      Units.val_pow_eq_pow_val]
  rw [e2, map_mul, vu, one_mul]
  exact ey'

end FramedDeformation.LocalGenericFactor
end
end
