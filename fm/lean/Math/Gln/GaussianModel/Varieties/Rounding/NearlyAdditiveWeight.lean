import Gln.GaussianModel.Varieties.Rounding.RankCone
import Gln.GaussianModel.Ramanujan.LengthCategory.LargeCoefficients.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Round
open CategoryTheory Limits RamanujanBound Finset ZeroObject

@[simp] theorem ranks_zero {P C : Type*} [Category P] [Category C] [Abelian C] [SemiLength C] : ranks (0 : P ⥤ C) = 0 := funext fun m =>
  ((ranks_le _ m).trans (by simp [len_of_isZero (Functor.zero_obj _)])).antisymm (ranks_nonneg ..)

scoped instance instAdditiveOfNatFunctor {P C : Type*} [Category P] [Preadditive P] [Category C] [Abelian C] : (0 : P ⥤ C).Additive := ⟨(Functor.zero_obj _).eq_of_src ..⟩

theorem IsCone.image {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {K : Set E}
    (T : E →L[ℝ] F) (s : F →L[ℝ] ℝ) (h : IsCone K (s ∘L T)) : IsCone (T '' K) s where
  combine := by rintro _ _ a b ⟨x, m, rfl⟩ ⟨y, n, rfl⟩ p q; exact ⟨_, h.combine m n p q, by simp⟩
  nonneg := Set.forall_mem_image.2 h.nonneg
  compact := Set.image_inter_preimage T K _ ▸ h.compact.image T.continuous

theorem isCone_realised {P : Type} [SmallCategory P] [Preadditive P] [Linear ℚ P] {s : Weight P} (nn : ∀ (D : LenCat ℚ) (M : P ⥤ D), 0 ≤ s (ranks M))
    (h : ∀ X, ∃ c ≥ 0, ∀ (D : LenCat ℚ) (M : P ⥤ D) [M.Additive], len (M.obj X) ≤ c * s (ranks M)) : IsCone (realised P) s := by
  choose c p h using h
  refine ⟨fun a b => combine_realised a b, fun _ ⟨D, M, _, e⟩ => e ▸ nn D M, (isCompact_Icc (a := 0) (b := fun m : Mat P => ∑ i, c (m.src i))).of_isClosed_subset
    (isClosed_realised.inter (isClosed_le s.continuous continuous_const)) ?_⟩
  rintro _ ⟨⟨D, M, _, rfl⟩, l⟩
  exact ⟨ranks_nonneg M, fun m => (ranks_le M m).trans (sum_le_sum fun i _ => (h _ D M).trans (mul_le_of_le_one_right (p _) l))⟩

namespace Graded
variable {r w : ℕ} {B : Graded r} {C : Type*} [Category C] [Abelian C] [SemiLength C] {X Y Z : B.Window w ⥤ C} {f : X ⟶ Y} {g : Y ⟶ Z} {π : CatCenter B.Space}

theorem retract_induction (V : B.Space) {p : (V ⟶ V) → Prop} (add : ∀ f g, p f → p g → p (f + g))
    (base : ∀ i ∈ B.deg V B.unit 0, ∀ q ∈ B.deg B.unit V 0, p (i ≫ q)) : p (𝟙 V) :=
  AddSubgroup.closure_induction'' (s := {h | ∃ i ∈ B.deg V B.unit 0, ∃ p ∈ B.deg B.unit V 0, i ≫ p = h}) (p := fun f _ => p f) (fun _ ⟨i, a, q, b, e⟩ => e ▸ base i a q b) (fun _ ⟨i, a, q, b, e⟩ => by simpa [e] using base _ (neg_mem a) q b)
    (by simpa using base 0 (zero_mem _) 0 (zero_mem _)) (fun f g _ _ => add f g) (B.retract V)

theorem exists_len_le (P : B.Window w) : ∃ c ≥ (0 : ℝ), ∀ (D : LenCat ℚ) (M : B.Window w ⥤ D) [M.Additive], len (M.obj P) ≤ c * len M := by
  obtain ⟨f, e, h⟩ := retract_induction P.V
    (p := fun g => ∃ f : P ⟶ P, f.1 = g ∧ ∃ c ≥ (0 : ℝ), ∀ (D : LenCat ℚ) (M : B.Window w ⥤ D) [M.Additive], rank (M.map f) ≤ c * len M)
    (fun _ _ ⟨f, e, c, _, h⟩ ⟨f', e', c', _, h'⟩ => ⟨f + f', congr($e + $e'), c + c', by positivity, fun D M _ => by grw [M.map_add, RamanujanBound.rank_add_le, h, h', add_mul]⟩)
    fun i a q b => ⟨CategoryStruct.comp (Y := (⟨B.unit, P.a⟩ : B.Window w)) ⟨i, cast_mem a⟩ ⟨q, cast_mem b⟩, rfl, 1, zero_le_one, fun D M _ => by grw [M.map_comp, rank_comp_le_mid, len_unit_le, one_mul]⟩
  simpa [show f = 𝟙 P from hom_ext e] using h

variable (w π) in
def regulars : Set (Ranks (B.Window w)) := {ρ ∈ realised _ | Kills π ρ ∧ B.defect w ρ = 0}

variable (w π) in
theorem isCone_regulars : IsCone (regulars w π) (B.size w) := by
  convert ((isCone_realised (s := B.size w) (by simp) (by simpa using exists_len_le)).inter
    fun p : Σ P : B.Window w, {f : P ⟶ P // f.1 = π.app P.V} => .proj (.of p.2.1)).inter fun _ : Unit => B.defect w
  ext; simp +contextual [regulars, Kills, and_assoc, Sigma.forall]

def cost (f : X ⟶ Y) (g : Y ⟶ Z) : ℝ := B.defect w (ranks X) + B.defect w (ranks Y) + B.defect w (ranks Z) + gap f g

variable (π) in
structure Short (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  [add₁ : X.Additive]
  [add₂ : Y.Additive]
  [add₃ : Z.Additive]
  kills₁ : Kills π (ranks X)
  kills₂ : Kills π (ranks Y)
  kills₃ : Kills π (ranks Z)
  zero : f ≫ g = 0

theorem Short.nonneg (h : Short π f g) : 0 ≤ B.defect w (ranks X) ∧ 0 ≤ B.defect w (ranks Y) ∧ 0 ≤ B.defect w (ranks Z) ∧ 0 ≤ gap f g := by
  cases h; exact ⟨defect_nonneg _, defect_nonneg _, defect_nonneg _, gap_nonneg ‹_›⟩

def data (f : X ⟶ Y) (g : Y ⟶ Z) : ℝ × ℝ × Ranks (B.Window w) := (len X + len Y + len Z, cost f g, ranks Y - ranks X - ranks Z)

variable (w π) in
def shorts : Set (ℝ × ℝ × Ranks (B.Window w)) := {x | ∃ (D : LenCat ℚ) (X Y Z : B.Window w ⥤ D) (f : X ⟶ Y) (g : Y ⟶ Z), Short π f g ∧ data f g = x}

open Chain in
variable (B w) in
def chainData : Ranks (Chain (B.Window w)) →L[ℝ] ℝ × ℝ × Ranks (B.Window w) := (∑ i, B.size w ∘L part i).prod <| .prod (∑ i, B.defect w ∘L part i +
  (∑ i, B.size w ∘L part i - (2 : ℝ) • (∑ a, .proj (.of ((step 0 1).app ⟨B.unit, a⟩)) + ∑ a, .proj (.of ((step 1 2).app ⟨B.unit, a⟩))))) (part 1 - part 0 - part 2)

theorem part_ranks (M : Chain (B.Window w) ⥤ C) (i) : Chain.part i (ranks M) = ranks (Chain.term i ⋙ M) := rfl

theorem chainData_ranks (M : Chain (B.Window w) ⥤ C) :
    chainData w B (ranks M) = data (Functor.whiskerRight (Chain.step 0 1) M) (Functor.whiskerRight (Chain.step 1 2) M) := by
  simp [chainData, data, cost, gap, part_ranks, Fin.sum_univ_three, rank_def, mul_add]

variable (w π) in
def chains : Set (Ranks (Chain (B.Window w))) := realised _ ∩ {ρ | ∀ P, ρ (.of ((Chain.step 0 1).app P ≫ (Chain.step 1 2).app P)) = 0} ∩
  {ρ | ∀ p : Fin 3 × Σ P : B.Window w, {f : P ⟶ P // f.1 = π.app P.V}, ρ ((Mat.of p.2.2.1).map (Chain.term p.1)) = 0}

theorem Short.mem_chains [Linear ℚ C] (h : Short π f g) : data f g ∈ chainData w B '' chains w π := by
  obtain ⟨a, b, c, z⟩ := h
  have add (i) : ((ComposableArrows.mk₂ f g).obj i).Additive := by fin_cases i <;> assumption
  have k (i) : Kills π (ranks ((ComposableArrows.mk₂ f g).obj i)) := by fin_cases i <;> assumption
  change (ComposableArrows.mk₂ f g).map (X := 0) (Y := 1) (homOfLE (by decide)) ≫ (ComposableArrows.mk₂ f g).map (Y := 2) (homOfLE (by decide)) = 0 at z
  change data ((ComposableArrows.mk₂ f g).map (X := 0) (Y := 1) (homOfLE (by decide))) ((ComposableArrows.mk₂ f g).map (Y := 2) (homOfLE (by decide))) ∈ _
  generalize ComposableArrows.mk₂ f g = F at *
  have e (i) : ranks (Chain.term i ⋙ Chain.lift F) = ranks (F.obj i) := ranks_congr (NatIso.ofComponents fun _ => .refl _)
  refine ⟨_, ⟨⟨mem_realised (Chain.lift F), fun P => ?_⟩, fun p => (congrFun (e p.1) _).trans (k _ _ _ p.2.2.2)⟩, ?_⟩
  · rw [ranks_of, Functor.map_comp]; exact (congrArg rank (by simpa [Chain.step] using NatTrans.congr_app z P)).trans RamanujanBound.rank_zero
  · simp only [chainData_ranks, data, cost, gap, ← size_ranks, e]; simp [rank_def, Chain.step]

theorem shorts_eq : shorts w π = chainData w B '' chains w π := by
  refine subset_antisymm (fun _ ⟨_, _, _, _, _, _, h, e⟩ => e ▸ h.mem_chains) ?_
  rintro _ ⟨_, ⟨⟨⟨D, M, _, rfl⟩, z⟩, k⟩, rfl⟩
  have k (i) : Kills π (ranks (Chain.term i ⋙ M)) := fun P f e => k (i, ⟨P, f, e⟩)
  exact ⟨D, _, _, _, _, _, ⟨k 0, k 1, k 2, by ext P; simpa using z P⟩, (chainData_ranks M).symm⟩

theorem Short.mem [Linear ℚ C] (h : Short π f g) : data f g ∈ shorts w π := shorts_eq ▸ h.mem_chains

variable (w π) in
theorem isCone_shorts : IsCone (shorts w π) (.fst ..) := by
  have e (D : LenCat ℚ) (M : _ ⥤ D) : (.fst .. ∘L chainData w B) (ranks M) = ∑ i, len (Chain.term i ⋙ M) := by simp [chainData, part_ranks]
  rw [shorts_eq]
  refine .image _ _ (((isCone_realised (fun D M => e D M ▸ sum_nonneg (by simp)) fun P => ?_).inter fun _ => .proj _).inter fun _ => .proj _)
  obtain ⟨c, p, h⟩ := exists_len_le P.X
  exact ⟨c, p, fun D M _ => (h D (Chain.term P.i ⋙ M)).trans (by rw [e]; gcongr; exact single_le_sum (f := fun i => len (Chain.term i ⋙ M)) (by simp) (mem_univ _))⟩

variable {χ : Weight (B.Window w)} {K ε : ℝ}

variable (π) in
def Near (K ε : ℝ) (χ : Weight (B.Window w)) : Prop := ∀ x ∈ shorts w π, |χ x.2.2| ≤ K * x.2.1 + ε * x.1

theorem Near.le [Linear ℚ C] (n : Near π K ε χ) (h : Short π f g) : |χ (ranks Y) - χ (ranks X) - χ (ranks Z)| ≤ K * cost f g + ε * (len X + len Y + len Z) := by
  simpa [data] using n _ h.mem

theorem Near.le_map [Linear ℚ C] (n : Near π K ε χ) (f : X ⟶ Y) [X.Additive] [Y.Additive] (a : Kills π (ranks X)) (b : Kills π (ranks Y)) :
    |χ (ranks Y) - χ (ranks X)| ≤ K * (B.defect w (ranks X) + B.defect w (ranks Y) + (len X + len Y - 2 * rank f)) + ε * (len X + len Y) := by
  simpa [cost, gap, abs_sub_comm] using n.le (X := 0) (f := 0) (g := f) ⟨by simp [Kills], a, b, zero_comp⟩

theorem exists_values (D : LenCat ℚ) : ∃ (v : Values) (F : D ⥤ v.C), F.Additive ∧ ∀ {X Y} (f : X ⟶ Y), rank (F.map f) = rank f :=
  let ⟨E⟩ := nonempty_enlargement D
  ⟨⟨E.R⟩, (BigLength.finite E.R).lift E.F fun X => (E.elen_obj X).trans_lt ENNReal.ofReal_lt_top, inferInstance, fun f => (BigLength.rank_eq _).trans (by simp [E.erank_map])⟩

theorem ranks_comp {P D : Type*} [Category P] [Category D] [Abelian D] [SemiLength D] {F : C ⥤ D} [F.Additive] (h : ∀ {X Y} (f : X ⟶ Y), rank (F.map f) = rank f)
    (M : P ⥤ C) : ranks (M ⋙ F) = ranks M := (ranks_scale M F (by simp [h])).trans (one_smul ℝ _)

theorem exists_module {ρ} (h : ρ ∈ realised (B.Window w)) : ∃ (v : Values) (M : B.Window w ⥤ v.C), M.Additive ∧ ranks M = ρ :=
  let ⟨D, M, _, e⟩ := h; let ⟨v, F, _, k⟩ := exists_values D; ⟨v, M ⋙ F, inferInstance, (ranks_comp k M).trans e⟩

theorem Adds.eq (h : Adds χ) {ρ σ} (m : ρ ∈ realised (B.Window w)) (n : σ ∈ realised _) (a : B.defect w ρ = 0) (b : B.defect w σ = 0)
    (e : ∀ P, ρ (.of (𝟙 P)) = σ (.of (𝟙 P))) (l : ρ ≤ σ) : χ ρ = χ σ := by
  obtain ⟨⟨v, M, _, rfl⟩, v', N, _, rfl⟩ := And.intro (exists_module m) (exists_module n)
  exact h v v' M N a b (by simpa using e) l

theorem Adds.add [Linear ℚ C] (h : Adds χ) [X.Additive] [Y.Additive] [Z.Additive] (z : f ≫ g = 0) (e : ∀ P, gap (f.app P) (g.app P) ≤ 0)
    (a : B.defect w (ranks X) = 0) (b : B.defect w (ranks Y) = 0) (c : B.defect w (ranks Z) = 0) : χ (ranks Y) = χ (ranks X) + χ (ranks Z) := by
  replace z (P) : f.app P ≫ g.app P = 0 := NatTrans.congr_app z P
  have k (P) : rank (f.app P) = len (X.obj P) ∧ rank (g.app P) = len (Z.obj P) ∧ len (X.obj P) + len (Z.obj P) = len (Y.obj P) := by
    have := e P; unfold gap at this; and_intros <;> linarith [rank_add_rank_le (z P), rank_le_src (f.app P), rank_le_tgt (g.app P)]
  refine (h.eq (by simpa using combine_realised (mem_realised X) (mem_realised Z) zero_le_one zero_le_one) (mem_realised Y) (by simp [a, c]) b (by simp [k])
    fun m => ?_).symm.trans (map_add χ (ranks X) (ranks Z))
  have h₁ := rank_frobenius (biproduct.map fun i => f.app (m.src i)) (m.map Y).hom (biproduct.map fun i => g.app (m.tgt i))
  have h₂ := rank_sylvester (m.map X).hom (biproduct.map fun i => f.app (m.tgt i)); have h₃ := rank_sylvester (biproduct.map fun i => g.app (m.src i)) (m.map Z).hom
  rw [m.comm g, ← m.comm f, ← Category.assoc, show biproduct.map (fun i => f.app (m.src i)) ≫ biproduct.map (fun i => g.app _) = 0 by ext; simp [z]] at h₁
  simp only [rank_biproduct_map, len_biproduct, k, zero_comp, RamanujanBound.rank_zero] at h₁ h₂ h₃
  simp only [Pi.add_apply, ranks]; linarith

theorem null_of_len {D : LenCat ℚ} (M : B.Window w ⥤ D) (_ : M.Additive) (z : len M ≤ 0) : IsZero M := Functor.isZero _ fun P => let ⟨_, p, h⟩ := exists_len_le P
  isZero_of_len (((h D M).trans (mul_nonpos_of_nonneg_of_nonpos p z)).antisymm (len_nonneg _))

theorem exact_of_len {D : LenCat ℚ} (S : ShortComplex (B.Window w ⥤ D)) (_ : S.X₂.Additive) (l : len S.X₂ ≤ rank S.f + rank S.g) : S.Exact :=
  have := additive_of_mono S.iCycles
  S.exact_iff_isZero_homology.2 (null_of_len _ (additive_of_epi S.homologyπ) (by rw [len_homology]; linarith))

theorem _root_.GaussianVarieties.Round.gap_eq_zero {S : ShortComplex C} (h : S.ShortExact) : gap S.f S.g = 0 := by
  have := h.mono_f; have := h.epi_g
  rw [gap, rank_of_mono S.f, rank_of_epi S.g, len_add S h]; ring

theorem Adds.eq_zero (h : Adds χ) : ∀ x ∈ shorts w π, x.2.1 = 0 → χ x.2.2 = 0 := by
  rintro _ ⟨D, X, Y, Z, f, g, s, rfl⟩ (z : _ + _ + _ + gap f g = 0)
  obtain ⟨a, b, c, d⟩ := s.nonneg
  obtain ⟨-, -, -, fg⟩ := s
  have l : gap f g ≤ 0 := by linarith
  have := rank_add_rank_le fg; have := rank_le_src f; have := rank_le_tgt g; unfold gap at l
  have s : (ShortComplex.mk f g fg).ShortExact := .mk' (exact_of_len _ ‹_› (by linarith))
    (Preadditive.mono_of_isZero_kernel f (null_of_len _ (additive_of_mono (kernel.ι f)) (by rw [len_kernel]; linarith)))
    (Preadditive.epi_of_isZero_cokernel g (null_of_len _ (additive_of_epi (cokernel.π g)) (by rw [len_cokernel]; linarith)))
  simp [data, h.add fg (fun P => (gap_eq_zero (s.map_of_exact ((evaluation _ _).obj P))).le) (by linarith) (by linarith) (by linarith)]

variable (π) in
theorem Adds.near (h : Adds χ) (pos : 0 < ε) : ∃ K ≥ 0, Near π K ε χ :=
  (isCone_shorts w π).exists_bound (f := χ ∘L .snd ℝ ℝ _ ∘L .snd ℝ ℝ _) (c := .fst ℝ ℝ _ ∘L .snd ℝ ℝ _)
    (by rintro _ ⟨D, X, Y, Z, f, g, s, rfl⟩; obtain ⟨a, b, c, d⟩ := s.nonneg; exact add_nonneg (add_nonneg (add_nonneg a b) c) d) h.eq_zero pos

end Graded
end GaussianVarieties.Round
