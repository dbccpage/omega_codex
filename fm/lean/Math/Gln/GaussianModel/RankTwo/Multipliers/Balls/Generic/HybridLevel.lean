import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.SubmoduleLattice
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

noncomputable section
namespace RankTwoForms.Spot
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Tensor L] {k F : SubField Ω} (ψ : Spot k F L) (E : SubField Ω) {U T : Set Site} {A Y Y' C C' C₁ C₂ : Ω.Sub Unit}
  {u v q s ε t : ℝ} {J : ℕ}

def IsOffModuleSubsystem (C : Ω.Sub Unit) : Prop := E C ∧ F C ∧ On ψ.sitesᶜ C

def cost (u : ℝ) (A C : Ω.Sub Unit) : ℝ := (1 - rk C) / u + exc (ψ C) (ψ A)

def Coded (u q : ℝ) (J : ℕ) (A : Ω.Sub Unit) (s : ℝ) : Prop :=
  ∃ C : ℕ → Ω.Sub Unit, (∀ j, ψ.IsOffModuleSubsystem E (C j)) ∧ ∑ j ∈ range J, ψ.cost (u * q ^ (j + 1)) A (C j) ≤ s * (1 - rk A)

variable {ψ E}

namespace IsOffModuleSubsystem

theorem top : ψ.IsOffModuleSubsystem E ⊤ := ⟨Class.top _, Class.top _, Class.top _⟩

variable (c : ψ.IsOffModuleSubsystem E C) (c' : ψ.IsOffModuleSubsystem E C')
include c c'

theorem sup : ψ.IsOffModuleSubsystem E (C ⊔ C') := ⟨Class.sup _ c.1 c'.1, Class.sup _ c.2.1 c'.2.1, Class.sup _ c.2.2 c'.2.2⟩
theorem inf : ψ.IsOffModuleSubsystem E (C ⊓ C') := ⟨Class.inf _ c.1 c'.1, Class.inf _ c.2.1 c'.2.1, Class.inf _ c.2.2 c'.2.2⟩
theorem mono (l : C ≤ C') : ψ C ≤ ψ C' := ψ.spec.mono c.2 c'.2 l

theorem map_sup (e : E ≤ k) : ψ (C ⊔ C') = ψ C ⊔ ψ C' :=
  (ψ.const (e (c.sup c').1) (c.sup c').2.2).trans <| (ψ.base.map_sup (e c.1) (e c'.1)).trans (congrArg₂ _ (ψ.const (e c.1) c.2.2) (ψ.const (e c'.1) c'.2.2)).symm

theorem submodular (e : E ≤ k) (Z : L.Sub Unit) : exc (ψ (C ⊔ C')) Z + exc (ψ (C ⊓ C')) Z ≤ exc (ψ C) Z + exc (ψ C') Z := by
  grw [c.map_sup c' e, show ψ (C ⊓ C') ≤ ψ C ⊓ ψ C' from ψ.spec.inf_le c.2 c'.2]
  simpa using Hulls.excess_submodular₄ (ψ C) Z (ψ C') Z

end IsOffModuleSubsystem

theorem exists_best (e : E ≤ k) (p : 0 < u) (c : U.Countable) (d : Disjoint U ψ.sites) (a : F A) (o : On U A) :
    ∃ C, ψ.IsOffModuleSubsystem E C ∧ On U C ∧ ∀ C', ψ.IsOffModuleSubsystem E C' → ψ.cost u A C ≤ ψ.cost u A C' := by
  have h : Supermodular (ψ.IsOffModuleSubsystem E) fun C => -ψ.cost u A C := by
    refine ⟨⟨_, .top⟩, .sup, .inf, fun {X Y} x y => ?_, fun r => ?_, 0, fun X _ => neg_nonpos.2 ?_⟩
    · unfold cost; linear_combination x.submodular y e (ψ A) - rk_sup_add_inf X Y / u
    · have c : ContinuousOn (fun C : Ω.Sub Unit => ψ C) {C | ψ.IsOffModuleSubsystem E C} := ψ.spec.continuousOn.mono fun _ h => h.2
      have f : Continuous fun p : Ω.Sub Unit × L.Sub Unit => -((1 - rk p.1) / u + exc p.2 (ψ A)) := by fun_prop
      exact (f.comp_continuousOn (continuousOn_id.prodMk c)).preimage_isClosed_of_isClosed
        ((E.closed _).inter ((F.closed _).inter (On.closed _ _))) (isClosed_Ici (a := r))
    exact add_nonneg (div_nonneg (sub_nonneg.2 (rk_le_one _)) p.le) (exc_nonneg ..)
  have l := h.on_leastMax (c.union ψ.countable) fun g f X x => by
    have f' : ∀ s ∈ ψ.sites, g s = s := fun s m => f s (.inr m)
    have y : On ψ.sitesᶜ (perm g X) := by simpa [Set.image_compl_eq g.bijective, Site.image_of_fix f'] using On.image x.2.2 g
    have b := ψ.map_perm f' a (On.compl o d.symm)
    rw [On.fixed o fun s m => f s (.inl m)] at b
    refine ⟨⟨E.perm_mem g x.1, F.perm_mem g x.2.1, y⟩, le_of_eq ?_⟩
    have : exc (ψ (perm g X)) (ψ A) = exc (ψ X) (ψ A) := (congrArg₂ exc (ψ.map_perm f' x.2.1 x.2.2) b).trans (by simp)
    simp [cost, this]
  exact ⟨_, h.least.1, by sites [h.least.1.2.2], fun _ m => neg_le_neg_iff.1 (h.least.2 m)⟩

theorem best_le (e : E ≤ k) (p : 0 < u) (l : u < v) (c₁ : ψ.IsOffModuleSubsystem E C₁) (c₂ : ψ.IsOffModuleSubsystem E C₂) (h₁ : ψ.cost u A C₁ ≤ ψ.cost u A (C₁ ⊔ C₂))
    (h₂ : ψ.cost v A C₂ ≤ ψ.cost v A (C₁ ⊓ C₂)) : C₂ ≤ C₁ := by
  refine le_sup_right.trans (eq_of_le_of_rk_le le_sup_left (le_of_mul_le_mul_right ?_ (sub_pos.2 (inv_strictAnti₀ p l)))).ge
  unfold cost at h₁ h₂
  linear_combination h₁ + h₂ + c₁.submodular c₂ e (ψ A) - rk_sup_add_inf C₁ C₂ / v

theorem cost_excess_le_between_minimisers (e : E ≤ k) (p : 0 < u) (c : ψ.IsOffModuleSubsystem E C) (c₁ : ψ.IsOffModuleSubsystem E C₁) (c₂ : ψ.IsOffModuleSubsystem E C₂) (l : C₂ ≤ C₁) (h : ψ.cost u A C₂ ≤ ψ.cost u A (C ⊓ C₂))
    (y : ψ (A ⊔ Y) = ψ A ⊔ ψ Y) (y' : ψ (A ⊔ Y') = ψ A ⊔ ψ Y') (r : rk (ψ C₁ ⊔ ψ A ⊔ ψ Y) = rk (ψ C₁ ⊔ ψ A ⊔ ψ Y')) (r' : rk (ψ A ⊔ ψ Y) = rk (ψ A ⊔ ψ Y')) :
    ψ.cost u (A ⊔ Y) ((C ⊔ C₂) ⊓ C₁) ≤ ψ.cost u (A ⊔ Y') C + (1 - rk C₁) / u + (exc (ψ Y) (ψ C₂ ⊔ ψ A ⊔ ψ Y') - exc (ψ Y) (ψ C₁ ⊔ ψ A ⊔ ψ Y')) := by
  have d := (c.sup c₂).inf c₁
  have lo := c₂.mono d (le_inf le_sup_right l); have hi := d.mono c₁ inf_le_right; have m := (c.inf c₂).mono c₂ inf_le_right
  have a₁ := c.submodular c₂ e (ψ A ⊔ ψ Y')
  have a₂ : exc (ψ C₂) (ψ A ⊔ ψ Y' ⊔ ψ (C ⊓ C₂)) ≤ exc (ψ C₂) (ψ A ⊔ ψ (C ⊓ C₂)) := by gcongr; exact le_sup_left
  rw [Hulls.exc_sup_eq_sub_of_le m, Hulls.exc_sup_eq_sub_of_le m] at a₂
  simp only [cost, y, y'] at h ⊢
  have a₀ := excess_mono₃ (d.mono (c.sup c₂) inf_le_left) (le_refl (ψ A ⊔ ψ Y'))
  generalize ψ ((C ⊔ C₂) ⊓ C₁) = D at lo hi a₀ ⊢
  have a₃ : exc (ψ Y) (D ⊔ ψ A ⊔ ψ Y') ≤ exc (ψ Y) (ψ C₂ ⊔ ψ A ⊔ ψ Y') := by gcongr
  have a₄ : exc (ψ Y') (ψ C₁ ⊔ ψ A ⊔ ψ Y) ≤ exc (ψ Y') (D ⊔ ψ A ⊔ ψ Y) := by gcongr
  have b := div_le_div_of_nonneg_right (show 1 - rk ((C ⊔ C₂) ⊓ C₁) ≤ 1 - rk (C ⊔ C₂) + (1 - rk C₁) by
    linarith [rk_sup_add_inf (C ⊔ C₂) C₁, rk_le_one (C ⊔ C₂ ⊔ C₁)]) p.le
  have a₅ : exc D (ψ A ⊔ ψ Y) ≤ exc D (ψ A ⊔ ψ Y') + (exc (ψ Y) (ψ C₂ ⊔ ψ A ⊔ ψ Y') - exc (ψ Y) (ψ C₁ ⊔ ψ A ⊔ ψ Y')) := by
    simp only [exc] at a₃ a₄ ⊢
    simp only [sup_comm, sup_left_comm, sup_assoc] at a₃ a₄ r r' ⊢
    linarith
  linear_combination h + a₀ + a₁ + a₂ + a₅ + b - rk_sup_add_inf C C₂ / u

theorem Coded.step (h : ψ.Coded E u q J (A ⊔ Y') s) (e : E ≤ k) (u0 : 0 < u) (q1 : 1 < q) (c : U.Countable) (d : Disjoint U ψ.sites) (a : F A) (o : On U A) (y : F Y) (y' : F Y')
    (oy : On (U ∪ ψ.sites)ᶜ Y) (oy' : On (U ∪ ψ.sites)ᶜ Y') (r : rk Y' = rk Y) (l : exc (ψ Y) (ψ Y') + (q - 1)⁻¹ ≤ t * (1 - rk Y)) :
    ψ.Coded E u q J (A ⊔ Y) (s + t) := by
  obtain ⟨C, m, h⟩ := h
  have q0 : 0 < q := by positivity
  have q2 := sub_pos.2 q1; have oa := On.compl o d.symm; have a0 := sub_nonneg.2 (rk_le_one A)
  choose B b ob best using fun j : ℕ => exists_best (ψ := ψ) e (mul_pos u0 (pow_pos q0 j)) c d a o
  have ka := keeps_value (ψ := ψ) a oa o
  have kb (j) := (keeps_value (b j).2.1 (b j).2.2 (ob j)).sup ka
  have off {Y : Ω.Sub Unit} (oy : On (U ∪ ψ.sites)ᶜ Y) : On ψ.sitesᶜ Y := by sites
  have ind {Y : Ω.Sub Unit} (oy : On (U ∪ ψ.sites)ᶜ Y) : Indep A Y := by sites
  have sup {Y} (y : F Y) (oy : On (U ∪ ψ.sites)ᶜ Y) : ψ (A ⊔ Y) = ψ A ⊔ ψ Y :=
    ψ.spec.map_sup_of_rk ⟨a, oa⟩ ⟨y, off oy⟩ ((ind oy).rk_sup.trans_le (le_of_le_of_eq (by rw [rk_value a oa]; linarith) (ka.rk_sup y oy).symm))
  let φ (j) := exc (ψ Y) (ψ (B j) ⊔ ψ A ⊔ ψ Y') - ψ.cost (u * q ^ j) A (B j) / (q - 1)
  have key (j) : ψ.cost (u * q ^ (j + 1)) (A ⊔ Y) ((C j ⊔ B (j + 1)) ⊓ B j) ≤ ψ.cost (u * q ^ (j + 1)) (A ⊔ Y') (C j) + (φ (j + 1) - φ j) := by
    have le := best_le e (mul_pos u0 (pow_pos q0 j)) (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ q1 j.lt_succ_self) u0)
      (b j) (b (j + 1)) (best _ _ ((b _).sup (b _))) (best _ _ ((b _).inf (b _)))
    have a₁ := cost_excess_le_between_minimisers e (mul_pos u0 (pow_pos q0 _)) (m j) (b j) (b (j + 1)) le (best _ _ ((m _).inf (b _))) (sup y oy) (sup y' oy')
      (by rw [(kb j).rk_sup y oy, (kb j).rk_sup y' oy', r]) (by rw [ka.rk_sup y oy, ka.rk_sup y' oy', r])
    have a₂ : (1 - rk (B j)) / (u * q ^ (j + 1)) = (ψ.cost (u * q ^ j) A (B j) - ψ.cost (u * q ^ (j + 1)) A (B j)) / (q - 1) := by unfold cost; field_simp; ring
    simp only [φ]
    linear_combination a₁ + a₂ + best (j + 1) _ (b j) / (q - 1)
  refine ⟨_, fun j => ((m j).sup (b (j + 1))).inf (b j), (sum_le_sum fun j _ => key j).trans ?_⟩
  have ky {Y} (y : F Y) (oy : On (U ∪ ψ.sites)ᶜ Y) := keeps_value (ψ := ψ) y (off oy) oy
  have a₁ : exc (ψ Y) (ψ (B J) ⊔ ψ A ⊔ ψ Y') ≤ exc (ψ Y) (ψ Y') * (1 - rk A) := by
    rw [← (ky y oy).excess_sup_value_eq_mul_corank (ky y' oy') a (by sites)]; exact excess_mono₃ le_rfl (by order)
  have a₂ : ψ.cost (u * q ^ 0) A (B 0) ≤ 1 - rk A := (best 0 _ .top).trans (by
    have : ψ (⊤ : Ω.Sub Unit) = ⊤ := ψ.spec.map_top
    simp [cost, this, exc, rk_value a oa])
  have a₃ : 0 ≤ ψ.cost (u * q ^ J) A (B J) := add_nonneg (div_nonneg (sub_nonneg.2 (rk_le_one _)) (by positivity)) (exc_nonneg ..)
  rw [sum_add_distrib, sum_range_sub φ, (ind oy).rk_sup]
  rw [(ind oy').rk_sup, r] at h
  simp only [φ]
  linear_combination h + a₁ + (a₂ + a₃) / (q - 1) + exc_nonneg (ψ Y) (ψ (B 0) ⊔ ψ A ⊔ ψ Y') + (1 - rk A) * l

theorem Coded.steps {α : Type} {T : α → Set Site} {Y Y' : α → Ω.Sub Unit} (e : E ≤ k) (u0 : 0 < u) (q1 : 1 < q) (p : Pairwise fun i j => Disjoint (T i) (T j))
    (y : ∀ i, (T i).Countable ∧ Disjoint (T i) ψ.sites ∧ (F (Y i) ∧ On (T i) (Y i)) ∧ (F (Y' i) ∧ On (T i) (Y' i)) ∧ rk (Y' i) = rk (Y i) ∧
      exc (ψ (Y i)) (ψ (Y' i)) + (q - 1)⁻¹ ≤ t * (1 - rk (Y i))) {I : Finset α} (h : ψ.Coded E u q J (I.sup Y') s) : ψ.Coded E u q J (I.sup Y) (s + #I * t) := by
  classical
  choose c d y y' r l using y
  suffices ∀ I' ⊆ I, ψ.Coded E u q J ((I \ I').sup Y' ⊔ I'.sup Y) (s + #I' * t) by simpa using this I subset_rfl
  intro I'
  induction I' using Finset.induction with
  | empty => simpa
  | insert i I' n ih =>
    intro sub
    rw [insert_subset_iff] at sub
    replace ih := ih sub.2
    rw [show I \ I' = insert i (I \ insert i I') by grind, sup_insert, sup_assoc, sup_comm] at ih
    have o {Z : α → Ω.Sub Unit} {j} (z : On (T j) (Z j)) (m : j ∈ I.erase i) : On (⋃ j ∈ I.erase i, T j) (Z j) := On.mono z (Set.subset_biUnion_of_mem (u := T) m)
    have d' : Disjoint ((⋃ j ∈ I.erase i, T j) ∪ ψ.sites) (T i) :=
      Set.disjoint_union_left.2 ⟨Set.disjoint_iUnion₂_left.2 fun j m => p (ne_of_mem_erase m), (d i).symm⟩
    convert ih.step e u0 q1 (U := ⋃ j ∈ I.erase i, T j) ((I.erase i).countable_toSet.biUnion fun j _ => c j) (Set.disjoint_iUnion₂_left.2 fun j _ => d j)
      (Class.sup _ (Class.finsetSup _ fun j _ => (y' j).1) (Class.finsetSup _ fun j _ => (y j).1))
      (Class.sup _ (Class.finsetSup _ fun j _ => o (y' j).2 (by grind)) (Class.finsetSup _ fun j _ => o (y j).2 (by grind)))
      (y i).1 (y' i).1 (On.compl (y i).2 d') (On.compl (y' i).2 d') (r i) (l i) using 1
    · rw [sup_insert]; ac_rfl
    rw [card_insert_of_notMem n]; push_cast; ring

theorem cost_parameter_antitone_bound (p : 0 < u) (l : u ≤ v) : ψ.cost v A C ≤ ψ.cost u A C := by
  have := sub_nonneg.2 (rk_le_one C)
  unfold cost; gcongr

theorem IsOffModuleSubsystem.coded (c : ψ.IsOffModuleSubsystem E C) (p : 0 < u) (q1 : 1 < q) (h : ψ.cost u A C ≤ s * (1 - rk A)) : ψ.Coded E u q J A (J * s) :=
  ⟨_, fun _ => c, (sum_le_sum fun _ _ => (cost_parameter_antitone_bound p (le_mul_of_one_le_right p.le (one_le_pow₀ q1.le))).trans h).trans (by simp [mul_assoc])⟩

theorem Coded.exists_isOffModuleSubsystem (h : ψ.Coded E u q J A s) (p : 0 < u) (q1 : 1 < q) (j : 0 < J) (l : s ≤ J * t) :
    ∃ C, ψ.IsOffModuleSubsystem E C ∧ ψ.cost (u * q ^ J) A C ≤ t * (1 - rk A) := by
  obtain ⟨C, c, h⟩ := h
  obtain ⟨i, m, h⟩ := exists_le_of_sum_le (nonempty_range_iff.2 j.ne') (g := fun _ => t * (1 - rk A))
    (h.trans ((mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_le_one _))).trans (by simp [mul_assoc])))
  exact ⟨_, c i, (cost_parameter_antitone_bound (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q1.le (mem_range.1 m)) p.le)).trans h⟩

end RankTwoForms.Spot
