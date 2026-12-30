import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Algebra
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.SubsheafClassRules
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings
import Gln.GaussianModel.RankTwo.BaseChange.Functoriality
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub SubsystemClass

variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {S : Surf k} {K K' X Y : SubsystemClass (Fun k)} {P : Sys (Fun k)} {C C' D E N A : (Fun k).Sub Unit}

theorem IsNefLe.ofNef {α β : S.SystemClass₂} (h : ∀ ξ, Nef ξ → Surf.dot ξ α ≤ Surf.dot ξ β) : α ≼ β := ⟨Fin.forall_fin_two.2
  ⟨by simpa using h (Pi.single 1 1, 0) (S.nef_rulings (by simp)), by simpa using h (Pi.single 0 1, 0) (S.nef_rulings (by simp))⟩, h _⟩

theorem FixedSub.mul (x : S.FixedSub X) (y : S.FixedSub Y) : S.FixedSub (X * Y) := ⟨x.1.mul y.1, by simpa using x.2.mul y.2⟩
theorem FixedSub.add (x : S.FixedSub X) (y : S.FixedSub Y) : S.FixedSub (X + Y) := ⟨x.1.add y.1, by simpa using x.2.mul y.2⟩
theorem FixedSub.hamming (x : S.FixedSub X) (n r) : S.FixedSub (X.hamming n r) := ⟨x.1.hamming n r, by simpa using x.2.pow n⟩
theorem Fixed.ideal (p : S.Fixed P) : S.Ideal (full P) := ⟨⟨over_full.2 p.isOver, by simpa⟩, by simp [SubsystemClass.share, p.isOver.pos.ne']⟩
theorem Ideal.mul (x : S.Ideal X) (y : S.Ideal Y) : S.Ideal (X * Y) := ⟨x.1.mul y.1, by simp [x.2, y.2]⟩
theorem Ideal.pow (x : S.Ideal X) (n : ℕ) : S.Ideal (X ^ n) := ⟨⟨x.isOver.pow n, by simpa using x.whole.pow n⟩, by simp [x.2]⟩
theorem Ideal.add (x : S.Ideal X) (y : S.FixedSub Y) : S.Ideal (X + Y) := ⟨x.1.add y, by simp [x.isOver.share_add y.1, x.2]⟩
theorem Ideal.div_eq (x : S.Ideal X) : S.div X = S.cls X.whole - S.cls X.sub := by simp [div, x.share]

theorem FixedSub.fixed (x : S.FixedSub X) (p : 0 < X.share) : S.Fixed X.sub :=
  x.2.sub ⟨_, _, _, x.1.part, x.1.le, rfl, rfl⟩ ((div_pos_iff_of_pos_right x.1.whole.pos).1 p)

theorem Ideal.sub (x : S.Ideal X) : S.Fixed X.sub := x.fixed (x.2 ▸ one_pos)

theorem FixedSub.of_le (x : S.FixedSub (subsystemClassMk C N A)) (c : S.V.const C') (l : C' ≤ N) : S.FixedSub (subsystemClassMk C' N A) := ⟨x.1.of_le c l, by simpa using x.2⟩

theorem Ideal.mono (x : S.Ideal X) (y : S.FixedSub Y) (l : X ≤ Y) : S.Ideal Y := ⟨y, y.1.share_le_one.antisymm (x.2 ▸ share_mono l)⟩

theorem FixedSub.subsheaf (x : S.FixedSub (subsystemClassMk C N A)) : S.V.Subsheaf (C ⊓ A) := by
  obtain ⟨c, l, -⟩ := over_subsystemClassMk.1 x.1
  rw [← inf_of_le_left l, inf_assoc]
  exact Class.inf _ (subsheaf_const c) (fixed_sys.1 (whole_subsystemClassMk C N A ▸ x.2)).2.2.2

theorem FixedSub.div_poles (x : S.FixedSub (subsystemClassMk C N A)) : S.div (subsystemClassMk C N A) = S.cls (sys N A) - (exc N A)⁻¹ • S.poles (C ⊓ A) := by
  obtain ⟨c, -, -, a, -⟩ := over_subsystemClassMk.1 x.1
  simp [div, poles_kernel c a, smul_smul, div_eq_inv_mul]

@[simp] theorem div_full (P) : S.div (full P) = 0 := by
  by_cases p : S.Fixed P
  exacts [by simp [p.ideal.div_eq], by simp [div, cls_of_not p]]

theorem div_anti (x : S.FixedSub X) (y : S.FixedSub Y) (l : X ≤ Y) : S.div Y ≼ S.div X := by
  obtain ⟨C, C', N, A, l, rfl, rfl⟩ := l
  have c := (over_subsystemClassMk.1 x.1).1
  refine ((poles_inf_le (subsheaf_const c) y.subsheaf).smul (inv_nonneg.2 (exc_nonneg N A))).congr ?_
  simp [x.div_poles, y.div_poles, poles_const c, ← inf_assoc, l]

theorem div_nonneg (x : S.FixedSub X) : 0 ≼ S.div X := by simpa using div_anti x x.2.ideal.1 x.1.le_full

theorem div_submodular' (c : S.FixedSub (subsystemClassMk C N A)) (c' : S.FixedSub (subsystemClassMk C' N A)) (h : exc C A + exc C' A ≤ exc (C ⊔ C') A + exc (C ⊓ C') A) :
    S.div (subsystemClassMk C N A) + S.div (subsystemClassMk C' N A) ≼ S.div (subsystemClassMk (C ⊔ C') N A) + S.div (subsystemClassMk (C ⊓ C') N A) := by
  have e : C ⊓ A ⊔ C' ⊓ A = (C ⊔ C') ⊓ A := eq_of_le_of_rk_le (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) (by
    have := rk_sup_add_inf (C ⊓ A) (C' ⊓ A)
    simp only [← inf_inf_distrib_right, excess_eq_rank_sub_rank_inf₂] at this h
    linarith [rk_sup_add_inf C C'])
  refine ((poles_submodular c.subsheaf c'.subsheaf).smul (inv_nonneg.2 (exc_nonneg N A))).congr ?_
  rw [c.div_poles, c'.div_poles, FixedSub.div_poles ⟨c.1.sup c'.1, by simpa using c.2⟩, FixedSub.div_poles ⟨c.1.inf c'.1, by simpa using c.2⟩, e, ← inf_inf_distrib_right]
  module

theorem div_submodular (x : S.Ideal (subsystemClassMk (C ⊓ C') N A)) (c : S.FixedSub (subsystemClassMk C N A)) (c' : S.FixedSub (subsystemClassMk C' N A)) :
    S.div (subsystemClassMk C N A) + S.div (subsystemClassMk C' N A) ≼ S.div (subsystemClassMk (C ⊔ C') N A) + S.div (subsystemClassMk (C ⊓ C') N A) :=
  div_submodular' c c' (add_le_add (excess_mono₃ le_sup_left le_rfl) ((excess_mono₃ (over_subsystemClassMk.1 c'.1).2.1 le_rfl).trans (eq_of_div_eq_one (by simpa using x.2)).ge))

theorem div_submodular_of_le (d : S.Ideal (subsystemClassMk D N A)) (c : S.FixedSub (subsystemClassMk C N A)) (c' : S.FixedSub (subsystemClassMk C' N A)) (e : S.FixedSub (subsystemClassMk E N A))
    (l : D ≤ C ⊓ C') (l' : E ≤ C ⊔ C') : S.div (subsystemClassMk C N A) + S.div (subsystemClassMk C' N A) ≼ S.div (subsystemClassMk E N A) + S.div (subsystemClassMk D N A) :=
  have i : S.FixedSub (subsystemClassMk (C ⊓ C') N A) := ⟨c.1.inf c'.1, by simpa using c.2⟩
  (div_submodular (d.mono i (subsystemClassMk_le l)) c c').trans
    ((div_anti e ⟨c.1.sup c'.1, by simpa using c.2⟩ (subsystemClassMk_le l')).add (div_anti d.1 i (subsystemClassMk_le l)))

theorem div_le_div_sup (x : S.Ideal (subsystemClassMk C N A)) (c : S.FixedSub (subsystemClassMk C' N A)) (h : exc (C ⊓ C') A = exc C' A) :
    S.div (subsystemClassMk C N A) ≼ S.div (subsystemClassMk (C ⊔ C') N A) + (exc C' A / exc N A) • S.cls (sys C' A) := by
  refine ((div_submodular' x.1 c (add_le_add (excess_mono₃ le_sup_left le_rfl) h.ge)).add
    ((nef_cls (subsystemClassMk (C ⊓ C') N A).sub).smul (subsystemClassMk (C ⊓ C') N A).share_nonneg).nonneg).congr ?_
  simp only [div, share_subsys, sub_subsystemClassMk, whole_subsystemClassMk]; module

theorem FixedSub.exists_complete {R : Set Site} (x : S.FixedSub (subsystemClassMk C N A)) (r : R.Countable) (c : On Rᶜ C) (n : On Rᶜ N) (a : On Rᶜ A) :
    ∃ G, S.V.const G ∧ On Rᶜ G ∧ rk G = exc N A - exc C A ∧ S.Ideal (subsystemClassMk (C ⊔ G) N A) ∧ S.div (subsystemClassMk (C ⊔ G) N A) = S.div (subsystemClassMk C N A) := by
  obtain ⟨kc, l, kn, fa, p⟩ := over_subsystemClassMk.1 x.1
  obtain ⟨G, g, o, m, e, e'⟩ : ∃ G, S.V.const G ∧ On Rᶜ G ∧ G ≤ N ∧ rk G = exc N (A ⊔ C) ∧ (A ⊔ C) ⊓ G = ⊥ := by
    obtain ⟨G, g, m, b, -, e⟩ := S.rich.exists_compl_in (X := A ⊔ C) (Nullstellensatz.Constants.le_baseConstants_of_swaps S.V.swaps (Class.sup _ fa (S.V.le kc))) kn
    obtain ⟨q, f, o⟩ := exists_perm_off_family r (X := ![A ⊔ C, N]) (Fin.forall_fin_two.2 ⟨Class.sup _ a c, n⟩) fun _ : Unit => G
    have f₀ : perm q (A ⊔ C) = A ⊔ C := f 0
    exact ⟨perm q G, by simpa, o (), ((perm q).mono m).trans (f 1).le, by simpa, by rw [← f₀, ← Hom.map_inf, b]; simp⟩
  have s : exc (C ⊔ G) A = exc C A + rk G := by rw [sup_comm, Hulls.excess_sup_eq_add₅, excess_eq_rank_sub_rank_inf₂ G, inf_comm, e']; simp
  rw [Hulls.exc_sup_eq_sub_of_le l] at e
  have y := x.of_le (Class.sup _ kc g) (sup_le l m)
  refine ⟨G, g, o, e, ⟨y, by simp [s, e, p.ne']⟩, ?_⟩
  rw [x.div_poles, y.div_poles, eq_of_le_of_rk_le (inf_le_inf_right A (le_sup_left : C ≤ C ⊔ G))]
  simp only [excess_eq_rank_sub_rank_inf₂] at s
  linarith [rk_sup_le C G]

theorem FixedSub.complete_spec (x : S.FixedSub X) : X ≤ S.complete X ∧ S.Ideal (S.complete X) ∧ S.div (S.complete X) = S.div X := by
  unfold complete
  refine Classical.epsilon_spec (p := fun Y => X ≤ Y ∧ S.Ideal Y ∧ S.div Y = S.div X) ?_
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨G, -, -, -, h⟩ := x.exists_complete Set.countable_empty (by simp) (by simp) (by simp)
  exact ⟨_, subsystemClassMk_le le_sup_left, h⟩

theorem FixedSub.le_complete (x : S.FixedSub X) : X ≤ S.complete X := x.complete_spec.1
theorem FixedSub.ideal (x : S.FixedSub X) : S.Ideal (S.complete X) := x.complete_spec.2.1
theorem FixedSub.div_complete (x : S.FixedSub X) : S.div (S.complete X) = S.div X := x.complete_spec.2.2

theorem div_mul (x : S.Ideal X) (y : S.Ideal Y) : S.div (X * Y) = S.div X + S.div Y := by
  rw [(x.mul y).div_eq, x.div_eq, y.div_eq, whole_mul, SubsystemClass.sub_mul, cls_mul x.whole y.whole, cls_mul x.sub y.sub]; abel

theorem div_pow (x : S.Ideal X) (n : ℕ) : S.div (X ^ n) = (n : ℝ) • S.div X := by
  rw [(x.pow n).div_eq, x.div_eq, whole_pow, SubsystemClass.sub_pow, cls_pow x.whole, cls_pow x.sub, smul_sub]

theorem div_mul_full (x : S.Ideal X) (p : S.Fixed P) : S.div (X * full P) = S.div X := by simp [div_mul x p.ideal]

theorem div_add_le (h : S.Ideal K) (x : S.FixedSub X) : S.div (K + X) ≼ S.div K := by
  rw [← div_mul_full h x.2]
  refine div_anti (h.1.mul x.2.ideal.1) (h.1.add x) ?_
  obtain ⟨C, N, A, C', N', A', T, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair K X
  rw [whole_subsystemClassMk, full_sys, subsystemClassMk_mul c n a n' n' a', subsystemClassMk_add c n a c' n' a']
  exact subsystemClassMk_le le_sup_left

theorem localShare_nonneg (h : S.Ideal K) (x : S.FixedSub X) : 0 ≼ S.localShare K X := (div_add_le h x).congr (by simp [localShare])

theorem localShare_le_div (h : S.Ideal K) (x : S.FixedSub X) : S.localShare K X ≼ S.div K := (div_nonneg (h.1.add x)).congr (by simp [localShare])

theorem localShare_mul_mul (h : S.Ideal K) (h' : S.Ideal K') (x : S.FixedSub X) (y : S.FixedSub Y) :
    S.localShare (K * K') (X * Y) ≼ S.localShare K X + S.localShare K' Y := by
  refine (div_anti ((h.mul h').1.add (x.mul y)) ((h.add x).mul (h'.add y)).1 ?_).congr
    (by simp only [localShare, div_mul h h', div_mul (h.add x) (h'.add y)]; abel)
  clear h h' x y
  obtain ⟨C₁, N₁, A₁, T₁, t₁, -, c₁, n₁, a₁, rfl⟩ := K.exists_off Set.countable_empty
  obtain ⟨C₂, N₂, A₂, T₂, t₂, _, c₂, n₂, a₂, rfl⟩ := K'.exists_off t₁
  obtain ⟨C₃, N₃, A₃, T₃, t₃, _, c₃, n₃, a₃, rfl⟩ := X.exists_off (t₁.union t₂)
  obtain ⟨C₄, N₄, A₄, T₄, -, _, _, _, _, rfl⟩ := Y.exists_off ((t₁.union t₂).union t₃)
  rw [subsystemClassMk_mul c₁ n₁ a₁, subsystemClassMk_mul c₃ n₃ a₃, subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_add c₂ n₂ a₂, subsystemClassMk_add (S := T₁ ∪ T₂), subsystemClassMk_mul (S := T₁ ∪ T₃),
    inf_inf_inf_comm N₁ N₃, sup_sup_sup_comm A₁ A₃]
  · exact subsystemClassMk_le (by rw [inf_inf_inf_comm C₁, inf_inf_inf_comm N₁]; exact sup_le (inf_le_inf le_sup_left le_sup_left) (inf_le_inf le_sup_right le_sup_right))
  all_goals sites

theorem localShare_mul_le (h : S.Ideal K) (h' : S.Ideal K') (x : S.FixedSub X) :
    S.localShare (K * K') X ≼ S.localShare K X + S.localShare K' X + S.div (K + K') := by
  suffices ∃ C C' D E N A, (K + X) * full K'.whole = subsystemClassMk C N A ∧ (K' + X) * full K.whole = subsystemClassMk C' N A ∧ K * K' + X = subsystemClassMk D N A ∧
      (K + K') * full X.whole = subsystemClassMk E N A ∧ D ≤ C ⊓ C' ∧ E ≤ C ⊔ C' by
    obtain ⟨C, C', D, E, N, A, c, c', d, e, l, l'⟩ := this
    refine (div_submodular_of_le (d ▸ (h.mul h').add x) (c ▸ (h.1.add x).mul h'.whole.ideal.1) (c' ▸ (h'.1.add x).mul h.whole.ideal.1)
      (e ▸ (h.1.add h'.1).mul x.2.ideal.1) l l').congr ?_
    simp only [← c, ← c', ← d, ← e, localShare, div_mul h h', div_mul_full (h.add x) h'.whole, div_mul_full (h'.add x) h.whole, div_mul_full (h.add h'.1) x.2]
    abel
  replace h := h.isOver; replace h' := h'.isOver
  obtain ⟨C₁, N₁, A₁, T₁, t₁, -, c₁, n₁, a₁, rfl⟩ := K.exists_off Set.countable_empty
  obtain ⟨C₂, N₂, A₂, T₂, t₂, _, c₂, n₂, a₂, rfl⟩ := K'.exists_off t₁
  obtain ⟨C₃, N₃, A₃, T₃, -, _, _, _, _, rfl⟩ := X.exists_off (t₁.union t₂)
  have l₁ := (over_subsystemClassMk.1 h).2.1; have l₂ := (over_subsystemClassMk.1 h').2.1
  simp only [whole_subsystemClassMk, full_sys]
  refine ⟨C₁ ⊓ N₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, N₁ ⊓ C₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, C₁ ⊓ C₂ ⊓ N₃ ⊔ N₁ ⊓ N₂ ⊓ C₃, C₁ ⊓ N₂ ⊓ N₃ ⊔ N₁ ⊓ C₂ ⊓ N₃, N₁ ⊓ N₂ ⊓ N₃, A₁ ⊔ A₂ ⊔ A₃, ?_, ?_, ?_, ?_,
    le_inf (by gcongr) (by gcongr), sup_le_sup le_sup_left le_sup_left⟩
  · rw [subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_mul (S := T₂ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites
  · rw [subsystemClassMk_add c₂ n₂ a₂, subsystemClassMk_mul (S := T₁ᶜ), Indep.sup_inf]; ac_rfl; all_goals sites
  · rw [subsystemClassMk_mul c₁ n₁ a₁, subsystemClassMk_add (S := T₃ᶜ)] <;> sites
  · rw [subsystemClassMk_add c₁ n₁ a₁, subsystemClassMk_mul (S := T₃ᶜ), Indep.sup_inf] <;> sites

theorem localShare_anti (h : S.Ideal K) (h' : S.Ideal K') (l : K ≤ K') (x : S.FixedSub X) : S.localShare K' X ≼ S.localShare K X := by
  suffices S.div (K' * full X.whole) + S.div (K + X) ≼ S.div (K' + X) + S.div (K * full X.whole) from
    this.congr (by simp only [localShare, div_mul_full h x.2, div_mul_full h' x.2]; abel)
  have p := h.mul x.2.ideal; have q := h'.1.mul x.2.ideal.1; have r := h.1.add x; have s := h'.1.add x
  obtain ⟨C, D, N, A, T, t, -, ⟨c, d, n, a⟩, m, rfl, rfl⟩ := exists_off_of_le l Set.countable_empty
  obtain ⟨C', N', A', T', -, e, c', n', a', rfl⟩ := X.exists_off t
  simp only [whole_subsystemClassMk, full_sys, subsystemClassMk_mul (S := T), subsystemClassMk_add (S := T), c, d, n, a, On.compl c' e, On.compl n' e, On.compl a' e] at p q r s ⊢
  exact div_submodular_of_le p q r s (le_inf (inf_le_inf_right _ m) le_sup_left) (sup_le_sup_left le_sup_right _)

theorem _root_.RankTwoForms.Balls.sysMap_eq (f : SitedFieldEmbedding k k') (P) : (Fun.map f).sysMap P = Fun.sys f.toPoint P := by
  have e (Y : (Fun k).Sub Unit) : Fun.map f Y = Fun.point f.toPoint Y := by obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; simp
  exact congrArg₂ sys (e _) (e _)

namespace IsChange
variable {T : Surf k'} {f : SitedFieldEmbedding k k'} (h : S.IsChange T f)
include h

theorem overSub (x : X.Over S.V.const S.V.field) : ((Fun.map f).subsystemMap X).Over T.V.const T.V.field := by
  obtain ⟨⟨_, c, a, -⟩, rfl⟩ := h
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨kc, l, kn, fa, p⟩ := over_subsystemClassMk.1 x
  rw [SitedFieldEmbedding.subsystemMap_subsys, over_subsystemClassMk]
  exact ⟨c kc, by simpa, c kn, a fa, by simpa⟩

theorem fixedSub (x : S.FixedSub X) : T.FixedSub ((Fun.map f).subsystemMap X) := ⟨h.overSub x.1, by rw [SitedFieldEmbedding.whole_subsystemMap, Balls.sysMap_eq]; exact h.fixed x.2⟩

theorem ideal (x : S.Ideal X) : T.Ideal ((Fun.map f).subsystemMap X) := ⟨h.fixedSub x.1, by simpa using x.2⟩

theorem cl_div (x : S.FixedSub X) : h.cl (S.div X) = T.div ((Fun.map f).subsystemMap X) := by
  simp only [div, map_sub, map_smul, h.cl_cls x.2, SitedFieldEmbedding.share_subsystemMap, SitedFieldEmbedding.whole_subsystemMap, SitedFieldEmbedding.sub_subsystemMap, Balls.sysMap_eq]
  obtain p | p := X.sub.rank_nonneg.eq_or_lt
  · simp only [share, ← p, zero_div, zero_smul]
  · rw [h.cl_cls (X := X.sub) (x.2.sub ⟨_, _, _, x.1.part, x.1.le, rfl, rfl⟩ p)]

end IsChange
end RankTwoForms.Surf
