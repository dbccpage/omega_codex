import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

namespace Maass.Petridis
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Hulls

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {N A P J X Y M : Ω.Sub Unit} {S U : Set Site} {t t' : ℝ}

theorem exists_sub_off {K : Sys Ω} (h : K.IsSub k (sys N A)) (u : U.Countable) (n : On Uᶜ N) (a : On Uᶜ A) :
    ∃ C, k C ∧ C ≤ N ∧ On Uᶜ C ∧ sys C A = K := by
  obtain ⟨C, N', A', c, l, rfl, e⟩ := h
  obtain ⟨g, p, q⟩ := sys_eq_iff.1 e
  obtain ⟨f, x, y⟩ := exists_perm_off_family (X := ![N, A]) u (by simp [Fin.forall_fin_two, n, a]) fun _ : Unit => perm g C
  refine ⟨perm f (perm g C), by simpa, ?_, y (), ?_⟩
  · rw [← show perm f N = N from x 0, ← p]; simpa
  · rw [← show perm f A = A from x 1, ← q]; simp

def IsAdmissibleSubspace (k : SubField Ω) (U : Set Site) (N X : Ω.Sub Unit) : Prop := k X ∧ On Uᶜ X ∧ X ≤ N

noncomputable def scaledRankSubExcess (t : ℝ) (P J X : Ω.Sub Unit) : ℝ := t * rk X - exc (X ⊓ P) J

theorem supermodular_petridis_function (k : SubField Ω) (p : On U P) (t : ℝ) (N J : Ω.Sub Unit) : Supermodular (IsAdmissibleSubspace k U N) (scaledRankSubExcess t P J) where
  nonempty := ⟨⊥, Class.bot _, Class.bot _, bot_le⟩
  sup x y := ⟨Class.sup _ x.1 y.1, Class.sup _ x.2.1 y.2.1, sup_le x.2.2 y.2.2⟩
  inf x y := ⟨k.inf x.1 y.1, Class.inf _ x.2.1 y.2.1, inf_le_left.trans x.2.2⟩
  add_le {X Y} x y := by
    have h := excess_submodular₄ (X ⊓ P) J (Y ⊓ P) J
    rw [sup_idem, inf_idem, ← inf_inf_distrib_right, ← (On.indep_compl p x.2.1).symm.sup_inf (On.indep_compl p y.2.1).symm] at h
    unfold scaledRankSubExcess
    linear_combination h - t * rk_sup_add_inf X Y
  closed c := ((k.closed Unit).inter ((On.closed _ Unit).inter isClosed_Iic)).inter (isClosed_le (g := scaledRankSubExcess t P J) continuous_const (by unfold scaledRankSubExcess; fun_prop))
  bounded := ⟨|t|, fun X _ => by
    unfold scaledRankSubExcess
    nlinarith [exc_nonneg (X ⊓ P) J, rk_nonneg X, rk_le_one X, le_abs_self t, abs_nonneg t]⟩

variable [Complete Ω]

theorem exists_best (k : SubField Ω) (s : S.Countable) (u : U.Countable) (n : On S N) (p : On U P) (j : On (S ∪ U) J) (t : ℝ) :
    ∃ X, On S X ∧ IsMaximiser (IsAdmissibleSubspace k U N) (scaledRankSubExcess t P J) X := by
  have h := supermodular_petridis_function k p t N J
  refine ⟨_, ?_, h.least⟩
  have a := h.least.mem.2.1
  have b := h.on_leastMax (s.union u) fun g f X x => by
    have f' : ∀ s ∈ U, g s = s := fun s m => f s (.inr m)
    refine ⟨⟨k.perm_mem g x.1, ?_, ?_⟩, le_of_eq ?_⟩
    · simpa only [Equiv.image_compl, Site.image_of_fix f'] using On.image x.2.1 g
    · rw [← On.fixed n fun s m => f s (.inl m)]; simpa using x.2.2
    · conv_rhs => rw [← On.fixed p f', ← On.fixed j f, scaledRankSubExcess, ← Hom.map_inf]
      simp [scaledRankSubExcess, -Hom.map_inf]
  clear h
  sites

theorem petridis (r : k.Rich) (s : S.Countable) (u : U.Countable) (p : On U P) (j : On (S ∪ U) J) (x : On S X)
    (h : IsMaximiser (IsAdmissibleSubspace k U N) (scaledRankSubExcess t P J) X) (c : k M) (m : On (S ∪ U)ᶜ M) (y : IsAdmissibleSubspace k U (X ⊓ M) Y) :
    exc (X ⊓ M ⊓ P) (J ⊔ Y ⊓ P) ≤ t * (rk (X ⊓ M) - rk Y) := by
  obtain ⟨C, c', m', i⟩ := r.exists_isCompl_off (le_baseConstantPart c) (s.union u) m
  have e {M} (m : On (S ∪ U)ᶜ M) : scaledRankSubExcess t P J (X ⊓ M) = scaledRankSubExcess t P J X * rk M := by
    have a : Indep X M := by sites
    have b : Indep (X ⊓ P) M := by sites
    have c : Indep (X ⊓ P ⊓ J) M := by sites
    simp only [scaledRankSubExcess, excess_eq_rank_sub_rank_inf₂, inf_right_comm _ M, a.rk_inf, b.rk_inf, c.rk_inf]
    ring
  have sm := supermodular_petridis_function k p t N J
  have y' : IsAdmissibleSubspace k U N Y := ⟨y.1, y.2.1, y.2.2.trans (inf_le_left.trans h.mem.2.2)⟩
  have z : IsAdmissibleSubspace k U N (X ⊓ C) := ⟨k.inf h.mem.1 c', by sites [h.mem.2.1], inf_le_left.trans h.mem.2.2⟩
  have a := sm.add_le y' z
  have b := h.le (sm.sup y' z)
  have d := rk_sup_add_inf M C
  rw [(i.disjoint.mono (y.2.2.trans inf_le_right) inf_le_right).eq_bot, e m', show scaledRankSubExcess t P J ⊥ = 0 by simp [scaledRankSubExcess, rk_bot]] at a
  rw [i.sup_eq_top, i.inf_eq_bot] at d
  have : scaledRankSubExcess t P J Y ≤ scaledRankSubExcess t P J (X ⊓ M) := by
    rw [e m, show rk M = 1 - rk C by simp [rk_bot] at d; linarith]; linarith
  rw [exc_sup_eq_sub_of_le (inf_le_inf_right P y.2.2)]
  unfold scaledRankSubExcess at this
  linarith

def Tame (k : SubField Ω) (V : Sys Ω) (z t : ℝ) (X : Sys Ω) : Prop := ∀ M Y : Sys Ω, M.Over k ⊤ → Y.IsSub k (X * M) → ∀ Λ, 0 ≤ Λ →
  (X * M * V).rank * (X * M * V).hull k Λ ≤ (Y * V).rank * (Y * V).hull k Λ + Λ * (z * M.rank) + t * ((X * M).size - Y.size)

omit [Complete Ω] in
theorem rank_mul_hull (n : k N) {Λ : ℝ} (l : 0 ≤ Λ) : (sys N A).rank * (sys N A).hull k Λ = rawHull k Λ N A := by
  rw [Sys.hull_sys, Sys.rank_sys]
  exact mul_div_cancel_of_imp' fun e => unnormalisedHull_eq_zero n l (excess_eq_zero₂.1 e)

theorem tame_of_best {B : Ω.Sub Unit} (r : k.Rich) (s : S.Countable) (u : U.Countable) (d : Disjoint S U) (a : On S A) (p : On U P) (b : On U B)
    (j : On (S ∪ U) J) (kp : k P) (kj : k J) (x : On S X) (h : IsMaximiser (IsAdmissibleSubspace k U N) (scaledRankSubExcess t P J) X) :
    Tame k (sys P B) (exc J (A ⊔ B)) t (sys X A) := by
  intro M Y o y Λ l
  obtain ⟨M, C, W, -, w, m, c, rfl⟩ := M.exists_off (s.union u)
  have km := (Sys.over_sys.1 o).1
  rw [sys_mul (N' := M) (A' := C) x a (by sites) (by sites)] at y ⊢
  have xm : On Uᶜ (X ⊓ M) := by sites
  have ac : On Uᶜ (A ⊔ C) := by sites
  obtain ⟨Y, ky, le, oy, rfl⟩ := exists_sub_off y u xm ac
  rw [sys_mul_of_disjoint disjoint_compl_left xm ac p b, sys_mul_of_disjoint disjoint_compl_left oy ac p b,
    rank_mul_hull (k.inf (k.inf h.mem.1 km) kp) l, rank_mul_hull (k.inf ky kp) l, Sys.rank_sys, Sys.size_sys, Sys.size_sys]
  have h₁ := petridis r s u p j x h km (On.compl m w) ⟨ky, oy, le⟩
  have h₂ := rawHull_le_add_excess (k := k) l (X ⊓ M ⊓ P) (Y ⊓ P ⊔ J ⊓ M) (A ⊔ C ⊔ B)
  have h₃ := unnormalisedHull_sup_le (k := k) l (Y ⊓ P) (J ⊓ M) (A ⊔ C ⊔ B)
  have h₄ := unnormalisedHull_le_mul (A := A ⊔ B ⊔ C) (k.inf kj km) l
  rw [excess_inf_sup_of_on_compl₂ j (by sites) (On.compl m w) (On.compl c w), sup_right_comm] at h₄
  have e : exc (X ⊓ M ⊓ P) (Y ⊓ P ⊔ J ⊓ M) = exc (X ⊓ M ⊓ P) (J ⊔ Y ⊓ P) := by
    rw [← sup_inf_assoc_of_le _ (inf_le_left.trans (le.trans inf_le_right)), inf_comm (_ ⊔ J), excess_inf_right_of_le₂ (inf_le_left.trans inf_le_right), sup_comm]
  linarith

theorem exists_tame {T V K : Sys Ω} (r : k.Rich) (o : T.Over k ⊤) (v : V.Over k ⊤) (h : K.IsSub k (T * V)) (t t' : ℝ) :
    ∃ X X' : Sys Ω, X.IsSub k T ∧ X'.IsSub k T ∧ Tame k V K.rank t X ∧ Tame k V K.rank t' X' ∧
      t * (T.size - X.size) + (t' - t) * (T.size - X'.size) ≤ (T * V).size - K.size := by
  obtain ⟨P, B, N, A, U, u, p, b, n, a, rfl, rfl⟩ := Sys.exists_pair V T
  rw [sys_mul_of_disjoint disjoint_compl_left n a p b] at h ⊢
  obtain ⟨J, kj, le, -, rfl⟩ := exists_sub_off h Set.countable_empty (by simp) (by simp)
  obtain ⟨W, w, n₁, a₁, j₁⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and (eventually_on J)))
  have s : (W ∩ Uᶜ).Countable := w.mono Set.inter_subset_left
  have d : Disjoint (W ∩ Uᶜ) U := disjoint_compl_left.mono_left Set.inter_subset_right
  have j : On (W ∩ Uᶜ ∪ U) J := On.mono j₁ (by grind)
  choose X x m using exists_best k s u (On.inter n₁ n) p j
  have sub (t) : (sys (X t) A).IsSub k (sys N A) := ⟨_, _, _, (m t).mem.1, (m t).mem.2.2, rfl, rfl⟩
  have tame (t) := tame_of_best r s u d (On.inter a₁ a) p b j (Sys.over_sys.1 v).1 kj (x t) (m t)
  rw [Sys.rank_sys]
  refine ⟨_, _, sub t, sub t', tame t, tame t', ?_⟩
  have h₁ := (m t).le (m t').mem
  have h₂ := (m t').le (Y := N) ⟨(Sys.over_sys.1 o).1, n, le_rfl⟩
  simp only [scaledRankSubExcess, Sys.size_sys, excess_of_ge₂ le] at h₁ h₂ ⊢
  linarith [exc_nonneg (X t ⊓ P) J]

end Maass.Petridis
