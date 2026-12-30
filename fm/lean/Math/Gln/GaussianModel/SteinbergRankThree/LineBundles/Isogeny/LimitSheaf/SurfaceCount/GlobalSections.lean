import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.LineCodimensionCost
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.ThetaFunctions.Determinant
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Planes
open Module Matrix Finset
open scoped UpperHalfPlane
variable {τ : Bool → ℍ} {ι : Type} {P Q : Submodule ℚ ℂ}

theorem exists_sections (q : Pair ι) (A : Twist) (r : 0 < A.1 .row) (c : 0 < A.1 .col) (d : 0 ≤ A.1 .diag) (h : q.f ≠ q.f' → A.1 .diag = 0) :
    ∃ E ≤ sections τ q A, FiniteDimensional ℂ E ∧ finrank ℂ E = vol A.1 := by
  let l := LinearMap.funLeft ℂ ℂ fun w : ℂ × ℂ => ![w.1, w.2]
  suffices ∃ E ≤ (sections τ q A).comap l, finrank ℂ E = vol A.1 by
    obtain ⟨E, k, e⟩ := this
    have : FiniteDimensional ℂ E := .of_finrank_pos (by zify; rw [e, vol]; positivity)
    refine ⟨_, Submodule.map_le_iff_le_comap.2 k, inferInstance, ?_⟩
    rw [← e, (E.equivMapOfInjective l (LinearMap.funLeft_injective_of_surjective _ _ _ (finTwoArrowEquiv ℂ).symm.surjective)).finrank_eq]
  by_cases e : q.f = q.f'
  · refine ⟨ThetaFunctionSpace (τ q.f) !![deg .row A.1, -A.1 .diag; -A.1 .diag, deg .col A.1] ![A.2.1, A.2.2], fun g m κ _ b => ?_, ?_⟩
    · convert ThetaFunctionSpace.line m (three ![0, b] ![b, 0] ![b, 0] κ) (three ![1, 0] ![0, 1] ![1, 1] κ) using 2
      · cases κ <;> simp [flavour, e]
      · cases κ <;> simp [deg, dotProduct, mulVec]
      · cases κ <;> simp [tw, lineTwist, deg] <;> ring
      · exact congrArg g (by cases κ <;> simp [funext_iff, pt, add_comm, vecHead, vecTail])
    rw [finrank_thetaSections_eq_det]
    · simp [vol, deg]; ring
    refine .of_dotProduct_mulVec_pos (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun x n => ?_
    have : 0 < A.1 .col * x 0 ^ 2 + A.1 .row * x 1 ^ 2 + A.1 .diag * (x 0 - x 1) ^ 2 := by
      obtain n | n : x 0 ≠ 0 ∨ x 1 ≠ 0 := Fin.exists_fin_two.1 (Function.ne_iff.1 n) <;> positivity
    simp [dotProduct, mulVec, deg]; linarith
  have z := h e
  let n := ![(A.1 .col).toNat, (A.1 .row).toNat]
  have this (i) : NeZero (n i) := ⟨by fin_cases i <;> simpa [n]⟩
  refine ⟨Axial ![τ q.f, τ q.f'] (diagonal fun i => n i) ![A.2.1, A.2.2], fun g m κ v b => ?_, ?_⟩
  · convert Axial.line m (i := three 0 1 0 κ) (d := n (three 0 1 0 κ)) (by simp) ![b, b] using 2
    · cases κ <;> rfl
    · cases κ <;> simp [deg, n, z, r.le, c.le, e] at v ⊢
    · cases κ <;> simp [tw, z, e, mulVec_diagonal] at v ⊢
    · exact congrArg g (by cases κ <;> simp [funext_iff, pt, e] at v ⊢)
  rw [Axial.finrank_diagonal]; simp [vol, n, z, r.le, c.le, mul_comm]

variable {R H V : Type} [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H]
  [AddCommGroup V] [Module ℂ V] [Fintype ι] {N : Numbers ι} (X : Surface τ ι P Q) (S : Stage R H τ N Q)

def Surface.Twisted (Φ : ℂ × ℂ → V) : Prop :=
  ∀ κ, Valid X.q κ → ∀ b, Automorphic (τ (flavour X.q κ)) (deg κ X.twist.1) (tw κ b X.twist) fun y => Φ (pt κ b y)

theorem Surface.Good.exists_eq {X : Surface τ ι P Q} {L} (g : X.Good L) : ∃ m l k : ℕ, m + 1 < 2 * X.T ∧ l + 1 < 2 * X.T ∧ k < 2 * X.T ∧
    (k ≠ 0 → X.q.f = X.q.f') ∧ X.total L = three (#X.p.Z + m + 1 : ℤ) (#X.p.Y + l + 1) k := by
  have a := abs_lt.1 (g .row)
  have b := abs_lt.1 (g .col)
  have c := abs_lt.1 (g .diag)
  have d (e : X.q.f ≠ X.q.f') : (ofBundle X.q X.p.x L).1 .diag = 0 := by simp [ofBundle, coef, e]
  refine ⟨(X.total L .row - #X.p.Z - 1).toNat, (X.total L .col - #X.p.Y - 1).toNat, (X.total L .diag).toNat, ?_, ?_, ?_, ?_, funext (Kind.rec ?_ ?_ ?_)⟩ <;>
    simp only [total, twist, small, Prod.fst_add, Pi.add_apply, three] <;> grind

open Classical in
theorem Surface.exists_global : ∃ G : Submodule R (ℂ × ℂ → N.Idx → H), FinDim G ∧ (∀ Φ ∈ G, X.Twisted Φ) ∧ G ≤ X.onAll (S.U (.last _)) ∧
    G ⊓ X.onAll (S.U 0) = ⊥ ∧ realDim G = ∑ a, if X.Good (S.L a) then ((vol (X.total (S.L a)) : ℤ) : ℝ) else 0 := by
  have this (a) : ∃ E ≤ sections τ X.q (ofBundle X.q X.p.x (S.L a) + X.twist), FiniteDimensional ℂ E ∧
      finrank ℂ E = if X.Good (S.L a) then vol (X.total (S.L a)) else 0 := by
    split_ifs with g
    swap
    · exact ⟨⊥, bot_le, inferInstance, by simp⟩
    obtain ⟨m, l, k, -, -, -, v, e⟩ := g.exists_eq
    rw [add_comm]
    refine exists_sections X.q (X.total (S.L a), _) ?_ ?_ ?_ ?_ <;> simp only [e, three] <;> grind
  choose E l _ e using this
  have := finMod S
  refine ⟨mixture R H (fun a w => (S.L a).θ (place X.q X.p.x w)) E, inferInstance, ?_, ?_, eq_bot_iff.2 ?_, ?_⟩
  · rintro _ ⟨Φ, m, rfl⟩ κ v b p y
    refine funext fun a => eq_of_duals fun d => ?_
    simpa [deg_add, div_eq_inv_mul] using (l a (dual_mem_of_tensor (m a trivial) d) κ v b).2.div (automorphic_bundle X.p.x (S.L a) v b) p y
  · refine le_iInf fun κ => Finset.le_inf fun b k => le_iInf fun v => ?_
    rw [S.last _ _ _ _ (over_line k), span_eq_mixture]
    rintro _ ⟨Φ, m, rfl⟩
    refine ⟨fun a y => Φ a (pt κ b y), fun a _ => mem_tensor.2 fun d => ?_, by simp only [base_add v]; rfl⟩
    simp only [deg_ofBundle X.p.x _ v, tw_ofBundle _ _ v, ← deg_add, ← map_add]
    exact l a (dual_mem_of_tensor (m a trivial) d) κ v b
  · rintro _ ⟨⟨Φ, m, rfl⟩, z⟩
    suffices Φ = 0 by simp [this]
    refine funext₂ fun a w => eq_of_duals fun d => ?_
    have k := dual_mem_of_tensor (m a trivial) d
    by_cases g : X.Good (S.L a)
    swap
    · rw [show E a = ⊥ by simpa [g] using e a] at k; simpa using congrFun k w
    obtain ⟨_, _, _, -, _, _, -, t⟩ := g.exists_eq
    have := Sec.eq_zero_of_lt_card (l a k .row (valid_row _) w.2)
      (X.apart_of_level (fun j : Fin (6 * X.T) => X.level_mul (level .col j)) (fun _ _ e => by simp [level] at e; omega) _)
      (by have := X.card_Y; rw [add_comm, Prod.fst_add, ← total, t]; simp [deg]; omega) fun j => by
        have n := X.new_subset le_rfl (X.mem_new (κ := .col) j)
        have := (mem_on (valid_col _)).1 (onAll_le n z)
        rw [S.zero _ _ _ _ (over_line n)] at this
        have := congrFun₂ this w.2 a
        simp [(S.L a).ne_zero, pt] at this ⊢; simp [this]
    simpa [pt] using congrFun this w.1
  · rw [realDim_mixture _ _ fun a _ => (S.L a).ne_zero _]
    exact sum_congr rfl fun a _ => by simpa [realDim, S.dim_eq] using congrArg (Int.cast (R := ℝ)) (e a)
