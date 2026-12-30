import Gln.GaussianModel.RankTwo.SignComparison.Cuts.UniformCut
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.SubsheafTrace
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Model.Main
import Gln.GaussianModel.RankTwo.SignComparison.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.Basic

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Descent

section
variable {k k' : Lin} [Tensor k] [Complete k] [Tensor k'] [Complete k'] {T : Surf k} {T' : Surf k'} {f : SitedFieldEmbedding k k'}

theorem sysMap_eq (f : SitedFieldEmbedding k k') (X) : (Fun.map f).sysMap X = Fun.sys f.toPoint X := RankTwoForms.Balls.sysMap_eq f X

theorem keeps (h : T.IsChange T' f) : Keeps T.V T'.V (Fun.map f) := by
  refine ⟨fun c => ?_, fun c => ?_, fun x l i => by rw [sysMap_eq, ← h.toChange_sys, h.toChange.tilt_sys i x l]⟩ <;> obtain ⟨e, q⟩ := h
  exacts [by simpa [q] using e.const c, by simpa [q] using e.field c]

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {E A : Coeff S} {α : E.surf.SystemClass₂} {γ ε m μ : ℝ}

structure Blade.IsCuttingBlock (B : Blade E.surf α ε) (K : Knife E α) (γ : ℝ) : Prop where
  pos : 0 < γ
  σ_eq : K.σ = B.σ * γ
  η_eq : K.η = (B.e + B.e) * γ
  realises : Realises E.surf.V.const K.sites (Fun.const _ K.Γ) (fn S E.f K.A) B.K γ B.e

theorem Blade.exists_knife (B : Blade E.surf α ε) (small : ∀ i, α.1 i ≤ 1 / 10) (h : HasLines E.surf (α.1, -α.2)) : ∃ K γ, B.IsCuttingBlock K γ := by
  obtain ⟨R, Γ, A, γ, γ0, r, oΓ, oA, real⟩ := exists_realises B.field B.proper B.pos.2
  obtain ⟨Y, line, y, sol⟩ := B.late
  have const {N : (Fun E.k).Sub Unit} (c : E.surf.V.const N) : ∃ M, Fun.const _ M = N := by rw [E.surf.const_eq] at c; exact c.imp fun _ => And.right
  have this (n : ℕ) : ∃ N J C, (On Rᶜ N ∧ On Rᶜ C) ∧ sys (Fun.const _ N) C = Y n ∧ J ≤ N ⊓ Γ ∧ (HasSol E.surf.V.const B.K B.σ B.e (Y n) →
      B.σ * γ * exc (Fun.const _ N) C ≤ exc (Fun.const _ J) C ∧ exc (Fun.const _ J) (C ⊔ fn S E.f A) ≤ (B.e + B.e) * γ * exc (Fun.const _ N) C) := by
    obtain ⟨N, C, T, -, d, o, o', e⟩ := (Y n).exists_off r
    obtain ⟨N, rfl⟩ := const (Sys.over_sys.1 (e ▸ (y.fixed n).isOver)).1
    replace o := On.compl o d; replace o' := On.compl o' d
    by_cases s : HasSol E.surf.V.const B.K B.σ B.e (Y n)
    · obtain ⟨J, c, l, h⟩ := real.exists_le (e ▸ s) o o'
      obtain ⟨J, rfl⟩ := const c
      exact ⟨N, J, C, ⟨(Fun.const _).on_iff.1 o, o'⟩, e, by simpa using l, fun _ => h⟩
    exact ⟨N, ⊥, C, ⟨(Fun.const _).on_iff.1 o, o'⟩, e, bot_le, s.elim⟩
  choose N J C off e le solves using this
  obtain rfl := funext e
  have ⟨_, _⟩ := B.pos
  exact ⟨⟨R, r, Γ, A, oΓ, oA, B.σ * γ, (B.e + B.e) * γ, ⟨by positivity, by positivity⟩, small, h.imp fun _ h => ⟨h.1.line, h.2⟩, N, J, C, off, line, y, le, sol.mono solves⟩, γ, γ0, rfl, rfl, real⟩

variable {j : E.Hom A} {Y : Presented A.k S} {M : Y.Meaning A.f} {X : ℕ → Sys (Fun A.k)} {B : Blade E.surf α ε} {K : Knife E α}

theorem Blade.IsCuttingBlock.eventually_generates_solutions (h : B.IsCuttingBlock K γ) (e0 : 0 < ε) (e1 : ε ≤ 1) (mul : M.Multiplies) (flat : M.HasHull μ μ) (μ0 : 0 < μ) (x : M.IsModel 1 X) (sol : K.Solved j M μ m) :
    letI V := A.surf.V; letI L := (Fun.map j.emb).sysMap B.L
    ∀ᶠ n in hyperfilter ℕ, ∃ R C, (Low V 1 ε⁻¹ (3 * 7 + 2) R ∧ ∃ T, Low V 1 ε⁻¹ (3 * ε) T ∧ Sys.Covers V.const ε (X n * L * T) (R * L)) ∧ Sys.Incl V.const (2 * ε) (X n) R ∧
      (C * L).IsSub V.const R ∧ (0 < C.rank → C.Over V.const V.field) ∧ (ε < m → (m - ε) * R.rank ≤ (1 + ε) * ((C * L).rank * V.hull C (fun _ => ε) μ)) := by
  obtain ⟨g, dis, J, le, takes, codim⟩ := sol
  have ⟨σ0, pos⟩ := B.pos; have γ0 := h.pos
  have keep : Keeps E.surf.V A.surf.V (Fun.map j.emb) := keeps j.ground.change
  have real : Realises A.surf.V.const K.sites (Fun.const _ (j.emb K.Γ)) (fn S A.f K.A) (Fun.map j.emb B.K) γ B.e := by
    simpa [Fun.map_map j.comm] using h.realises.map keep.const
  have l : 0 ≤ B.Λ := le_trans (by positivity) B.price
  have l' : 0 ≤ B.Λ * 1 := by simpa
  filter_upwards [modelsSolve S A.f (m := K.σ * m - 100 * K.η) mul flat μ0 x (K.countable.image g) dis (On.image (j.emb.on K.on_Γ) g) (On.image K.on_A g) le takes
    (codim.trans_eq (by rw [Emb.rk_eq, Emb.rk_eq]; ring)) e0 (mul_pos pos γ0), eventually_low (d := 3) x.rational l fun i =>
      ((Finset.single_le_sum (fun i _ => deg_nonneg X i) (Finset.mem_univ i)).trans x.deg).trans_lt (by norm_num)] with n ⟨C, c, hull⟩ (x : Low A.surf.V 1 _ _ _)
  obtain ⟨Q, D, q, rfl, turns, d⟩ := real.isSol (d := 201 * B.e) (C := C) (X := X n) (.of_perm (g := g) (by rw [show 201 * B.e * γ = 100 * K.η + B.e * γ by rw [h.η_eq]; ring]; simpa only [fn, SitedFieldEmbedding.map_perm] using c))
  have z : Q ≠ ⊥ := by rintro rfl; simp at γ0
  have oQ : (sys Q ⊥).Over A.surf.V.const A.surf.V.field := Sys.over_const q z
  obtain ⟨G, own, share⟩ := map_mul (Fun.map j.emb).sysMap .. ▸ B.own.map keep.const
  have solutionsNearlyGenerate₂ := B.solutionsNearlyGenerate₂ keep
  have l₁ := B.low.1.map keep l'; have l₂ := B.low.2.1.map keep l'; have l₃ := B.low.2.2.map keep l'
  change _ ≤ C.rank * A.surf.V.hull C _ μ at hull
  clear c real keep
  generalize (Fun.map j.emb).sysMap B.L = L, (Fun.map j.emb).sysMap B.P = P, (Fun.map j.emb).sysMap B.P' = P' at own share solutionsNearlyGenerate₂ l₁ l₂ l₃ ⊢
  generalize A.surf.V = V at own solutionsNearlyGenerate₂ l₁ l₂ l₃ x hull q turns d oQ ⊢
  have l₄ : Low V 1 B.Λ ε (P * sys Q ⊥) := ⟨l₂.over.mul oQ, fun i => ((V.height i).tilt_mul_const V.rich l₂.over q z l').trans_le (l₂.tilt i)⟩
  have o := l₂.over.mul l₁.over; have o' := x.over.mul oQ
  have e : X n * L * (P * sys Q ⊥) = X n * sys Q ⊥ * (P * L) := by ac_rfl
  have big : B.σ * (X n * sys Q ⊥ * (P * L)).rank ≤ (G * (X n * sys Q ⊥)).rank := by
    have := o'.pos; rw [Sys.rank_mul, Sys.rank_mul G]; linear_combination (X n * sys Q ⊥).rank * share
  obtain ⟨R, left, right, rank, r, covers⟩ := solutionsNearlyGenerate₂ (d := 7) (e ▸ ((x.mul l₁ l').mul l₄ l').mono zero_le_one l le_rfl (by linarith only [e1]))
    ((d.mul_right o.source).mono (by linarith only [B.small.1, pos])) (mul_comm (P * L) _ ▸ own.mul_right o'.source) big
  have ov (p : 0 < D.rank) := d.isSub.over o' p
  refine ⟨R, D * P, ⟨r, _, (l₄.mul l₃ l').mono zero_le_one (by positivity) B.price (by linarith only []), by rwa [← mul_assoc, e]⟩, ?_, by rwa [mul_assoc],
    fun p => (ov (pos_of_mul_pos_left (Sys.rank_mul D P ▸ p) P.rank_nonneg)).mul l₂.over, fun lt => ?_⟩
  · rw [show G * (X n * sys Q ⊥) = G * sys Q ⊥ * X n by ac_rfl] at right big
    exact incl_of_mul right ((own.isSub.over o ((mul_pos σ0 o.pos).trans_le share)).mul oQ) e0.le (by grw [rank, big])
  have x0 := x.over.pos; have := l₁.over.pos; have := l₂.over.pos; rw [← sub_pos] at lt
  replace hull : (m - ε) * B.σ * rk Q * (X n).rank ≤ D.rank * V.hull C (fun _ => ε) μ := by
    rw [h.σ_eq, h.η_eq, ← turns_rank turns] at hull
    linear_combination hull + rk Q * (X n).rank * (B.small.2 + 799 * pos.le)
  have d0 : 0 < D.rank := D.rank_nonneg.lt_of_ne fun e => hull.not_gt (by rw [← e, zero_mul]; positivity)
  have := hull_le_of_covers ((Sys.covers_mul V.rich (ov d0) l₂.over).trans (Image.turns_covers (Image.turns_symm turns))) ((ov d0).mul l₂.over)
    (Image.turns_over (Image.turns_symm turns) V.le (ov d0)) e0 μ0.le
  simp only [Sys.rank_mul, Sys.rank_sys, show exc Q ⊥ = rk Q by simp] at rank ⊢
  linear_combination mul_le_mul_of_nonneg_left rank lt.le + (1 + ε) * P.rank * L.rank * (hull + D.rank * this)

end RankTwoForms.Same.Cuts
