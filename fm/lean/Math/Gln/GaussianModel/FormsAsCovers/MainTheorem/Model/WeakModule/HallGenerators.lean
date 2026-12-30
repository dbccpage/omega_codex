import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.GeneratorProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.MeanGenerators

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)
open EvenSiteBaseChange (op_smul_mulVec pad_eq span_pad value)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {𝕋 : EvenSiteBaseChange Y} {a h v : Deg H} {F L K β : Type} [OpField F] [OpField L] [OpField K]
  [Consts Y.C F] {ω : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem exists_through [Fintype α] [Fintype β] {A : Matrix α α K} {p : Matrix β β K} (i : p * p = p) (l : Mx.rk A ≤ Mx.rk p) : ∃ (U : Matrix α β K) (W : Matrix β α K), U * p * W = A := by
  obtain ⟨B, reg, -⟩ := Mx.regular A
  obtain ⟨q, j, e, -, r⟩ := Mx.exists_part i (Mx.rk_nonneg (A * B)) ((Mx.rk_mul_le_left ..).trans l)
  obtain ⟨a, b, ab, -, -, k⟩ := Mx.exists_equivalent (p := A * B) (by rw [← Matrix.mul_assoc, reg]) j r.symm
  exact ⟨a, b * A, by rw [← Matrix.mul_assoc, Matrix.mul_assoc a, ← k, ← Matrix.mul_assoc p, e, k, ab, reg]⟩

structure IsCopy (j : Y.C →ₒ L) (T : F →+* L) : Prop where
  smul (g : 𝔖) (x) : T (spare g • x) = spare g • T x
  const (c) : T (ev (emb Y.C F c)) = ev (j c)

structure IsMean (j : Y.C →ₒ L) (T : F →+* L) : Prop extends IsCopy j T where
  spans {α ι γ : Type} [Fintype α] [Fintype ι] [Fintype γ] {M : Matrix α ι F} {N : ℕ} {ω : ℝ} : 0 < N → Mean.Hall Y.C γ (range even) N ω M →
    ∃ ξ : L, N * ‖ξ‖ ≤ 1 ∧ ω ≤ Mx.rk (M.map (T · * od ξ))

theorem exists_copier (j : Y.C →ₒ L) : ∃ (𝕋 : EvenSiteBaseChange Y) (f : L →ₒ 𝕋.base.C), ∀ c, f (j c) = 𝕋.change.j c := by
  let alg := algebraAlong ℚ (j.comp (twice Y.K))
  obtain ⟨G, _, _, _, c, rfl⟩ := exists_change Y.Fn j
  exact ⟨⟨⟨L, G, Y.full.change.trans c⟩, c.trans ((Change.ultra _ _ late).trans (.ultra _ _ late)), fun _ => rfl, ((twice L).comp c.j).toRingHom, map_ev ((twice L).comp c.j),
    ((twice L).comp c.j).lies_iff.2⟩, twice L, fun _ => rfl⟩

variable (Y F) in
theorem exists_isMean [HasPoints Y.C F] : ∃ (𝕋 : EvenSiteBaseChange Y) (T : F →+* _), IsMean 𝕋.change.j T := by
  obtain ⟨L, _, j, T, smul, const, gen⟩ := Mean.exists_mean Y.C F
  obtain ⟨𝕋, f, e⟩ := exists_copier j
  refine ⟨𝕋, f.toRingHom.comp T, ⟨fun g x => (congrArg f (smul g x)).trans (map_smul ..), fun a => (congrArg f (const a)).trans (e a ▸ map_ev ..)⟩, fun {_ _ _} _ _ _ M N ω p h => ?_⟩
  obtain ⟨ξ, o, s, r⟩ := gen (M := M) (ω := ω) countable_empty p (by rwa [compl_empty, image_univ])
  obtain ⟨ξ, rfl⟩ := exists_oddEmbedding_eq (s := ξ) (by simpa using lies_of_spare countable_empty o)
  exact ⟨f ξ, by simpa using s, r.trans_eq ((Mx.rk_map (φ := f) f.rank_map _).symm.trans (congrArg _ (Matrix.ext fun _ _ => (map_mul f ..).trans (congrArg _ (map_oddEmbedding ..)))))⟩

theorem exists_solution [Fintype α] [Fintype β] {n : ℕ} (s : α → Y.Fn) (B : Matrix β (α × Fin n) Y.C) {Λ ρ : ℝ} (z : 0 < Λ) (lt : n * Mx.rk B < Λ * ρ) :
    ∃ x : α → Y.C, (∀ b l, ∑ i, B b (i, l) * x i = 0) ∧ excess Y.C Λ (range s) ∅ ≤ ρ + ‖Free.comb s x‖ :=
  (Free.exists_large s (⨅ l, Mx.ker (B.submatrix id (·, l))) (r := ρ) z <| ((Rk.iInf_le_sum ..).trans (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (Mx.rk B)) fun l _ =>
    (Rk.range_left (f := Mx.lin (B.submatrix id (·, l))) ⊥).ge.trans ((Mx.Rk_img _).trans_le (ENNReal.ofReal_le_ofReal (Mx.rk_submatrix_le ..))))).trans_lt (by
      rwa [Finset.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg n.cast_nonneg (Mx.rk_nonneg _))])).imp
    fun _ => .imp_left fun m b l => congrFun (show B.submatrix id (·, l) *ᵥ _ = 0 from (Submodule.mem_iInf _).1 m l) b

namespace Action
variable {j : Y.C →ₒ L} {T : F →+* L} (A : Action G (emb Y.C F)) (t : IsCopy j T)

theorem rk_map [Fintype α] [Fintype β] (T : F →+* L) (M : Matrix α β F) : Mx.rk (M.map T) = Mx.rk M := Mx.rk_map (φ := T) (norm_hom T) M

abbrev map : Action G j where
  n := A.n
  R := A.R.map T
  smul g m := by rw [Rows.map_act, A.smul g m]; exact Matrix.ext fun _ _ => t.smul ..
  const a c := by rw [Rows.map_act, A.const]; exact Matrix.ext fun _ _ => (_root_.map_mul T ..).trans (congrArg (· * _) (t.const _))
  upper g p := by simpa only [Rows.Kernels, Rows.dim, Rows.map_act, rk_map] using A.upper g p
  lower g p := by simpa only [Rows.Kernels, Rows.dim, Rows.map_act, rk_map] using A.lower g p

theorem dim_map (a) : (A.map t).R.dim a = A.R.dim a := rk_map ..

def Generates (A : Action G j) (h v : Deg H) (ω : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s : ι → Y.Ring⦄ ⦃N : ℕ⦄ ⦃Λ ρ : ℝ⦄, (∀ i, s i ∈ Y.all.sec v) → 0 < N → 0 < Λ →
  A.n h * (N * A.R.dim h) < Λ * ρ → ∃ ξ : L, N * ‖ξ‖ ≤ 1 ∧
    A.R.dim h * (excess Y.C Λ (range (Y.fn <| s ·)) ∅ - ρ) - ω ≤ Mx.rk (.of fun k (p : ι × _) => A.R.act h (h + v) (s p.1) k p.2 * od ξ)

theorem generates (t : IsMean j T) (k : A.R.Kernels h v ω) (c : IsConvex v.1) : (A.map t.1).Generates h v ω := fun ι _ s N Λ ρ m pos z lt => by
  rw [dim_map] at lt ⊢
  have dim := A.R.dim_nonneg h
  have ω0 : 0 ≤ ω := let ⟨_, m, u⟩ := Y.exists_central c; by linarith [k _ m u, A.R.rk_le_left (mem_step m h)]
  have ρ0 : 0 < ρ := pos_of_mul_pos_right (lt.trans_le' (by positivity)) z.le
  refine t.spans (γ := Fin (A.n h)) (M := .of fun k (p : ι × _) => A.R.act h (h + v) (s p.1) k p.2) pos fun β _ B o r => ?_
  choose B' e using fun u p => exists_even (o u p)
  obtain rfl : (Matrix.of B').map ev = B := Matrix.ext e
  rw [rk_map] at r
  obtain ⟨x, mem, big⟩ := exists_solution (Y.fn <| s ·) (.of B') z (lt.trans_le' (by
    grw [r]; gcongr; nlinarith [excess_le_one (K := Y.C) (Λ := Λ) (S := range (Y.fn <| s ·)) (T := ∅)]))
  obtain ⟨u, sec, val, eq⟩ := A.exists_comb (fun i => mem_step (m i) h) x
  refine ⟨.of fun p l => if p.2 = l then ev (x p.1) else 0, Matrix.ext fun b l => ?_, le_trans (b := Mx.rk (A.R.act h (h + v) u)) ?_ (congrArg _ ?_).le⟩
  · simpa [mul_apply, Fintype.sum_prod_type] using congrArg ev (mem b l)
  · rw [← val] at big; nlinarith [A.le_rk k c (add_sub_cancel_left h v ▸ sec)]
  · rw [eq]; ext; simp [mul_apply, Fintype.sum_prod_type, Matrix.sum_apply, apply_ite (emb Y.C F)]

theorem Generates.map {A : Action G (emb Y.C F)} (k : A.Generates h v ω) : (A.map t).Generates h v ω := fun ι _ s N Λ ρ m pos z lt => by
  rw [dim_map] at lt ⊢
  obtain ⟨ξ, small, large⟩ := k m pos z lt
  obtain ⟨x, e⟩ := exists_oddEmbedding_eq (s := T (od ξ)) (by simpa using lies_of_spare (x := T (od ξ)) countable_empty fun g _ => by rw [← t.smul, (lies_range_odd_oddEmbedding ξ).fixed (by simp)])
  exact ⟨x, by rwa [← norm_hom od x, e, norm_hom, norm_hom], large.trans_eq ((rk_map T _).symm.trans (congrArg _ (Matrix.ext fun _ _ => e ▸ _root_.map_mul T ..)))⟩

omit [Consts Y.C F] in
theorem Generates.spans {A : Action G j} (k : A.Generates h v ω) : A.Spans h v ω ((A.n h + 1) ^ 2 * A.R.dim h) := .of_forall fun _ ι _ s _ N Λ ρ m pos z lt => by
  classical
  have dim := A.R.dim_nonneg h
  obtain ⟨ξ, small, large⟩ := k (N := N * (A.n h + 1)) (ρ := ρ) m (by positivity) z (by push_cast; linarith [show 0 ≤ N * (A.n h + 1) * A.R.dim h by positivity])
  obtain ⟨U, W, e⟩ := exists_through (A := Matrix.diagonal fun _ : Fin (A.n h) => ξ) (p := Matrix.diagonal fun _ : Unit => corner L N) (by simp [corner_spec.1]) (by
    push_cast at small; simp [corner_spec.2]; rw [← one_div, le_div_iff₀ (by positivity)]; nlinarith [show 0 ≤ N * ‖ξ‖ by positivity])
  refine ⟨fun l => od (U l () * corner L N), fun _ => lies_range_odd_oddEmbedding _, funext fun _ => by simp only [Pi.smul_apply, op_smul_eq_mul, ← _root_.map_mul, mul_assoc, corner_spec.1], ?_⟩
  rw [← sub_le_iff_le_add]
  refine large.trans (Rk.real_mono' (Mx.img_le.2 fun p => ⟨Pi.single p.1 (od (W () p.2)), funext fun b => ?_⟩) le_rfl)
  have k l : od (U l () * corner L N) * od (W () p.2) = if l = p.2 then od ξ else 0 := by
    rw [← _root_.map_mul, ← _root_.map_zero od, ← apply_ite od]; exact congrArg od (by simpa [mul_apply, diagonal_apply] using congrFun₂ e l p.2)
  simp [Pi.single_apply, apply_ite op, ite_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc, k, -_root_.map_mul]

end Action

end FormsAsCovers.Summit.Weak
