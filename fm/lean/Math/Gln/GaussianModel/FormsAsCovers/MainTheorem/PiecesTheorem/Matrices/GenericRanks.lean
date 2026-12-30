import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.StandardLine

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix
open Free (act)
open Fintype (card)

variable {K F Ω ι κ γ : Type} [OpField K] [OpField F] [OpField Ω] [Fintype ι] [Fintype κ] [Fintype γ] {α β : ι → Type} [∀ i, Fintype (α i)] [∀ i, Fintype (β i)] {D : ℝ}

theorem rk_blocks [DecidableEq ι] (x : ∀ i, Matrix (α i) (β i) K) : Mx.rk (blockDiagonal' x) = ∑ i, Mx.rk (x i) := by
  refine .trans (congrArg ENNReal.toReal ?_) (len_piMap (Mx.lin <| x ·))
  rw [← Rk.map_eq (f := (LinearEquiv.piCurry Kᵐᵒᵖ fun i (_ : α i) => K).toLinearMap) (LinearEquiv.injective _), Submodule.map_bot, Mx.img, ← LinearMap.range_comp,
    ← (LinearEquiv.piCurry Kᵐᵒᵖ fun i (_ : β i) => K).range_comp]
  refine congrArg (fun f : _ →ₗ[Kᵐᵒᵖ] _ => Rk f.range ⊥) (LinearMap.ext fun v => funext₂ fun i a => ?_)
  change ∑ p, blockDiagonal' x ⟨i, a⟩ p * v p = ∑ b, x i a b * v ⟨i, b⟩
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]; simp

theorem Standard.Presents.pi [DecidableEq ι] [Consts K F] {S : Exchange K F} {φ : F →ₒ Ω} {R} {W : Standard S φ R} {N : ι → ℝ → Type} [∀ i n, AddCommGroup (N i n)]
    [∀ i n, Module (Up K)ᵐᵒᵖ (N i n)] {G : ∀ i, Matrix (β i) (α i) (Up F)} {Ψ : ∀ i n, (α i → W.Γ n) →ₗ[(Up K)ᵐᵒᵖ] N i n} (h : ∀ i, W.Presents (G i) (Ψ i)) :
    W.Presents (blockDiagonal' G) fun n => .piMap (Ψ · n) ∘ₗ (LinearEquiv.piCurry _ fun i (_ : α i) => W.Γ n).toLinearMap := by
  refine ⟨fun p => ?_, fun {ε} p => ?_⟩
  · rw [len, LinearEquiv.range_comp, ← len, len_piMap, rk_blocks, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => (h i).large p
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p (card ι)
  choose z null rank k using fun i => (h i).kills q
  refine ⟨blockDiagonal' z, by rw [← blockDiagonal'_mul, funext null]; exact blockDiagonal'_zero, ?_, (eventually_all.2 k).mono fun D k => ⟨fun ⟨i, a⟩ ⟨j, b⟩ => ?_, fun n l x => funext fun i => ?_⟩⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, rk_blocks, rk_blocks]
    exact (Finset.sum_le_sum fun i _ => rank i).trans (by simpa [Finset.sum_add_distrib] using small.le)
  · obtain rfl | n := eq_or_ne i j
    exacts [by simpa using (k i).1 a b, blockDiagonal'_apply_ne z _ _ n ▸ .zero]
  have zero : W.act (n - D) n 0 = 0 := by simpa using W.act_add (m := n - D) (n := n) (zero_mem _) (zero_mem _)
  refine Eq.trans (congrArg (Ψ i n) (funext fun a => ?_)) ((k i).2 n l (x ⟨i, ·⟩))
  change W.block ((blockDiagonal' z).map (up φ)) D n x ⟨i, a⟩ = _
  rw [W.block_apply, W.block_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun j n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm, zero]]; simp

namespace NearSectionPair
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S}
  (L : Flat fun _ => M) {φ : F →ₒ Ω} {W : Standard S φ T.reserved} {𝒪 : Order Y.C F} {a : ι → Deg H} {b : κ → Deg H} {k : ι → ℕ} {l : κ → ℕ}
  (f : ∀ j i, γ → T.Maps M (a i) (b j)) {y : κ → ι → γ → Up Ω} {z : κ → ι → γ → Up F}

theorem Rk_rows (a : ι → Deg H) : (Rk (⊤ : Submodule Y.flat.Cᵐᵒᵖ (∀ i, L.mod.obj (a i))) ⊥).toReal = ∑ i, dim M (a i) := by
  rw [← Submodule.pi_univ_bot, ← Submodule.pi_top .univ, Rk.pi, ENNReal.toReal_sum fun _ _ => Rk_ne_top Module.Finite.fg_top _]
  exact Finset.sum_congr rfl fun i _ => tendsto_nhds_unique (L.tendsto_dim (a i)) tendsto_const_nhds

variable (z) in
def system (m n : ℝ) : (∀ i, L.mod.obj (a i + T.deg (m, m))) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ j, L.mod.obj (b j + T.deg (n, n)) :=
  .pi fun j => ∑ i, ∑ g, (f j i g).lim L (n, n) ∘ₗ act L _ _ (up T.ι (z j i g)) ∘ₗ .proj i

omit [Serves Y.C F] [Fintype κ] in
theorem system_apply (m n x j) : system L f z m n x j = ∑ i, ∑ g, (f j i g).lim L (n, n) (act L _ _ (up T.ι (z j i g)) (x i)) := by
  simp only [system, LinearMap.pi_apply, LinearMap.sum_apply]; rfl

variable (W) in
def cover (e : ∀ i, α i → T.Letter M (a i)) (n : ℝ) : ((Σ i, α i) → W.Γ n) →ₗ[(Up Y.C)ᵐᵒᵖ] ∀ i, L.mod.obj (a i + T.deg (n + 1, n + 1)) :=
  .piMap (fun i => Ψ L W (e i) n) ∘ₗ (LinearEquiv.piCurry _ fun i (_ : α i) => W.Γ n).toLinearMap

omit [Serves Y.C F] [Fintype ι] in
theorem cover_apply (e : ∀ i, α i → T.Letter M (a i)) (n x i) : cover L W e n x i = ∑ j, (e i j).Ψ L W n (x ⟨i, j⟩) := Ψ_apply L W (e i) (x ⟨i, ·⟩)

theorem Ψ_jets {a b y z n} {e : T.Letter M a} (h : T.IsPlain e) (f : T.Maps M a b) (p : 0 ≤ D) (l : D ≤ n) (j : W.Jets D y z) (x) :
    (e.map f).Ψ L W n (W.act (n - D) n y x) = f.lim L _ (act L _ _ (up T.ι z) (e.Ψ L W (n - D) x)) := by
  obtain ⟨⟨high, s⟩, low, t⟩ := And.intro ((e.map f).Ψ_spec L W (p.trans l) (W.act (n - D) n y x)) (e.Ψ_spec L W (sub_nonneg.2 l) x)
  obtain ⟨ξ, good, rfl⟩ := h
  rw [j.eq l] at high s
  rw [s, t, π_plain, ← T.π_act L good (T.poly_mem (v := (D, D)) ⟨p, p⟩ j.poly) (by constructor <;> dsimp <;> linarith) low high]
  exact (Maps.lim_trans ..).trans (congrArg _ (Maps.lim_id ..))

variable {L} (A : ∀ i, T.Sited L 𝒪 (a i) (k i)) (B : ∀ j, T.Sited L 𝒪 (b j) (l j))

variable (φ y) in
def matrix : Matrix (Σ j, Fin (l j)) (Σ i, Fin (k i)) (Up Ω) := .of fun r c => ∑ g, up φ (mat (A c.1).1 (B r.1).1 (f r.1 c.1 g) r.2 c.2) * y r.1 c.1 g

omit [Serves Y.C F] [Fintype κ] [∀ i, Fintype (α i)] in
theorem matrix_mul [DecidableEq ι] (o : ∀ j i g, Lies T.reservedᶜ (y j i g)) {x : ∀ i, Matrix (Fin (k i)) (α i) (Up F)} (h : ∀ i r c, Lies T.reserved (x i r c)) (r c) :
    (matrix φ f y A B * (blockDiagonal' x).map (up φ)) r c = ∑ g, up φ ((mat (A c.1).1 (B r.1).1 (f r.1 c.1 g) * x c.1) r.2 c.2) * y r.1 c.1 g := by
  obtain ⟨i, c⟩ := c
  rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun j n => by simp [blockDiagonal'_apply_ne _ _ _ n]]
  simp only [matrix, of_apply, map_apply, blockDiagonal'_apply_eq, mul_apply, map_sum, map_mul, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (Apart.commute ⟨_, (up φ).lies_iff.2 (h _ _ _), o _ _ _⟩).symm.right_comm _)

protected theorem Clears.cover [DecidableEq ι] (c : T.Clears) (e : ∀ i, α i → T.Letter M (a i)) : W.Presents (blockDiagonal' fun i => mx (A i).G (e i)) (cover (a := a) (T := T) L W e) :=
  .pi fun i => c.presents W (A i).1 (e i)

variable (c : T.Clears) (p : 0 ≤ D) (jets : ∀ j i g, W.Jets D (y j i g) (z j i g))
include c p jets

theorem Clears.tendsto_comp [DecidableEq ι] {e : ∀ i, α i → T.Letter M (a i)} (m : ∀ i x, e i x ∈ (A i).base) :
    Tendsto (fun n => len (system L f z (n - D + 1) (n + 1) ∘ₗ cover L W e (n - D)) / n ^ 2)
      atTop (𝓝 (Mx.rk (matrix φ f y A B * (blockDiagonal' fun i => mx (A i).G (e i)).map (up φ)))) := by
  classical
  let E (j) (x : γ × Σ i, α i) := (e x.2.1 x.2.2).map (f j x.2.1 x.1)
  convert (c.cover (W := W) B E).tendsto (y := .of fun r (x : Σ i, α i) => if r.2.2 = x then y r.1 r.2.2.1 r.2.1 else 0) p
    (fun r x => by rw [of_apply]; split_ifs; exacts [(jets ..).mem, zero_mem _]) |>.congr' ((eventually_ge_atTop D).mono fun n le => congrArg (len · / n ^ 2) ?_) using 3
  · ext ⟨j, r⟩ x
    rw [matrix_mul (x := fun i => mx (A i).G (e i)) f A B (jets · · · |>.lies) fun i r x => ((A i).lies_G (m i x)).apply r, mul_apply, Fintype.sum_sigma,
      Fintype.sum_eq_single j fun _ n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm], Fintype.sum_prod_type]
    simp [mat_mul_matrix, E]
  refine LinearMap.ext fun v => funext fun j => ?_
  have zero : W.act (n - D) n 0 = 0 := by simpa using W.act_add (m := n - D) (n := n) (zero_mem _) (zero_mem _)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, cover_apply, system_apply, Fintype.sum_prod_type_right, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun g _ => ?_)
  rw [cover_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [W.block_apply, Fintype.sum_eq_single (⟨i, x⟩ : Σ i, α i) fun _ n => by simp [n.symm, zero], of_apply, ite_eq_left rfl]
  exact Ψ_jets L ((A i).mem (m i x)).1 _ p le (jets ..) _

theorem Clears.tendsto_system (g : ∀ i, T.Generates L (a i)) :
    Tendsto (fun n : ℕ => len (system L f z n (n + D)) / n ^ 2) atTop (𝓝 (Mx.rk (matrix φ f y A B))) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => by
  classical
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (half_pos pos) (card ι)
  choose r e m _ frac using fun i => (A i).narrow one_pos q
  have large := @(c.cover (W := W) A e).large
  have t := ((c.tendsto_comp f A B p jets m).comp (tendsto_atTop_add_const_right _ (D - 1) tendsto_natCast_atTop_atTop)).mul ((tendsto_shift 1 (1 - D)).comp tendsto_natCast_atTop_atTop)
  have rank := rk_frobenius (matrix φ f y A B) ((blockDiagonal' fun i => (A i).one).map (up φ)) ((blockDiagonal' fun i => mx (A i).G (e i)).map (up φ))
  rw [show matrix φ f y A B * (blockDiagonal' fun i => (A i).one).map (up φ) = matrix φ f y A B from Matrix.ext fun r c => by
      rw [matrix_mul (x := fun i => (A i).one) f A B (jets · · · |>.lies) fun i r c => (emb _ (Up F)).lies_iff.2 ((A i).lies_P r c)]; simp only [mat_one]; rfl,
    ← Matrix.map_mul, ← blockDiagonal'_mul, funext fun i => (A i).one_mul_matrix _, rk_hom, rk_hom, rk_blocks fun i => (A i).one] at rank
  replace frac := Finset.sum_le_sum (s := .univ) fun i _ => (frac i).rk_le
  simp only [rk_hom, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at frac rank
  rw [← rk_blocks fun i => mx (A i).G (e i)] at frac
  generalize blockDiagonal' (fun i => mx (A i).G (e i)) = G at large t rank frac
  have le := Mx.rk_mul_le_left (matrix φ f y A B) (G.map (up φ))
  have s := (tendsto_finsetSum .univ fun i _ => (g i).tendsto_dim (A i).1).sub ((tendsto_shift (Mx.rk G) 1).comp tendsto_natCast_atTop_atTop)
  filter_upwards [Metric.tendsto_nhds.1 t _ (half_pos pos), s.eventually_le_const (u := ε / 2) (by linarith), eventually_gt_atTop 1] with n near few big
  rify at big
  specialize large (n := n + (D - 1) - D) (by linarith)
  simp only [Function.comp_apply, _root_.mul_one, one_mul, Real.dist_eq] at near few
  rw [show (n : ℝ) - (1 - D) = n + (D - 1) by ring, div_mul_div_cancel₀ (pow_pos (by linarith) 2).ne'] at near
  generalize cover L W e _ = ψ at near large
  have k := len_comp (system L f z (n + (D - 1) - D + 1) (n + (D - 1) + 1)) ψ
  replace k := And.intro k.1 ((add_le_add le_rfl large).trans k.2.2)
  generalize len (system L f z (n + (D - 1) - D + 1) (n + (D - 1) + 1) ∘ₗ ψ) = x at k near
  rw [show (n + (D - 1) - D : ℝ) = n - 1 by ring, sub_add_cancel, add_assoc (n : ℝ), sub_add_cancel, Rk_rows L fun i => a i + T.deg (n, n)] at k
  have u := div_le_div_of_nonneg_right k.1 (sq_nonneg (n : ℝ))
  have v := div_le_div_of_nonneg_right k.2 (sq_nonneg (n : ℝ))
  rw [add_div, add_div, Finset.sum_div] at v
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; rw [abs_lt] at near
  constructor <;> linarith only [u, v, near.1, near.2, few, le, rank, frac, small]

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
