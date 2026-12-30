import Gln.GaussianModel.FormsAsCovers.HallTheorem.RankRings
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Hull
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders

noncomputable section

namespace FormsAsCovers.Summit.Weak.Mean
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Matrix Filter Topology Set
open GaussianFoundations.TestsBoundedBy (even odd spare halves)
open FormsAsCovers.Hall (IsUnits entry entry_apply)

variable {C F R α β γ δ ι o : Type} [OpField C] [OpField F] [OpField R] [Consts C F] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ι] [Fintype o] [DecidableEq o]
  {S T : Set Site}

theorem rk_blockDiagonal (p : o → Matrix α β R) : Mx.rk (blockDiagonal p) = ∑ q, Mx.rk (p q) := by
  have e v q a : (blockDiagonal p *ᵥ v) (a, q) = (p q *ᵥ fun b => v (b, q)) a := by simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
  let f : (α × o → R) →ₗ[Rᵐᵒᵖ] o → α → R := .pi fun q => .funLeft _ R (·, q)
  have : (Mx.img (blockDiagonal p)).map f = .pi univ fun q => Mx.img (p q) := by
    refine Submodule.ext fun v => ⟨by rintro ⟨_, ⟨w, rfl⟩, rfl⟩ q -; exact ⟨_, funext fun a => (e w q a).symm⟩, fun m => ?_⟩
    choose w h using fun q => m q trivial
    exact ⟨_, ⟨fun x => w x.2 x.1, rfl⟩, funext₂ fun q a => (e ..).trans (congrFun (h q) a)⟩
  rw [← ENNReal.ofReal_eq_ofReal_iff (Mx.rk_nonneg _) (Finset.sum_nonneg fun _ _ => Mx.rk_nonneg _), ENNReal.ofReal_sum_of_nonneg fun _ _ => Mx.rk_nonneg _]
  simp only [← Mx.Rk_img]
  rw [← Rk.pi, ← this, ← Rk.map_eq (f := f) fun _ _ e => funext fun x => congrFun₂ e x.2 x.1]; simp

theorem rk_rows (A : Matrix α ι R) (f : β → α) (g : γ → α) {x : Matrix ι δ R} (z : A.submatrix f id * x = 0) : Mx.rk (A.submatrix f id) + Mx.rk (A.submatrix g id * x) ≤ Mx.rk A := by
  classical
  have := Model.rk_frobenius ((1 : Matrix α α R).submatrix f id) A x
  rw [show (1 : Matrix α α R).submatrix f id * A = A.submatrix f id by ext; simp [mul_apply, one_apply], z, Mx.rk_zero, add_zero] at this
  exact (add_le_add le_rfl (Mx.rk_submatrix_le (A * x) g id)).trans this

def halfOddEmbedding : Site ↪ Site := halves.symm.toEmbedding.trans (.trans (.sumMap (.refl _) even) halves.toEmbedding)

@[simp] theorem halfOddEmbedding_even (t) : halfOddEmbedding (even t) = even t := by simp [halfOddEmbedding, even]

@[simp] theorem halfOddEmbedding_odd (t) : halfOddEmbedding (odd t) = odd (even t) := by simp [halfOddEmbedding, odd]

theorem smul_move {J : Site ↪ Site} {g h : 𝔖} (e : ∀ s, h (J s) = J (g s)) (x : R) : h • move J x = move J (g • x) := by
  obtain ⟨U, c, l⟩ := exists_lies x
  obtain ⟨f, k⟩ := Site.exists_extend (c.union (c.image g)) J.injective.injOn
  rw [move_eq J l fun s m => k s (.inl m), move_eq J (l.image g) fun s m => k s (.inr m), smul_smul, smul_smul]
  exact l.congr fun s m => by simp [k s (.inl m), k _ (.inr ⟨s, m, rfl⟩), e]

theorem move_self {J : Site ↪ Site} {x : R} (l : Lies S x) (e : ∀ s ∈ S, J s = s) : move J x = x := (move_eq (g := 1) J l fun s m => (e s m).symm).trans (one_smul ..)

variable (R o) in
theorem exists_folding [Nonempty o] : ∃ Φ : Matrix o o R →+* R, (∀ (g : 𝔖) A, Φ (spare g • A) = spare g • Φ A) ∧ (∀ x, Φ (diagonal fun _ => x) = move halfOddEmbedding x) ∧
    (∀ i j, Lies (odd '' range odd) (Φ (single i j 1))) ∧
    (∀ A, Fintype.card o * ‖Φ A‖ ≤ Mx.rk A) ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] (G : Matrix α β (Matrix o o R)), Mx.rk (Matrix.comp _ _ _ _ R G) ≤ Fintype.card o * Mx.rk (G.map Φ) := by
  classical
  obtain ⟨E, u, l⟩ : ∃ E : o → o → R, IsUnits E ∧ ∀ i j, Lies (odd '' range odd) (E i j) :=
    let ⟨_, _, u, _⟩ := FormsAsCovers.Hall.exists_units o R countable_empty; ⟨_, (u.map od).map od, fun _ _ => lies_move odd (lies_range_odd_oddEmbedding _)⟩
  obtain ⟨μ, mv⟩ : ∃ μ : R →+* R, ∀ x, μ x = move halfOddEmbedding x := ⟨moveHom halfOddEmbedding, fun _ => rfl⟩
  have c x i j : Commute (E i j) (μ x) := mv x ▸ ((l i j).apart (lies_move halfOddEmbedding (Nominal.lies x)) (disjoint_left.2 <| by
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨t, -, e⟩; obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp at e)).commute
  obtain ⟨Φ, val⟩ : ∃ Φ : Matrix o o R →+* R, ∀ A, Φ A = ∑ i, ∑ j, E i j * μ (A i j) := ⟨.mk' ⟨⟨fun A => ∑ i, ∑ j, E i j * μ (A i j), by simp [one_apply, u.sum]⟩, fun A B => by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_apply, map_sum, Finset.mul_sum, (c _ _ _).symm.mul_mul_mul_comm, u.mul]
    exact Finset.sum_comm.trans (by simp)⟩ (by simp [mul_add, Finset.sum_add_distrib]), fun _ => rfl⟩
  have back A i j : entry E i j (Φ A) = μ (A i j) := by
    have k a b := u.entry_mul' (c (A a b)) 1 a b i j
    simp only [mul_one] at k; simp [val, k, u.entry_one]
  refine ⟨Φ, fun g A => ?_, fun x => ?_, fun i j => by simpa [val, single_apply, ite_and, apply_ite μ] using l i j, fun A => ?_, fun {α β} _ _ G => ?_⟩
  · simp only [val, Finset.smul_sum, smul_mul']
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [(l i j).fixed (g := spare g) (by rintro _ ⟨s, -, rfl⟩; simp), mv, mv, smul_move (g := spare g) fun t => by obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp]; rfl
  · simp [val, diagonal_apply, apply_ite μ, ← Finset.sum_mul, u.sum, mv x]
  · let S : Matrix o o R := .of fun i j => E j i
    have e : (Matrix.diagonal fun _ => Φ A) = S * A.map μ * S := by
      ext i l
      simp only [S, val, mul_apply, of_apply, map_apply, Finset.sum_mul, (c _ _ _).symm.right_comm, u.mul, diagonal_apply]
      split <;> simp [Finset.sum_comm (f := fun a b => E a b * μ (A a b))]
    simpa [Mx.rk_map (φ := μ) (norm_hom μ)] using (congrArg Mx.rk e).trans_le ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))
  rw [← Mx.rk_map (φ := μ) (norm_hom μ), show (Matrix.comp _ _ _ _ R G).map μ = ∑ k, (Matrix.of fun (p : α × o) i => if p.1 = i then E k p.2 else 0) * G.map Φ *
    Matrix.of fun j (p : β × o) => if p.1 = j then E p.2 k else 0 by ext; simp [Matrix.sum_apply, mul_apply, ← back, entry_apply], ← nsmul_eq_mul]
  refine (Finset.le_sum_of_subadditive (Mx.rk : Matrix (α × o) (β × o) R → ℝ) Mx.rk_zero.le Mx.rk_add_le _ _).trans (Finset.sum_le_card_nsmul .univ _ (Mx.rk (G.map Φ)) fun _ _ => ?_)
  grw [Mx.rk_mul_le_left, Mx.rk_mul_le_right]

theorem exists_iterated_filter {Ω : Type} (U : Ultrafilter Ω) : ∃ W : Ultrafilter (ℕ → Ω), ∀ (l) (P : (Fin l → Ω) → Ω → Prop), (∀ v, ∀ᶠ x : Ω in U, P v x) → ∀ᶠ w : ℕ → Ω in W, P (w ·) (w l) := by
  let box : Filter (ℕ → Ω) := ⟨{S | ∃ A : ∀ l, (Fin l → Ω) → Set Ω, (∀ l v, A l v ∈ U) ∧ ∀ w : ℕ → Ω, (∀ l, w l ∈ A l (w ·)) → w ∈ S}, ⟨_, fun _ _ => univ_mem, fun _ _ => trivial⟩,
    fun ⟨A, a, b⟩ l => ⟨A, a, fun ω m => l (b ω m)⟩, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, fun l v => inter_mem (a l v) (c l v), fun ω m => ⟨b ω (m · |>.1), d ω (m · |>.2)⟩⟩⟩
  have : box.NeBot := forall_mem_nonempty_iff_neBot.1 fun S ⟨A, a, b⟩ => by
    choose f m using fun l v => U.nonempty_of_mem (a l v)
    exact ⟨Nat.strongRec fun l w => f l fun i => w i i.2, b _ fun l => by rw [Nat.strongRec_eq]; exact m ..⟩
  refine ⟨.of box, fun l P h => Ultrafilter.of_le box ⟨Function.update (fun _ _ => univ) l fun v => {x | P v x}, fun k v => ?_, fun w m => by simpa using m l⟩⟩
  obtain rfl | n := eq_or_ne k l
  exacts [by rw [Function.update_self]; exact h v, by rw [Function.update_of_ne n]; exact univ_mem]

variable (C γ) in
def Hall (S : Set Site) (N : ℕ) (ω : ℝ) (M : Matrix α ι F) : Prop :=
  ∀ ⦃β : Type⦄ [Fintype β] (A : Matrix β ι C), (∀ i j, Lies S (A i j)) → Mx.rk A ≤ N * ω → ∃ x : Matrix ι γ C, A * x = 0 ∧ ω ≤ Mx.rk (M * x.map (emb C F))

variable {N : ℕ} {ω : ℝ} {M : Matrix α ι F}

theorem Hall.off (h : Hall C γ (even '' Sᶜ) N ω M) (s : S.Countable) (c : T.Countable) (l : ∀ i j, Lies T (M i j)) : Hall C γ (T \ even '' Sᶜ)ᶜ N ω M := fun β _ A o r => by
  obtain ⟨J, off⟩ : ∃ J : Site ↪ Site, ∀ t, J t ∉ S := let ⟨g, e⟩ := Site.exists_extend s odd.injective.injOn
    ⟨even.trans g.symm.toEmbedding, fun t m => by simpa using e _ m⟩
  obtain ⟨g, f, k⟩ := Free.exists_into (x := fun i j => A i j) c (lies_pi.2 fun i => lies_pi.2 (o i)) (J.trans even)
  obtain ⟨x, z, big⟩ := h (g • A) (fun i j => ((k.apply i).apply j).mono (by
    rintro t (m | ⟨t, rfl⟩); exacts [not_not.1 fun n => m.2 ⟨m.1, n⟩, ⟨_, off t, rfl⟩])) (by rwa [Mx.rk_copy])
  refine ⟨g⁻¹ • x, Matrix.ext fun i j => by simpa [mul_apply, Finset.smul_sum] using congrArg (g⁻¹ • · i j) z, big.trans_eq ((congrArg _ ?_).trans (Mx.rk_copy g))⟩
  ext; simp [mul_apply, Finset.smul_sum, (l _ _).fixed f]

variable (C F) [HasPoints C F]

theorem exists_points : ∃ (R : Type) (_ : OpField R) (j : C →ₒ R) (p : ℕ → F →ₒ R), (∀ l c, p l (emb C F c) = j c) ∧
    ∀ {α ι γ : Type} [Fintype γ] [Fintype α] [Fintype ι] {M : Matrix α ι F} {S N ω} (k : ℕ), S.Countable → 0 ≤ ω → Hall C γ (even '' Sᶜ) N ω M →
      ∃ θ : Fin N → R, Lies (range odd ∪ even '' S) θ ∧ N * ω ≤ Mx.rk (.of fun (q : α × Fin N) j => p (k + q.2) (M q.1 j) * θ q.2) := by
  obtain ⟨Ω, U, pt, h⟩ := HasPoints.points (K := C) (F := F)
  obtain ⟨W, later⟩ := exists_iterated_filter U
  obtain ⟨φ, val, con⟩ := h.exists_hom (.id C)
  choose p rep const using fun l => (h.comp (W := W) (f := (· l)) fun s m => later l (fun _ x => x ∈ s) fun _ => m).exists_hom (.id C)
  refine ⟨_, _, Power.diag W, p, const, fun {α ι γ} _ _ _ M S N ω k s pos hall => ?_⟩
  obtain ⟨V, -, v, l⟩ := (lies_pi.2 fun i => lies_pi.2 fun j => lies_prod.2 ⟨Nominal.lies (M i j), h.lies (M i j)⟩).exists_countable
  replace l i j := lies_prod.1 ((l.apply i).apply j)
  replace hall := hall.off s v (l · · |>.1)
  have t : (V ∩ even '' Sᶜ).Countable := v.mono inter_subset_left
  have key n : n ≤ N → ∃ g : Fin n → 𝔖, (∀ i, ∀ s ∈ V ∩ even '' Sᶜ, g i s = s) ∧ n * ω ≤ Mx.rk (.of fun (q : α × Fin n) j => g q.2 • p (k + q.2) (M q.1 j)) := by
    induction n with
    | zero => exact fun _ => ⟨1, nofun, by simp⟩
    | succ n ih =>
      intro le
      obtain ⟨g, fix, old⟩ := ih (by omega)
      obtain ⟨f, keep, away⟩ : ∃ f : 𝔖, (∀ s ∈ V ∩ even '' Sᶜ, f s = s) ∧ ∀ s ∈ ⋃ i, g i '' V, f s ∉ V \ even '' Sᶜ := by
        have c := (countable_iUnion fun i => v.image (g i)).mono (sdiff_subset (t := V ∩ even '' Sᶜ))
        obtain ⟨b, e⟩ := Site.exists_disjoint c v
        obtain ⟨f, x, y⟩ := Site.exists_glue₂ t c 1 b disjoint_sdiff_right (by simpa using e.mono_left inter_subset_left)
        refine ⟨f, x, fun s m n => ?_⟩
        by_cases i : s ∈ V ∩ even '' Sᶜ
        exacts [n.2 (x s i ▸ i.2), disjoint_left.1 e n.1 ⟨s, ⟨m, i⟩, (y s ⟨m, i⟩).symm⟩]
      obtain ⟨G, first, last⟩ : ∃ G : Fin (n + 1) → 𝔖, (∀ i, G i.castSucc = f * g i) ∧ G (.last n) = 1 := ⟨Fin.snoc (f * g ·) 1, by simp, by simp⟩
      refine ⟨G, Fin.lastCases (by simp [last]) fun i s m => by simp [first, fix i s m, keep s m], le_of_forall_sub_le fun ε z => ?_⟩
      have lim {n} (g : Fin n → 𝔖) := Rep.tendsto_rk fun (q : α × Fin n) j => (rep (k + q.2) (M q.1 j)).smul (g q.2)
      let A (u : Fin (k + n) → Ω) : Matrix (α × Fin n) ι C := .of fun q j => g q.2 • pt (u (q.2.natAdd k)) (M q.1 j)
      refine le_trans (le_min ((sub_le_self _ z.le).trans (by gcongr)) (by push_cast; linarith))
        (le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := N * ω)).min ((lim g).add_const (ω - ε))) (lim G) ?_)
      filter_upwards [later (k + n) (fun u y => Mx.rk (A u) ≤ N * ω → ∃ x : Matrix ι γ C, f • A u * x = 0 ∧ ω - ε ≤ Mx.rk (M.map (pt y) * x)) fun u =>
        eventually_imp_distrib_left.2 fun r => by
          obtain ⟨x, e, big⟩ := hall (f • A u) (fun q j => ((((l q.1 j).2.apply _).image (g q.2)).image f).mono
            (image_subset_iff.2 fun s m => away s (mem_iUnion.2 ⟨_, m⟩))) (by rwa [Mx.rk_copy])
          refine ((Rep.tendsto_rk fun i j => Rep.sum fun a => (val (M i a)).mul (.const (x a j))).eventually_const_le
            ((sub_lt_self ω z).trans_le (big.trans_eq ?_))).mono fun y l => ⟨x, e, l⟩
          rw [← Mx.rk_map (φ := φ) (by simp)]; congr 1; ext; simp [mul_apply, con]] with w good
      let B : Matrix (α × Fin (n + 1)) ι C := .of fun q j => G q.2 • pt (w (k + q.2)) (M q.1 j)
      have top : B.submatrix (Prod.map id Fin.castSucc) id = f • A (w ·) := by ext; simp [A, B, first, mul_smul]
      change min _ (Mx.rk (A (w ·)) + _) ≤ Mx.rk B
      obtain r | r := le_total (N * ω) (Mx.rk (A (w ·)))
      · exact min_le_of_left_le (r.trans (by rw [← Mx.rk_copy f, ← top]; exact Mx.rk_submatrix_le ..))
      obtain ⟨x, e, big⟩ := good r
      have := rk_rows B _ (·, .last n) (top ▸ e)
      rw [top, Mx.rk_copy, show B.submatrix (·, .last n) id = M.map (pt (w (k + n))) by ext; simp [B, last]] at this
      exact min_le_of_right_le (by linarith)
  obtain ⟨g, fix, big⟩ := key N le_rfl
  have swap (i : Fin N) : ∃ θ : (Power C W)ˣ, Lies (V ∩ even '' Sᶜ)ᶜ θ.1 ∧ ∀ a j, p (k + i) (M a j) * θ = θ * g i • p (k + i) (M a j) := by
    obtain ⟨x, all⟩ := countable_iff_exists_subset_range.1 (countable_range fun q : α × ι => g i • p (k + i) (M q.1 q.2))
    obtain ⟨θ, u, o, e⟩ := OpField.swaps (g i)⁻¹ _ x t fun s m => (g i).inv_eq_iff_eq.2 (fix i s m).symm
    exact ⟨u.unit, o, fun a j => let ⟨n, q⟩ := all ⟨(a, j), rfl⟩; by simpa [q] using (e n).symm⟩
  choose θ o e using swap
  obtain ⟨f, keep, o⟩ := Free.exists_into (x := fun i => (θ i).1) v (lies_pi.2 o) odd
  classical
  refine ⟨_, o.mono ?_, big.trans ((congrArg Mx.rk ?_).trans_le ((Mx.rk_mul_le_right (diagonal fun q : α × Fin N => (θ q.2)⁻¹.1) _).trans_eq (Mx.rk_copy f⁻¹)))⟩
  · intro t; obtain ⟨t, rfl⟩ | ⟨t, rfl⟩ := TestsBoundedBy.even_or_odd t <;> simp +contextual
  ext q j
  simp [inv_smul_eq_iff.2 (((p _).lies_iff.2 (l q.1 j).1).fixed keep).symm, e]

theorem exists_mean : ∃ (L : Type) (_ : OpField L) (j : C →ₒ L) (T : F →+* L), (∀ (g : 𝔖) x, T (spare g • x) = spare g • T x) ∧ (∀ c, T (ev (emb C F c)) = ev (j c)) ∧
    ∀ {α ι γ : Type} [Fintype γ] [Fintype α] [Fintype ι] {M : Matrix α ι F} {S N ω}, S.Countable → 0 < N → Hall C γ (even '' Sᶜ) N ω M →
      ∃ ξ, (∀ g : 𝔖, (∀ s ∈ S, g s = s) → spare g • ξ = ξ) ∧ N * ‖ξ‖ ≤ 1 ∧ ω ≤ Mx.rk (M.map (T · * ξ)) := by
  obtain ⟨R, _, j, p, const, gen⟩ := exists_points C F
  have (n : ℕ) : NeZero n.factorial := ⟨n.factorial_ne_zero⟩
  choose Φ smul even _ norm rank using fun n : ℕ => exists_folding R (Fin n.factorial)
  let T (n) : F →+* R := (Φ n).comp ((diagonalRingHom _ R).comp (RingHom.pi fun l => (p l.1).toRingHom))
  have val n x : T n x = Φ n (diagonal fun l => p l.1 x) := rfl
  refine ⟨_, inferInstance, (UltraPower.diag late).comp j, (UltraPower.mk late).comp (RingHom.pi T), fun g x => .trans (congrArg (UltraPower.mk late) (funext fun n => ?_)) (UltraPower.smul_mk ..).symm,
    fun c => .trans (congrArg (UltraPower.mk late) (funext fun n => ?_)) (map_ev (UltraPower.diag late) (j c)), fun {α ι γ} _ _ _ M S N ω s pos hall => ?_⟩
  · change T n _ = _ • T n x
    rw [val, val, ← smul]; congr 1; ext; simp [diagonal_apply]
  · change T n _ = ev (j c)
    simp only [val, map_ev, const, even]; exact move_self (lies_ev _) (by simp)
  obtain z | z := le_total ω 0
  · exact ⟨0, by simp, by simp, z.trans (Mx.rk_nonneg _)⟩
  choose θ o big using fun k => gen (N * k) s z hall
  have each : ∀ᶠ n in late, ∃ ξ, (∀ g : 𝔖, (∀ s ∈ S, g s = s) → spare g • ξ = ξ) ∧ N * ‖ξ‖ ≤ 1 ∧ ω ≤ Mx.rk (M.map (T n · * ξ)) := by
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop N)] with n le
    obtain ⟨b, e⟩ := exists_eq_mul_left_of_dvd (Nat.dvd_factorial pos le)
    let f : Fin b × Fin N ≃ Fin n.factorial := finProdFinEquiv.trans (finCongr e.symm)
    have card : (Fintype.card (Fin n.factorial) : ℝ) = b * N := by simp [e]
    have nz : (0 : ℝ) < b * N := card ▸ by simp [n.factorial_pos]
    let X : Matrix _ _ R := (Matrix.of fun u x => if (f.symm u).1 = x then θ x.1 (f.symm u).2 else 0) * Matrix.of fun x v => if f (x, ⟨0, pos⟩) = v then (1 : R) else 0
    refine ⟨Φ n X, fun g k => ?_, ?_, le_of_mul_le_mul_left ?_ nz⟩
    · rw [← smul]; congr 1; ext
      simp [X, mul_apply, Finset.smul_sum, fun x y => ((o x).apply y).fixed (g := spare g) (by rintro _ (⟨s, rfl⟩ | ⟨s, m, rfl⟩) ; exacts [by simp, by simp [k s m]])]
    · have := (norm n X).trans ((Mx.rk_mul_le_left ..).trans (Mx.rk_le_cols _))
      rw [card, Fintype.card_fin, mul_assoc] at this
      exact (mul_le_iff_le_one_right (pos_of_mul_pos_left nz N.cast_nonneg)).1 this
    let G := M.map fun x => (diagonal fun l : Fin n.factorial => p l.1 x) * X
    have := (Mx.rk_submatrix_le _ (fun q : (α × Fin N) × Fin b => (q.1.1, f (q.2, q.1.2))) fun q : ι × Fin b => (q.1, f (q.2, ⟨0, pos⟩))).trans (rank n G)
    rw [card, show G.map (Φ n) = M.map (T n · * Φ n X) from Matrix.ext fun _ _ => map_mul (Φ n) _ X] at this
    refine le_trans (le_trans (by simp [mul_assoc]) ((Finset.sum_le_sum fun (x : Fin b) _ => big x).trans_eq ((rk_blockDiagonal _).symm.trans (congrArg _ ?_)))) this
    ext ⟨⟨i, y⟩, x⟩ ⟨j, x'⟩
    have : (f (x, y)).1 = N * x + y := add_comm ..
    simp only [G, submatrix_apply, comp_apply, map_apply, diagonal_mul, this]
    obtain rfl | d := eq_or_ne x x' 
    exacts [by simp [X, mul_apply], by simp [X, mul_apply, blockDiagonal_apply, d]]
  obtain ⟨ξ, h⟩ := each.choice
  refine ⟨UltraPower.mk late ξ, fun g k => ?_, le_of_tendsto ((UltraPower.tendsto_rank late ξ).const_mul _) (h.mono fun _ h => h.2.1),
    (ge_of_tendsto (tendsto_rk_mk late fun i j n => T n (M i j) * ξ n) (h.mono fun _ h => h.2.2)).trans_eq (congrArg _ (Matrix.ext fun _ _ => map_mul (UltraPower.mk late) ..))⟩
  rw [UltraPower.smul_mk, ← sub_eq_zero, ← map_sub, UltraPower.mk_eq_zero]
  exact tendsto_const_nhds.congr' (h.mono fun n h => by simp [h.1 g k])

end FormsAsCovers.Summit.Weak.Mean
