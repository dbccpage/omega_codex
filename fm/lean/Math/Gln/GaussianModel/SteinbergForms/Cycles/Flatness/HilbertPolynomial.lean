import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.Paths
import Gln.GaussianModel.SteinbergForms.Cycles.Flatness.FiniteDifferences

noncomputable section
namespace SteinbergForms.Cycle.Flat
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function
open SteinbergForms.Minors.Modules (Fresh exists_fresh)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι κ : Type} [MulAction G P] {S : Variety Ω G P} [Fintype ι] [Fintype κ] [DecidableEq κ] {w : ℝ}

theorem delta_card (n) (u : ℕ → ℝ) : delta (fun s : Finset (Fin n) => u #s) univ univ = diff n u := by
  simp only [delta, card_univ_sdiff, Fintype.card_fin]
  rw [sum_powerset_apply_card fun j => (-1) ^ j * u (n - j), diff, ← sum_range_reflect, card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j m => ?_
  have l := mem_range_succ_iff.1 m
  simp [Nat.choose_symm l, Nat.sub_sub_self l]; ring

theorem exists_poly {f : (κ → Width) → ℝ} {r : ℝ} (h : ∀ x : κ → Width, (∀ k a, w ≤ x k a) → ∀ k, ∀ d : Width, d.Pos → ∀ n,
    diff n (fun j => f (x + (j : ℝ) • (Pi.single k d : κ → Width))) ∈ Set.Icc 0 (diff n fun j => r * ∏ i, G.vol ((x + (j : ℝ) • (Pi.single k d : κ → Width) : κ → Width) i))) :
    ∃ p : MvPolynomial (κ × Fin 2) ℝ, (∀ k, p.degreeOf k ≤ G.m) ∧ ∀ x, (∀ k, w ≤ x k) → f (curry x) = p.eval x := by
  refine exists_mvPolynomial fun x l ⟨k, a⟩ => ?_
  let V (x : κ → Width) := r * ∏ i, G.vol (x i); let y (t) : κ → Width := curry (update x (k, a) t); let e : κ → Width := Pi.single k 1
  have big {t} (b : w ≤ t) (i c) : w ≤ y t i c := by simp only [y, Function.curry, update_apply]; split; exacts [b, l _]
  have v (t) : Tendsto (fun ε : ℝ => V (y t + ε • e)) (𝓝[>] 0) (𝓝 (V (y t))) := (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left inf_le_left
  have c {t} (b : w ≤ t) : Tendsto (fun ε : ℝ => f (y t + ε • e)) (𝓝[>] 0) (𝓝 (f (y t))) := by
    have : ∀ᶠ ε : ℝ in 𝓝[>] 0, f (y t + ε • e) - f (y t) ∈ Set.Icc 0 (V (y t + ε • e) - V (y t)) := eventually_mem_nhdsWithin.mono fun ε p => by
      simpa only [diff_one, Nat.cast_one, Nat.cast_zero, one_smul, zero_smul, add_zero, Pi.single_smul] using h _ (big b) k (ε • 1) (fun _ => by simpa using p) 1
    exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero' (this.mono fun _ => And.left) (this.mono fun _ => And.right) (tendsto_sub_nhds_zero_iff.2 (v t)))
  have key {t δ} (b : w ≤ t) (p : 0 ≤ δ) (n) : diff n (fun j => f (y (t + j * δ))) ∈ Set.Icc 0 (diff n fun j => V (y (t + j * δ))) := by
    have z (ε j : ℝ) : y t + j • (Pi.single k (Pi.single a δ + ε • 1) : κ → Width) = y (t + j * δ) + (j * ε) • e := by
      ext i c; by_cases u : i = k <;> by_cases v : c = a <;> simp [y, e, Function.curry, u, v]; ring
    have lim {F : (κ → Width) → ℝ} (c : ∀ {t}, w ≤ t → Tendsto (fun ε : ℝ => F (y t + ε • e)) (𝓝[>] 0) (𝓝 (F (y t)))) :
        Tendsto (fun ε : ℝ => diff n fun j => F (y (t + j * δ) + (j * ε) • e)) (𝓝[>] 0) (𝓝 (diff n fun j => F (y (t + j * δ)))) :=
      tendsto_finsetSum _ fun j _ => .const_mul _ <| j.eq_zero_or_pos.elim (by rintro rfl; simp) fun q =>
        (c (le_add_of_le_of_nonneg b (by positivity))).comp (by simpa using TendstoNhdsWithinIoi.const_mul ((Nat.cast_pos (α := ℝ)).2 q) (tendsto_id (x := 𝓝[>] 0)))
    have := (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0)).mono fun ε q => h _ (big b) k (Pi.single a δ + ε • 1)
      (fun c => add_pos_of_nonneg_of_pos (by simp only [Pi.single_apply]; positivity) (by simpa using q)) n
    simp only [z] at this
    exact ⟨ge_of_tendsto (lim c) (this.mono fun _ => And.left), le_of_tendsto_of_tendsto (lim c) (lim fun _ => v _) (this.mono fun _ => And.right)⟩
  refine exists_polynomial (f := (f <| y ·)) (fun s b t _ c => by simpa [diff_one] using (key b (sub_nonneg.2 c) 1).1) fun t b δ p => (key b p.le _).1.antisymm' ?_
  have eq (t) : V (y t) = (Polynomial.C (r * ∏ i ∈ univ \ {(k, a)}, x i ^ G.m) * .X ^ G.m).eval t := by
    have : V (y t) = r * ∏ i, update x (k, a) t i ^ G.m := by simp [V, y, Fintype.prod_prod_type, DimGroup.vol, mul_pow, Function.curry]
    rw [this, prod_pow, prod_update_of_mem (mem_univ _), prod_pow]; simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  exact (key b p.le _).2.trans_eq (by simp only [eq]; exact diff_eval (Polynomial.natDegree_C_mul_X_pow_le ..) ..)

set_option maxHeartbeats 400000 in
theorem SplitsAt.exists_poly [IsRich Ω] [S.Smooth] {Y : Sheaf Ω G P ι} (s : SplitsAt S Y w) (pos : 0 < w) {U} (u : U.Countable) (o : Y.LiesOn U) (π : ι → κ) (g) :
    ∃ p : MvPolynomial (κ × Fin 2) ℝ, (∀ k, p.degreeOf k ≤ G.m) ∧ ∀ M x, Fresh S U M (curry x) →
      (∀ k, w + (2 * G.m * Fintype.card κ + 1) * Fintype.card (Σ _ : Unit, ι) * (w + w) ≤ x k) → Y.number M π g = p.eval x := by
  obtain _ | n := isEmpty_or_nonempty ι
  · refine ⟨.monomial (Finsupp.equivFunOnFinite.symm fun _ => G.m) (exc ⊤ Y.rel), fun k => MvPolynomial.degreeOf_le_iff.2 fun _ m => ?_, fun M x m _ => ?_⟩
    · rw [mem_singleton.1 (MvPolynomial.support_monomial_subset m)]; rfl
    have : Y.number M π g = exc ⊤ Y.rel * rk M.space / M.unit := by
      rw [← Cycle.excess_inf_eq_mul_rank (Class.top _) o.rel (On.mono M.on_space m.off.subset_compl_left)]; simp [Sheaf.number, Sheaf.null, Tuple.space, Tuple.unit, excess_eq_rank_sub_rank_inf₂, inf_left_idem]
    simp [this, M.rk_space, mul_div_assoc, M.unit_pos.ne', MvPolynomial.eval_monomial, Fintype.prod_prod_type, DimGroup.vol, mul_pow, m.width]
  let X : Scene κ Empty (fun _ : Unit => ι) S := ⟨⟨Empty.elim, Empty.elim, Empty.elim, (·.elim), 0, (·.elim)⟩, fun _ => Y, fun _ => π, fun _ => g, fun _ => U, w, pos,
    fun _ => n, fun _ => u, Subsingleton.pairwise, fun _ => o, fun _ => s⟩
  have load (k) : X.load k = 0 := by simp [Forest.load]
  set m : ℝ := (2 * G.m * Fintype.card κ + 1) * Fintype.card (Σ _ : Unit, ι) * (w + w)
  have fit {x : κ → Width} (l : ∀ k a, w + m ≤ x k a) : ∃ A, X.Fits A ∧ ∀ k, (A.frame k).width + (fun _ => X.margin k) = x k := by
    have le (k a) : w ≤ x k a - X.margin k := le_sub_iff_add_le.2 ((l k a).trans' (by unfold Scene.margin m; gcongr; exact card_le_univ _))
    obtain ⟨A, f⟩ := exists_fresh S X.countable' fun k a => pos.trans_le (le k a)
    exact ⟨A, ⟨⟨⟨f.mem, A.disjoint⟩, (·.elim), fun k => by simpa [load] using (A.frame k).width_pos.le⟩, f.off, fun _ _ => f.width _ ▸ le _⟩, fun k => by ext; simp [f.width]⟩
  obtain ⟨p, d, e⟩ := Flat.exists_poly (G := G) (w := w + m) (f := (X.hilbert · {{.inr ()}})) (r := rk X.space) fun x l k d q n => by
    obtain ⟨A, f, e⟩ := fit l
    have z (s : Finset (Fin n)) : (fun v => (A.frame v).width + ((fun _ => X.margin v) + ∑ _ ∈ s with k = v, d)) = x + (#s : ℝ) • (Pi.single k d : κ → Width) :=
      funext fun v => by rw [← add_assoc, e]; ext; by_cases h : k = v <;> simp [h]
    have h := (f.flat (fun _ : Fin n => k) (fun _ => q) fun _ a => by simpa [load] using Frame.width_pos _ a).2 {.inr ()}
    have y (s : Finset (Fin n)) := f.hilbert_empty (w := x + (#s : ℝ) • (Pi.single k d : κ → Width)) fun v a =>
      add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) (l v a)) (mul_nonneg (by positivity) ((Pi.single_nonneg (α := fun _ => Width) (i := k)).2 q.le v a))
    simp only [z, y] at h; rwa [← delta_card, ← delta_card]
  refine ⟨MvPolynomial.C Y.unit⁻¹ * p, fun k => (MvPolynomial.degreeOf_C_mul_le p k Y.unit⁻¹).trans (d k), fun M x f l => ?_⟩
  obtain ⟨A, a, -⟩ := fit (x := curry x) fun _ _ => l _
  rw [map_mul, MvPolynomial.eval_C, ← e x l, a.hilbert_eq ⟨Set.disjoint_iUnion_left.2 fun _ => f.off, f.mem, f.width⟩, Scene.corank, inv_mul_eq_div, div_div,
    mul_comm, Sheaf.number, show X.space = Y.space by simp [Scene.space, X], inf_singleton, sup_singleton, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  rw [(inf_le_inf_left _ (null_le_marked Y M π g)).antisymm (le_inf inf_le_left (inf_marked_le (o.mono f.off.subset_compl_right) π g)),
    show X.rel M.frame (.inr ()) = marked Y g (M.frame ∘ π) from rfl]

end SteinbergForms.Cycle.Flat
