import Gln.GaussianModel.QuaternionForms.Spectral.Rigid.Reductions
import Gln.GaussianModel.QuaternionForms.ValuedFieldLimits.Ultraproduct.Theorems

noncomputable section
namespace QuaternionForms.Rigid
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped NNReal

variable {k R E F ι : Type} [OpField k] [NRing R] [VField E] [VField F] {σ τ : R →ₙ+* 𝒪 E} {t : ℝ≥0 → R → ℝ} {Φ : Formula R} {ε : ℝ} {c : k →ᵣ R}

theorem exists_swap (h : c.Serves) (g : 𝔖) {A : Set R} (n : A.Countable) (T : Set Site := ∅) (m : T.Countable := by simp)
    (f : ∀ s ∈ T, g s = s := by simp) : ∃ θ : kˣ, Lies Tᶜ (θ : k) ∧ ∀ a ∈ A, c θ * a = g • a * c θ := by
  obtain ⟨x, l⟩ := countable_iff_exists_subset_range.1 n
  obtain ⟨_, ⟨θ, rfl⟩, p, e⟩ := h g T x m f
  exact ⟨θ, p, fun a m => let ⟨n, q⟩ := l m; q ▸ e n⟩

theorem Hom.sum_rks {n : 𝒪 E} (h : Hom τ σ n) {e : ι → R} (o : OrthogonalIdempotents e) (S : Finset ι) :
    ∑ i ∈ S, ‖red (σ (e i) * n)‖ = ‖red (σ (∑ i ∈ S, e i) * n)‖ := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S m q =>
    have z : (∑ j ∈ S, e j) * e i = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun j l => o.ortho (ne_of_mem_of_not_mem l m)
    rw [Finset.sum_cons, Finset.sum_cons, q, map_add, add_mul, map_add, rank_add_of_blocks (e := red (σ (e i))) (f := red (τ (e i)))] <;>
      simp only [← map_mul, assoc (h.eq _).symm, ← mul_assoc, (o.idem i).eq, o.mul_sum_of_notMem m, z, map_zero, zero_mul]

section
variable {U : Ultrafilter ι} {E : ι → Type} [∀ i, VField (E i)] (Λ : Lim U E F)

theorem tendsto_vol {x : ∀ i, 𝒪 (E i)} (l : Lies univ x) (s) : Tendsto (fun i => vol s (x i)) U (𝓝 (vol s (Λ.int x))) :=
  ((Λ.lawTo (.int x l)).tendsto_lenTo s).const_sub _

theorem exists_limit {σ : ∀ i, R →ₙ+* 𝒪 (E i)} {t' : ι → ℝ≥0 → R → ℝ} (g : ∀ i, Good (t' i) (σ i)) (h : Tendsto t' U (𝓝 t))
    (x : R → ∀ i, 𝒪 (E i)) (l : ∀ a, Lies univ (x a)) (e : ∀ a, ∀ᶠ i in U, x a i = σ i a) :
    ∃ τ : R →ₙ+* 𝒪 F, Good t τ ∧ ∀ a, τ a = Λ.int (x a) := by
  have T a := Tight.int (l := U) (x a) (l a)
  let τ := AddMonoidHom.mk' (fun a => Λ.int (x a)) fun a b => 𝒪.ext <| .trans (Λ.congr (by
    filter_upwards [e a, e b, e (a + b)]; simp +contextual) (T _).lies ((T a).add (T b)).lies) (Λ.map_add (T a) (T b))
  refine ⟨⟨⟨τ, fun a b => 𝒪.ext ?_⟩, τ.map_zero, τ.map_add⟩, ⟨fun s a => ?_⟩, fun _ => rfl⟩
  · exact .trans (Λ.congr (by filter_upwards [e a, e b, e (a * b)]; simp +contextual) (T _).lies ((T a).mul (T b)).lies) (Λ.map_mul (T a) (T b))
  · refine tendsto_nhds_unique (tendsto_vol Λ (l a) s) ((((Λ.lawTo (T 1)).tendsto_rank_idem ?_).mul ((h.apply_nhds s).apply_nhds a)).congr' ?_)
    · filter_upwards [e 1]; simp +contextual [← 𝒪.coe_mul]
    · filter_upwards [e 1, e a]; simp +contextual [(g _).vol]

end

variable [Powers R] [HasConst R]

theorem IsRigid.exists_small (r : IsRigid t) (g : Good t σ) (proper : ¬Φ.Mem σ (σ 1)) {τ : ℕ → R →ₙ+* 𝒪 E} (G : ∀ m, Good t (τ m)) {n u : ℕ → 𝒪 E}
    (h : ∀ m, ∃ υ, Hom (τ m) υ (n m)) (M : ∀ m, Φ.Mem (τ m) (u m)) (step : ∀ m, n (m + 1) = n m * u m) (p : 0 < ε) : ∃ m, ‖red (n m)‖ < ε := by
  by_contra! big
  obtain ⟨F, _, Λ, -⟩ := exists_lim (hyperfilter ℕ) fun _ => E
  obtain ⟨ρ, G, e⟩ := exists_limit Λ G tendsto_const_nhds (fun a m => τ m a) (fun _ => Nominal.lies _) (by simp)
  simp only [← Λ.intHom_apply] at e
  choose υ h using h
  obtain ⟨_, χ, d, -, N, z⟩ := exists_dissection_invariant_kernel (σ := ρ) (n := Λ.intHom n) (by rw [e, ← map_mul]; exact congrArg _ (funext fun m => (h m).right))
    fun a => ⟨Λ.intHom (υ · a), by rw [e, ← map_mul, ← map_mul]; exact congrArg _ (funext fun m => (h m).eq a)⟩
  obtain ⟨y, q⟩ := dvd_of_vol (x := Λ.intHom n) (y := Λ.intHom u) fun s => by
    have := tendsto_atTop_ciInf (f := fun m => vol s (n m)) (antitone_nat_of_succ_le fun m => step m ▸ vol_mul_left ..)
      ⟨0, forall_mem_range.2 fun _ => vol_nonneg ..⟩
    rw [← map_mul, Λ.intHom_apply, tendsto_nhds_unique (tendsto_vol Λ (Nominal.lies n) s) (this.mono_left Nat.hyperfilter_le_atTop)]
    exact (tendsto_nhds_unique (tendsto_vol Λ (Nominal.lies (n * u)) s)
      (by simpa [step] using ((tendsto_add_atTop_iff_nat 1).2 this).mono_left Nat.hyperfilter_le_atTop)).ge
  replace M : Φ.Mem ρ (Λ.intHom u) := by
    choose y a b using fun m => Formula.mem_iff.1 (M m)
    obtain ⟨_, M⟩ : Φ.Mem (fun a m => τ m a) u := Formula.mem_iff.2 ⟨swap y, by simp [funext_iff, swap, a, b]⟩
    exact ⟨_, by simpa only [← e] using M.ringHom Λ.intHom⟩
  refine proper ((r.good G d).2.mem_one g ?_ ?_)
  · rw [N]; exact p.trans_le (((Λ.lawTo (.int n)).le_rks (.of_forall (by simpa using big))).trans (rks_le_rank 0 _))
  · have := z (Λ.intHom u * y - 1) (by rw [mul_sub, ← mul_assoc, ← q]; simp)
    rw [mul_sub, sub_eq_zero, mul_one] at this
    exact this ▸ (M.mul y).left fun a _ => d.hom_quot.eq a

theorem IsRigid.exists_meet (r : IsRigid t) (g : Good t σ) (l : ‖(σ 1 : E)‖ ≤ 1 / 2) (proper : ¬Φ.Mem σ (σ 1)) (f : Frame) (p : 0 < ε) :
    ∃ m τ n, Hom τ ((shift f 1)^[m] σ) n ∧ ‖red n‖ < ε ∧
      ∀ z, red (σ 1) ∣ z → (∀ i < m, ∃ w, Φ.Mem (shift f 0 ((shift f 1)^[i] σ)) w ∧ red w = z) → red n ∣ z := by
  choose! τ u G L h M gen using fun (σ : R →ₙ+* 𝒪 E) g l => r.exists_generator (σ := σ) g l f Φ
  let n : ℕ → 𝒪 E := Nat.rec (σ 1) fun m n => n * u (τ^[m] σ)
  have A m : Good t (τ^[m] σ) ∧ ‖(τ^[m] σ 1 : E)‖ ≤ 1 / 2 ∧ Hom (τ^[m] σ) ((shift f 1)^[m] σ) (n m) ∧ Good t ((shift f 1)^[m] σ) ∧
      (shift f 1)^[m] σ 1 = σ 1 := by
    induction m with
    | zero => exact ⟨g, l, ⟨by simp [n], mul_unit⟩, g, rfl⟩
    | succ m i =>
      obtain ⟨a, b, c, d, e⟩ := i
      simp only [iterate_succ_apply']
      exact ⟨G _ a b, L _ a b, (c.shift f 1).mul (h _ a b), d.shift f 1, by simpa⟩
  choose a b c d e using A
  obtain ⟨m, s⟩ := r.exists_small g proper (fun m => (a m).shift f 0) (fun m => ⟨_, (c m).shift f 0⟩) (fun m => M _ (a m) (b m)) (fun _ => rfl) p
  refine ⟨m, _, _, c m, s, fun z o q => ?_⟩
  clear s
  induction m with
  | zero => exact o
  | succ m i =>
    obtain ⟨w, W, rfl⟩ := q m m.lt_succ_self
    exact r.red_dvd ((a m).shift f 0) ((d m).shift f 0) (by simp only [shift_apply, fresh_one, e]; linarith [b m]) ((c m).shift f 0)
      (gen _ (a m) (b m)) W (i fun j l => q j (by omega))

omit [Powers R] [HasConst R] in
theorem exists_perm (f : Frame) (Φ : Formula R) {u : R} (p : (fun a : Φ.coeffs => a.1) ⫫ u) {i m : ℕ} (l : i < m) :
    ∃ g : 𝔖, (∀ a ∈ Φ.coeffs, g • a = (fresh f 1)^[i] (fresh f 0 a)) ∧ g • u = (fresh f 1)^[m] u := by
  have F {α : Type} [Finite α] (j) (x : α → R) (y : R) : ∃ g : 𝔖, (∀ a, g • x a = fresh f j (x a)) ∧ g • y = fresh f j y := by
    obtain ⟨g, e⟩ := exists_fresh_eq f j (x, y)
    simp only [fresh_pair, Prod.smul_mk, Prod.mk.injEq] at e
    exact ⟨g, fun a => (congrFun e.1 a).symm.trans (map_move _ (fun x : α → R => x a) (fun _ _ => rfl) x), e.2.symm⟩
  obtain _ | m := m
  · omega
  rw [iterate_succ_apply']
  induction i generalizing m with
  | zero =>
    obtain ⟨h, e⟩ : ∃ h : 𝔖, (fresh f 1)^[m + 1] u = h • u :=
      Iterate.rec (fun y => ∃ h : 𝔖, y = h • u) ⟨1, by simp⟩ (fun y ⟨h, e⟩ => let ⟨g, q⟩ := exists_fresh_eq f 1 y; ⟨g * h, by rw [q, e, mul_smul]⟩) _
    obtain ⟨g, q⟩ := exists_fresh_eq f 0 fun a : Φ.coeffs => a.1
    rw [iterate_succ_apply'] at e
    obtain ⟨j, a, b⟩ := p.exists_glue (g := g) (h := h) (by rw [← e, ← q]; exact fresh_apart_fresh f zero_ne_one ..)
    exact ⟨j, fun r m => (congrFun (a.trans q.symm) ⟨r, m⟩).trans (map_move _ (fun x : Φ.coeffs → R => x ⟨r, m⟩) (fun _ _ => rfl) _), b.trans e.symm⟩
  | succ i h =>
    obtain _ | m := m
    · omega
    obtain ⟨g, a, b⟩ := h m (by omega)
    obtain ⟨j, c, d⟩ := F 1 (fun a : Φ.coeffs => g • a.1) (g • u)
    exact ⟨j * g, fun r m => by rw [mul_smul, c ⟨r, m⟩, a r m, iterate_succ_apply'], by rw [mul_smul, d, b, iterate_succ_apply']⟩

def Transverse (c : k →ᵣ R) (σ : R → 𝒪 E) : Prop :=
  ∀ Φ : Formula R, ¬Φ.Mem σ (σ 1) → ∀ ε > 0, ∃ q ≠ 0, ∀ w, Φ.Mem σ w → red (σ (c q)) ∣ red w → ‖red w‖ ≤ ε * ‖q‖

theorem IsRigid.transverse (r : IsRigid t) (s : c.Serves) (g : Good t σ) (l : ‖(σ 1 : E)‖ ≤ 1 / 2) : Transverse c σ := by
  intro Φ proper ε p
  let f : Frame := default
  have S m (σ : R →ₙ+* 𝒪 E) a : (shift f 1)^[m] σ a = σ ((fresh f 1)^[m] a) := by
    induction m generalizing σ with
    | zero => rfl
    | succ m h => rw [iterate_succ_apply, h, iterate_succ_apply']; rfl
  obtain ⟨m, τ, n, h, small, meet⟩ := r.exists_meet g l proper f p
  obtain ⟨u, mul, -, rk, ap⟩ := exists_units k (Fin (m + 1)) fun a : Φ.coeffs => a.1
  obtain ⟨i, -, I⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (g := fun i => ε * ‖u i i‖) <|
    (h.sum_rks (e := fun i => c (u i i)) ⟨fun i => by simp [IsIdempotentElem, ← map_mul, mul], fun i j d => by simp [← map_mul, mul, d]⟩ _).trans_le <| by
      grw [map_mul, rank_mul_le_right, small]; simp [rk]; field_simp; rfl
  rw [S] at I
  set e := (fresh f 1)^[m] (c (u i i))
  have (j : Fin (m + 1)) : ∃ θ : kˣ, c θ * c (u i i) = e * c θ ∧ (j < m → ∀ a ∈ Φ.coeffs, c θ * a = (fresh f 1)^[j] (fresh f 0 a) * c θ) := by
    obtain rfl | pos := m.eq_zero_or_pos
    · exact ⟨1, by simp [e]⟩
    obtain ⟨g, a, b⟩ := exists_perm f Φ (c.apart ((ap.apply i).apply i)).symm (Nat.mod_lt j pos)
    obtain ⟨θ, -, q⟩ := exists_swap s g (to_countable (insert (c (u i i)) Φ.coeffs))
    exact ⟨θ, by rw [q _ (.inl rfl), b], fun l x m => by rw [q _ (.inr m), a x m, Nat.mod_eq_of_lt l]⟩
  choose θ A B using this
  let q := ∑ j, u j i * ↑(θ j)⁻¹
  have Q j : u i j * q = u i i * ↑(θ j)⁻¹ := by simp [q, Finset.mul_sum, ← mul_assoc, mul]
  have E j : c (θ j * u i j * q) = e := by rw [mul_assoc, Q, ← mul_assoc, map_mul, map_mul, A, mul_assoc, ← map_mul]; simp
  have N : ‖u i i‖ ≤ ‖q‖ := by simpa [Q] using rank_mul_le_mid (u i i) q (θ i)
  have R : c q * e = c q := by
    simp only [q, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [← E j, assoc (Q j), ← map_mul]; simp only [← mul_assoc, Units.inv_mul_cancel_right, mul, if_true]
  refine ⟨q, norm_pos_iff.1 (N.trans_lt' (by rw [rk]; simp; positivity)), fun w W ⟨z, Z⟩ => ?_⟩
  obtain ⟨y, Y⟩ := meet (red (σ e) * z) (.mul_right (map_dvd _ (map_dvd _ (one_dvd e))) _) fun j l =>
    ⟨σ (c (θ ⟨j, by omega⟩ * u i ⟨j, by omega⟩)) * w, W.left fun a M => by
      rw [shift_apply, S, ← map_mul, ← map_mul, map_mul c, ← mul_assoc, ← B ⟨j, by omega⟩ l a M]
      exact congrArg σ ((c.apart ((((ap.symm.apply ⟨a, M⟩).symm).apply i).apply _)).comm.right_comm _).symm,
      by rw [map_mul, Z, ← mul_assoc]; simp only [← map_mul, E]⟩
  have : red w = red (σ (c q)) * red (σ e * n) * y := by
    rw [map_mul, mul_assoc, mul_assoc, ← Y]; simp only [← mul_assoc, ← map_mul, R, Z]
  grw [this, rank_mul_le_mid, I, N]

theorem IsRigid.exists_transverse (r : IsRigid t) (s : c.Serves) (g : Good t σ) (o : 0 < ‖(σ 1 : E)‖) :
    ∃ υ : R →ₙ+* 𝒪 E, Good t υ ∧ υ 1 = 1 ∧ Transverse c υ := by
  obtain ⟨τ, g, l⟩ := g.exists_rank o (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨υ, i, p, j, q, G, -, hp, -, hq, e, n, -⟩ := g.exists_sum g (by linarith)
  refine ⟨υ, G, eq_one_of_rank (by linarith), fun Φ proper ε pos => ?_⟩
  obtain ⟨d, n, h⟩ := r.transverse s g l.le Φ (fun m => proper (g.mem_one G (by linarith) m)) _ (half_pos pos)
  refine ⟨d, n, fun w W ⟨z, Z⟩ => ?_⟩
  have K {p} (k : Hom υ τ p) := h _ (W.left fun a _ => k.eq a) ⟨red p * z, by rw [map_mul, Z]; simp only [← mul_assoc, ← map_mul, k.eq]⟩
  grw [← W.unit, ← e, add_mul, map_add, norm_add_le, mul_assoc, mul_assoc, map_mul, map_mul _ j, rank_mul_le_right, rank_mul_le_right (red j), K hp, K hq]
  linarith

end QuaternionForms.Rigid
