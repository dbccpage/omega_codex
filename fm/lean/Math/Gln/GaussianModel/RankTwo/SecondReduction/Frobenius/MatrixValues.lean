import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.TensorFactors

noncomputable section
namespace RankTwoForms.Integers.Frobenius.Huge
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Legs.Exact
open scoped Kronecker
open Fintype (card)

variable {τ : Scale} {L Ω : Lin} [World L] [Tensor Ω] {W : AllFields τ L} {H : Huge Ω W} {f f' : H.J → L.Map Unit Unit} {g g' : Ω.Map Unit Unit} {c : ℝ}

theorem on_lim {ι : Type} [Finite ι] {X : H.J → L.Sub ι} {S} (h : ∀ j, On S (X j)) : On S (H.lim X) := H.point.on (on_ultralimit (.of_forall h))

theorem eventually_mem_integers_ultrafilter (a : Fld) : ∀ᶠ j in H.𝒰, a ∈ integralSubring₃ (H.q j) :=
  (H.tendsto_q.eventually (eventually_mem_integers_atTop a)).mono fun _ h => h

theorem hasValue_iff : H.HasValue f g ↔ Reduction.Reduces H.point.toSpec (ultralimitMap H.𝒰 f) g := by
  rw [HasValue, lim, ultralimit_graph]
  exact ⟨fun h => ⟨_, fun _ _ => Lin.Map.rel_graph, fun _ _ => h ▸ Lin.Map.rel_graph⟩,
    fun r => Lin.Sub.rel_ext fun x y => (r.rel_iff (fun _ _ => Lin.Map.rel_graph) x y).trans Lin.Map.rel_graph.symm⟩

namespace HasValue

theorem one : H.HasValue (fun _ => 1) 1 := hasValue_iff.2 (by rw [ultralimitMap_const, Hom.onMap_one]; exact .id)

theorem mul (h : H.HasValue f g) (k : H.HasValue f' g') : H.HasValue (fun j => f j * f' j) (g * g') := by
  simp only [hasValue_iff, Lin.Map.mul_eq_comp, ultralimitMap_comp] at *; exact h.comp k

theorem sub (h : H.HasValue f g) (k : H.HasValue f' g') : H.HasValue (fun j => f j - f' j) (g - g') := by
  have e {L : Lin} (f g : L.Map Unit Unit) : f - g = (Lin.Map.ofMat (.fst - .snd)).comp ((f.prod g).comp (.ofMat (.pair 1 1))) := by ext; simp
  have : ultralimitMap H.𝒰 (fun j => f j - f' j) = ultralimitMap H.𝒰 f - ultralimitMap H.𝒰 f' := Lin.Map.graph_injective <| by
    rw [← ultralimit_graph]; simp only [e, Lin.Map.graph_comp, Lin.Map.graph_prod, Lin.Map.graph_ofMat]; simp
  rw [hasValue_iff] at *; exact this ▸ h.sub k

theorem unique (h : H.HasValue f g) (k : H.HasValue f' g') (e : ∀ᶠ j in H.𝒰, f j = f' j) : g = g' := Lin.Map.graph_injective <|
  h.symm.trans ((congrArg _ (ultralimit_eq_iff.2 (tendsto_nhds_of_eventually_eq (e.mono fun _ e => by simp [e])))).trans k)

theorem value_eq (h : H.HasValue f g) : H.value f = g := unique (Classical.epsilon_spec ⟨g, h⟩) h (by simp)

theorem on (h : H.HasValue f g) {S} (k : ∀ j, (On S).HasMap (f j)) : (On S).HasMap g := by rw [Class.HasMap, ← h]; exact on_lim k

theorem range_le (h : H.HasValue f g) : g.range ≤ H.lim fun j => (f j).range := by
  rw [lim, ultralimit_image]
  exact Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 ((hasValue_iff.1 h).mapsTo (X := ⊤) (by simp) x (by simp))

theorem le_ker (h : H.HasValue f g) {X : H.J → L.Sub Unit} (l : ∀ j, X j ≤ (f j).ker) : H.lim X ≤ g.ker := fun x m => by
  have := (ultralimit_mono₄ (𝒰 := H.𝒰) (.of_forall l)).trans_eq (ultralimit_preimage ..)
  simpa using (hasValue_iff.1 h).mapsTo (Y := ⊥) (fun _ m => by simpa using this m) x m

theorem rk_le (h : H.HasValue f g) (l : ∀ᶠ j in H.𝒰, rk (f j).range ≤ c) : rk g.range ≤ c :=
  (rk_mono h.range_le).trans ((H.point.rk_eq _).trans_le (le_of_tendsto (tendsto_rk_ultralimit ..) l))

theorem of_rk (h : H.HasValue f g) {δ : H.J → ℝ} (t : Tendsto δ H.𝒰 (𝓝 0)) (l : ∀ᶠ j in H.𝒰, rk (f' j - f j).range ≤ δ j) : H.HasValue f' g :=
  (congrArg _ (ultralimit_eq_iff.2 (by simpa [Lin.Map.dist_graph] using (squeeze_zero' (by simp) l t).const_mul 2))).trans h

end HasValue

variable {α : H.J → τ → Type} [∀ j i, Fintype (α j i)] [∀ j i, DecidableEq (α j i)] {F : ∀ j, Factor W (α j)} {a b : ∀ j i, Matrix (α j i) (α j i) Fld}

variable (H F a g) in
structure Gives : Prop where
  admissible (j) : Adic.Admissible (a j)
  value : H.HasValue (fun j => act W (F j).chart (a j)) g

theorem divisible {θ : ℝ} (h : ∀ᶠ j in H.𝒰, ∀ᶠ i in τ.𝒰, ∃ n : ℤ, θ * τ.N i ≤ n ∧ Integral (H.q j) (((H.q j : ℕ) : Fld) ^ (-n) • a j i)) : Divisible H.𝒰 H.q θ a :=
  h.mono fun j h => h.mono fun i ⟨n, l, h⟩ u v => by
    have p : (1 : ℝ) ≤ (H.q j : ℕ) := mod_cast (H.q j).2.one_le
    have := mem_integers_iff_norm_emb_le_one.1 (h u v)
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul, map_zpow₀, map_natCast, Padic.norm_p_zpow, neg_neg] at this
    grw [neg_mul, ← neg_le_neg l, Real.rpow_neg (by positivity), Real.rpow_intCast, ← one_div, le_div_iff₀' (by positivity)]
    exact this

theorem gives_of_divisible (h : ∀ j, Adic.Admissible (a j)) (d : ∀ θ < 0, Divisible H.𝒰 H.q θ a) : ∃ g, H.Gives g F a := by
  choose G _ e using fun j => (F j).exists_frame
  exact (H.exists_value G (fun j => (h j).submatrix ((F j).equiv ·) ((F j).equiv ·)) fun θ l => (d θ l).mono fun _ h => h.mono fun _ h _ _ => h ..).imp
    fun g k => ⟨h, by simpa only [e] using! k⟩

theorem gives_zero (h : ∀ j, Adic.Admissible (a j)) {θ} (p : 0 < θ) (d : Divisible H.𝒰 H.q θ a) : H.Gives 0 F a := by
  choose G _ e using fun j => (F j).exists_frame
  exact ⟨h, by simpa only [e] using! H.value_zero G (fun j => (h j).submatrix ((F j).equiv ·) ((F j).equiv ·)) p (d.mono fun _ h => h.mono fun _ h _ _ => h ..)⟩

namespace Gives

theorem one : H.Gives 1 F (fun _ _ => 1) := ⟨fun _ => .one, by simpa only [Factor.full] using .one⟩

theorem mul (h : H.Gives g F a) (k : H.Gives g' F b) : H.Gives (g * g') F fun j i => a j i * b j i :=
  ⟨fun j => (h.1 j).mul (k.1 j) (F j).small.poly, by simpa only [op_mul _ _ (h.1 _) (k.1 _)] using h.2.mul k.2⟩

theorem sub (h : H.Gives g F a) (k : H.Gives g' F b) : H.Gives (g - g') F fun j i => a j i - b j i :=
  ⟨fun j => (h.1 j).sub (k.1 j), by simpa only [act_sub _ (h.1 _) (k.1 _)] using h.2.sub k.2⟩

theorem unique (h : H.Gives g F a) (k : H.Gives g' F b) (e : ∀ᶠ j in H.𝒰, ∀ᶠ i in τ.𝒰, a j i = b j i) : g = g' :=
  h.2.unique k.2 (e.mono fun j e => op_congr _ _ e (h.1 j))

theorem congr (h : H.Gives g F a) (e : ∀ j, ∀ᶠ i in τ.𝒰, a j i = b j i) : H.Gives g F b :=
  ⟨fun j => (h.1 j).congr (e j), by simpa only [op_congr _ _ (e _) (h.1 _)] using h.2⟩

theorem on (h : H.Gives g F a) {S : Set Site} (l : ∀ j, ↑(F j).chart.sites ⊆ S) : (On S).HasMap g := h.2.on fun j => On.mono (Matrices.on_act _ _ (h.1 j)) (l j)

theorem rk_le (h : H.Gives g F a) (l : ∀ x > c, ∀ᶠ j in H.𝒰, ∀ᶠ i in τ.𝒰, (a j i).rank ≤ x * card (α j i)) : rk g.range ≤ c :=
  le_of_forall_gt_imp_ge_of_dense fun x p => h.2.rk_le ((l x p).mono fun j => (F j).rk_le (h.1 j))

theorem left {β : H.J → τ → Type} [∀ j i, Fintype (β j i)] [∀ j i, DecidableEq (β j i)] {G : ∀ j, Factor W (β j)}
    {d : ∀ j, Disjoint ((F j).chart.sites : Set Site) (G j).chart.sites} (h : H.Gives g F a) : H.Gives g (fun j => (F j).tens (G j) (d j)) fun j i => a j i ⊗ₖ 1 :=
  ⟨fun j => (h.1 j).kronecker .one, by simpa only [Factor.act_left _ _ _ (h.1 _)] using h.2⟩

theorem right {β : H.J → τ → Type} [∀ j i, Fintype (β j i)] [∀ j i, DecidableEq (β j i)] {G : ∀ j, Factor W (β j)}
    {d : ∀ j, Disjoint ((G j).chart.sites : Set Site) (F j).chart.sites} (h : H.Gives g F a) : H.Gives g (fun j => (G j).tens (F j) (d j)) fun j i => 1 ⊗ₖ a j i :=
  ⟨fun j => .kronecker .one (h.1 j), by simpa only [Factor.act_right _ _ _ (h.1 _)] using h.2⟩

theorem reindex {β : H.J → τ → Type} [∀ j i, Fintype (β j i)] [∀ j i, DecidableEq (β j i)] {G : ∀ j, Factor W (β j)} {b} (h : H.Gives g F a)
    (e : ∀ j i, β j i → α j i) (onto : ∀ j i, (e j i).Surjective) (sites : ∀ j, (G j).chart.sites = (F j).chart.sites)
    (joins : ∀ j i u v x y, Joins (G j).chart u v x y ↔ Joins (F j).chart (e j i u) (e j i v) x y)
    (eq : ∀ j i u v, (b : ∀ j i, Matrix (β j i) (β j i) Fld) j i u v = a j i (e j i u) (e j i v)) : H.Gives g G b :=
  congr ⟨fun j => (h.1 j).submatrix (e j) (e j), by simpa only [act_submatrix _ (onto _) (sites _) (joins _)] using h.2⟩
    fun j => .of_forall fun i => (Matrix.ext (eq j i)).symm

theorem eq_zero (h : H.Gives g F a) {θ} (p : 0 < θ) (d : Divisible H.𝒰 H.q θ a) : g = 0 := h.unique (gives_zero h.1 p d) (by simp)

end Gives

theorem gives_value : (∃ g, H.Gives g F a) → H.Gives (H.value fun j => act W (F j).chart (a j)) F a | ⟨_, h⟩ => h.2.value_eq ▸ h

variable (F)

theorem exists_gives (h : ∀ j, Adic.Admissible (a j)) (int : ∀ᶠ j in H.𝒰, ∀ᶠ i in τ.𝒰, Integral (H.q j) (a j i)) : ∃ g, H.Gives g F a :=
  gives_of_divisible h fun _ l => divisible (int.mono fun _ h => h.mono fun _ h => ⟨0, by simpa using mul_nonpos_of_nonpos_of_nonneg l.le (Nat.cast_nonneg _),
    by simpa⟩)

variable {F} in
theorem Gives.eq_zero_of_smul (h : H.Gives g F a) {θ : τ → ℕ} (p : 0 < c) (r : (Width.N τ).Ratio θ c)
    (k : (∀ j, Adic.Admissible fun i => ((H.q j : ℕ) : Fld)⁻¹ ^ θ i • a j i) → ∃ g, H.Gives g F fun j i => ((H.q j : ℕ) : Fld)⁻¹ ^ θ i • a j i) : g = 0 := by
  have z (j i) : ((H.q j : ℕ) : Fld) ^ θ i ≠ 0 := pow_ne_zero _ (mod_cast (H.q j).2.ne_zero)
  obtain ⟨u, m⟩ := k fun j => (Digits.pow _ (.of_ratio r) fun _ _ _ => le_rfl).mul (h.1 j)
  have adm (j) : Adic.Admissible fun i => ((H.q j : ℕ) : Fld) ^ θ i • (1 : Matrix (α j i) (α j i) Fld) := (Digits.pow _ (.of_ratio r) fun _ _ _ => le_rfl).mul Digits.one.ite
  refine (h.unique ((gives_zero adm (half_pos p) (divisible (.of_forall fun j => ?_))).mul m) (by simp [z])).trans (zero_mul u)
  exact (r.eventually_const_lt (half_lt_self p)).mono fun i l => ⟨θ i, ((lt_div_iff₀ (Width.cast_pos ..)).1 l).le, by simpa [z] using Integral.one⟩

theorem exists_gives_of_poles (h : ∀ j, Adic.Admissible (a j)) {w : H.J → τ → ℕ} (short : ∀ j, Short (w j)) {δ : H.J → ℝ} (pos : ∀ j, 0 < δ j) (t : Tendsto δ H.𝒰 (𝓝 0))
    (poles : ∀ᶠ j in H.𝒰, ∀ᶠ i in τ.𝒰, Integral (H.q j) (((H.q j : ℕ) : Fld) ^ w j i • a j i) ∧ ∃ t : ℕ, Poles (H.q j) (a j i) t ∧ t ≤ δ j * τ.N i * card (α j i)) :
    ∃ g, H.Gives g F a := by
  let θ (j i) := ⌈√(δ j) * τ.N i⌉₊
  let q (j) : Fld := (H.q j : ℕ)
  have p (j i) : 0 < √(δ j) * τ.N i := mul_pos (Real.sqrt_pos.2 (pos j)) (mod_cast τ.N_pos i)
  have ex (j i) : ∃ A : Matrix (α j i) (α j i) ℤ, (∀ u v, |A u v| ≤ (H.q j : ℕ) ^ w j i) ∧
      ((Integral (H.q j) (q j ^ w j i • a j i) ∧ ∃ t : ℕ, Poles (H.q j) (a j i) t ∧ t ≤ δ j * τ.N i * card (α j i)) →
      (A.map ((↑) : ℤ → Fld)).rank ≤ √(δ j) * card (α j i) ∧ Integral (H.q j) (q j ^ θ j i • a j i - a j i * A.map ((↑) : ℤ → Fld))) := by
    by_contra! n
    obtain ⟨⟨int, t, k, l⟩, -⟩ := n 0 (by simp)
    obtain ⟨A, x, y, z⟩ := k.exists_rank (Nat.ceil_pos.2 (p j i)) int
    refine (n A x).2 (le_of_mul_le_mul_left ?_ (p j i)) z
    rify at y; grw [← Nat.le_ceil, l] at y
    grw [y]; rw [mul_mul_mul_comm, Real.mul_self_sqrt (pos j).le, mul_assoc]
  choose A bound spec using ex
  replace spec := poles.mono fun j h => h.mono (spec j)
  replace t : Tendsto (fun j => √(δ j)) H.𝒰 (𝓝 0) := by simpa using t.sqrt
  have r (j) := (Width.N τ).ratio_ceil (Real.sqrt_nonneg (δ j))
  have adm (j) : Adic.Admissible fun i => (q j)⁻¹ ^ θ j i • a j i * (A j i).map ((↑) : ℤ → Fld) :=
    Adic.Admissible.mul ((Digits.pow _ (Short.of_ratio (r j)) fun _ _ _ => le_rfl).mul (h j)) (Digits.int (H.q j).2.pos (short j) (.of_forall (bound j))) (F j).small.poly
  obtain ⟨g, v⟩ := gives_of_divisible (F := F) (fun j => (h j).sub (adm j)) fun x l => divisible <| by
    filter_upwards [spec, t.eventually_lt_const (neg_pos.2 l)] with j spec l
    filter_upwards [spec, (r j).eventually_lt_const l] with i spec l
    refine ⟨-θ j i, by have : θ j i < -x * τ.N i := (div_lt_iff₀ (Width.cast_pos ..)).1 l; push_cast; linarith, ?_⟩
    simpa [smul_sub, smul_smul, (H.q j).2.ne_zero, q] using spec.2
  refine ⟨g, h, v.2.of_rk t (spec.mono fun j s => ?_)⟩
  rw [act_sub _ (h j) (adm j), sub_sub_cancel]
  exact (F j).rk_le (adm j) (s.mono fun i s => le_trans (Nat.cast_le.2 (Matrix.rank_mul_le_right ..)) s.1)

end RankTwoForms.Integers.Frobenius.Huge
