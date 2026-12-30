import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.Configurations
import Gln.GaussianModel.SteinbergForms.Deformation.Tubes.ShortCokernel

noncomputable section

namespace SteinbergForms.Deform

open Filter Topology GaussianFoundations Maass RankTwoForms SteinbergRankThree SteinbergRankThree.Half SteinbergRankThree.Half.Coef Matrix Submodule Tube
open Fintype (card)
open scoped Kronecker

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} {θ ε ε' : ℝ} {𝕜 : Coef}

namespace Tube

def depth (θ : ℝ) (i : σ) : ℕ := ⌊θ * σ.N i⌋₊

theorem ellPow_eq (h : 0 ≤ θ) (i : σ) : ellPow θ i = (ℓ : Cl) ^ depth θ i := by
  rw [ellPow, ← Int.natCast_floor_eq_floor (by positivity), zpow_natCast, depth]

theorem tendsto_N (σ : Scale) : Tendsto (fun i => (σ.N i : ℝ)) σ.𝒰 atTop := tendsto_natCast_atTop_iff.2 σ.tendsto_N

theorem N_pos (σ : Scale) : ∀ᶠ i in σ.𝒰, (0 : ℝ) < σ.N i := (tendsto_N σ).eventually_gt_atTop 0

theorem tendsto_depth (h : 0 ≤ θ) : Tendsto (fun i : σ => (depth θ i / σ.N i : ℝ)) σ.𝒰 (𝓝 θ) := (tendsto_nat_floor_mul_div_atTop h).comp (tendsto_N σ)

def Close (s s' : ℕ → σ → Configuration₂ 𝕜 α) (θ ε : ℝ) : Prop := ∀ ε' > ε, ∃ B, ∀ᶠ i in σ.𝒰, (s (depth θ i) i).Like (s' (depth θ i) i) B (ε' * σ.N i)

namespace Close

variable {s s' s'' : ℕ → σ → Configuration₂ 𝕜 α}

theorem symm (h : Close s s' θ ε) : Close s' s θ ε := fun e l => (h e l).imp fun _ h => h.mono fun _ => .symm

theorem mono (h : Close s s' θ ε) (l : ε ≤ ε') : Close s s' θ ε' := fun e k => h e (l.trans_lt k)

theorem trans (h : Close s s' θ ε) (k : Close s' s'' θ ε') : Close s s'' θ (ε + ε') := fun e l => by
  obtain ⟨B, h⟩ := h ((e + ε - ε') / 2) (by linarith)
  obtain ⟨B', k⟩ := k ((e + ε' - ε) / 2) (by linarith)
  exact ⟨B * B', (h.and k).mono fun _ h => (h.1.trans h.2).mono le_rfl (by linarith)⟩

theorem of_forall (h : ∀ ε' > ε, Close s s' θ ε') : Close s s' θ ε := fun e l => (exists_between l).elim fun _ k => h _ k.1 e k.2

end Close

theorem columns_le_one {m n : Type*} {a : Matrix m n Cl} : 𝕜.columns a ≤ 𝕜.cube m 1 ↔ Entries 𝕜.int a := by
  simpa using columns_le_cube' (a := a) (one_mem 𝕜) one_ne_zero

theorem map_curry_columns {I m : Type} [Fintype I] [DecidableEq I] [Fintype m] (a : Matrix m m Cl) :
    (𝕜.columns ((1 : Matrix I I Cl) ⊗ₖ a)).map (LinearEquiv.curry 𝕜.int Cl I m).1 = pi .univ fun _ => 𝕜.columns a := by
  have e (x) (p : I × m) : (((1 : Matrix I I Cl) ⊗ₖ a) *ᵥ x) p = (a *ᵥ fun v => x (p.1, v)) p.2 := by
    simp [mulVec, dotProduct, Fintype.sum_prod_type_right, one_apply]
  ext x
  simp only [mem_map_equiv, Submodule.mem_pi, Set.mem_univ, forall_const, mem_columns, Classical.skolem, funext_iff, e]
  exact ⟨fun ⟨y, a, b⟩ => ⟨y.curry, fun i => ⟨fun _ => a _, fun u => b (i, u)⟩⟩, fun ⟨y, h⟩ => ⟨y.uncurry, fun p => (h p.1).1 p.2, fun p => (h p.1).2 p.2⟩⟩

end Tube

namespace Fibre

variable (p q : Fibre σ α)

abbrev conf (𝕜 : Coef) (u : σ → ℝ) (D : ℕ) (i : σ) : Configuration₂ 𝕜 α :=
  ⟨p.Row i → Cl, 𝕜.cube _ 1, 𝕜.cube _ (ℓ ^ D) ⊔ ⨆ j, 𝕜.columns (p.rel j i), fun a => 𝕜.columns (p.gen a i), u i⟩

def _root_.SteinbergForms.Deform.Space.HasUnit (V : Space σ) (u : σ → ℝ) : Prop := Tendsto (fun i => card (V.Row i) / u i) σ.𝒰 (𝓝 V.size)

variable [Fintype α] {u u' : σ → ℝ}

theorem near_pow (V : Space σ) {D i} (l : (p.conf 𝕜 u D i).bot ≤ (p.conf 𝕜 u D i).top) :
    ((p.multiple V).conf 𝕜 u D i).Near ((p.conf 𝕜 u D i).pow (V.Row i)) 0 := by
  let f := LinearEquiv.curry 𝕜.int Cl (V.Row i) (p.Row i)
  have t (c) : (𝕜.cube _ c).map f.1 = pi .univ fun _ => 𝕜.cube _ c := by ext; simp [mem_cube, f]
  have b : ((p.multiple V).conf 𝕜 u D i).bot.map f.1 = pi .univ fun _ => (p.conf 𝕜 u D i).bot := by
    dsimp only; rw [Submodule.map_sup, pi_sup, t, ← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]; congr 1
    induction (Finset.univ : Finset p.Rel) using Finset.cons_induction with
    | empty => simp
    | cons a s _ h => simp only [Finset.sup_cons, Submodule.map_sup, pi_sup, h, f, map_curry_columns]
  have s (a) := map_curry_columns (𝕜 := 𝕜) (I := V.Row i) (p.gen a i)
  have k {X Y} (e : Submodule.map f.1 X = Y) (x) : f.symm x ∈ X ↔ x ∈ Y := by rw [← e, mem_map_equiv]
  have k' {X Y} (e : Submodule.map f.1 X = Y) (x) : f x ∈ Y ↔ x ∈ X := by rw [← k e, f.symm_apply_apply]
  exact ⟨Configuration₂.le_of_equiv f.symm (fun x m => (k' (t 1) x).1 (pi_mono (fun _ _ => l) ((k' b x).2 m))) (k (t 1)) (fun x => (k b x).2) fun a x => (k (s a) x).2,
    Configuration₂.le_of_equiv f (pi_mono fun _ _ => l) (k' (t 1)) (fun x => (k' b x).2) fun a x => (k' (s a) x).2⟩

variable {p q}

theorem bot_le_top {D i} (l : ∀ j, Entries 𝕜.int (p.rel j i)) : (p.conf 𝕜 u D i).bot ≤ 𝕜.cube _ 1 :=
  sup_le (cube_mono (by simpa using (mem_int'.1 (pow_mem (natCast_mem 𝕜.int ℓ) D)).2)) (iSup_le fun j => columns_le_one.2 (l j))

theorem exists_maps (t : 0 ≤ θ) {i e} (l : ∀ j, Entries 𝕜.int (p.rel j i)) (l' : ∀ j, Entries 𝕜.int (q.rel j i)) (g : ∀ a, Entries 𝕜.int (q.gen a i))
    (h : (p.conf 𝕜 u (depth θ i) i).ConfigurationLe (q.conf 𝕜 u' (depth θ i) i) e) : ∃ U E, p.Maps q 𝕜 i U E θ e := by
  obtain ⟨ρ, Z, h⟩ := h
  have r : p.rels 𝕜 θ i = (p.conf 𝕜 u (depth θ i) i).bot := by rw [rels, ellPow_eq t]
  choose y a b using fun j => h.top _ (columns_one.le (col_mem 1 j))
  let U : Matrix (p.Row i) (q.Row i) Cl := (of y)ᵀ
  have k {x} (m : x ∈ 𝕜.cube _ 1) : (x, U *ᵥ x) ∈ ρ :=
    (columns_le (M := ρ.comap (LinearMap.id.prod (𝕜.lin U)))).2 (fun j => by
      have : U *ᵥ (1 : Matrix _ _ Cl).col j = y j := by ext; simp [mulVec, dotProduct, one_apply, U]
      exact (this ▸ b j :)) (columns_one.ge m)
  have c {a : Matrix (q.Row i) (q.Row i) Cl} (e : Entries 𝕜.int a) : 𝕜.columns (U * a) ≤ img ρ (𝕜.columns a) :=
    map_columns U a ▸ map_le_iff_le_comap.2 fun x m => mem_img.2 ⟨x, m, k (columns_le_one.2 e m)⟩
  refine ⟨U, Z ⊔ p.rels 𝕜 θ i, columns_le_one.1 (columns_le.2 a), sup_le h.le (r ▸ bot_le_top l), le_sup_right, fun j => ?_,
    fun a => (c (g a)).trans ((h.sub a).trans (by dsimp only; order)), by rw [ordLen_sup, r]; exact h.thin.le, (h.onto.mono le_rfl (sup_le ?_ (by order))).le⟩
  · exact le_sup_of_le_left ((c (l' j)).trans (le_trans (img_mono (le_sup_of_le_right (le_iSup_of_le j le_rfl))) h.bot))
  · refine img_le.2 fun x m z r => mem_sup.2 ⟨z - U *ᵥ x, mem_sup_left (img_le.1 h.bot 0 (zero_mem _) _ (by simpa using sub_mem r (k m))), U *ᵥ x, ?_, by simp⟩
    exact mem_columns.2 ⟨x, fun u => mem_int'.2 (by simpa using m u), rfl⟩

theorem le_of_like (a : p.HasUnit u) (b : q.HasUnit u') (t : 0 ≤ θ)
    (h : ∀ᶠ i in σ.𝒰, (p.conf 𝕜 u (depth θ i) i).Like (q.conf 𝕜 u' (depth θ i) i) (σ.N i) (ε * σ.N i)) : p.ThetaConfigurationLe K q θ (4 * ε) := by
  refine .of_forall fun e l => ?_
  obtain ⟨x, k⟩ := skolem.1 (h.mono fun _ h => h.near)
  obtain ⟨y, k'⟩ := skolem.1 (k.mono fun _ => And.right)
  let V (x : σ → ℕ) (h : ∀ᶠ i in σ.𝒰, x i ∈ Set.Ioc 0 (σ.N i)) : Space σ :=
    ⟨fun i => Fin (x i), ⟨1, h.mono fun _ h => by simpa using h.2⟩, h.mono fun _ h => ⟨0, h.1⟩, 1, one_pos⟩
  let X := V x (k.mono fun _ => And.left)
  let Y := V y (k'.mono fun _ => And.left)
  have ps := p.size_pos
  have int {m n : Type} [DecidableEq m] {a : Matrix n n Cl} (h : 𝕜.columns a ≤ 𝕜.cube _ 1) : Entries 𝕜.int ((1 : Matrix m m Cl) ⊗ₖ a) :=
    fun _ _ => mul_mem (Entries.one _ _) (columns_le_one.1 h _ _)
  refine (((p.near_multiple X θ).2.trans (le_of_maps (𝕜 := 𝕜) (ε := e / 4 / p.size) _ _ ?_ ?_ ?_)).trans (q.near_multiple Y θ).1).mono (le_of_eq (by simp; field_simp))
  · refine (b.div a ps.ne').congr' ?_
    filter_upwards [h, k, k'] with i h k k'
    have := h.pos; have := h.symm.pos; have := k.1.1; have e := k'.2.1
    dsimp only at *
    simp only [Pi.div_apply, Fintype.card_prod, X, Y, V, Fintype.card_fin, Nat.cast_mul]; field_simp
    linear_combination card (q.Row i) / card (p.Row i) * e
  · exact h.mono fun i h j => int (iSup_le_iff.1 (sup_le_iff.1 h.le.1).2 j)
  have := (a.const_mul (e / 4 / p.size)).eventually_const_le (u := ε) (by field_simp; linarith)
  filter_upwards [h, k', this] with i h k' c
  refine exists_maps (u := u) (u' := u') t (fun j => int (iSup_le_iff.1 (sup_le_iff.1 h.le.1).2 j)) (fun j => int (iSup_le_iff.1 (sup_le_iff.1 h.le'.1).2 j))
    (fun a => int (h.le'.2 a)) ((((p.near_pow X h.le.1).1.trans k'.2.2.1).trans (q.near_pow Y h.le'.1).2).mono ?_)
  rw [← mul_div_assoc, le_div_iff₀ h.pos] at c
  simp only [Fintype.card_prod, X, V, Fintype.card_fin, Nat.cast_mul]
  linear_combination (σ.N i * x i : ℝ) * c

theorem near_of_close (a : p.HasUnit u) (b : q.HasUnit u') (t : 0 ≤ θ) (h : Close (p.conf 𝕜 u) (q.conf 𝕜 u') θ ε) : p.Near K q θ (4 * ε) := by
  refine .of_forall fun e l => ?_
  obtain ⟨B, h⟩ := h (e / 4) (by linarith)
  replace h := (h.and (σ.tendsto_N.eventually_ge_atTop B)).mono fun _ h => h.1.mono h.2 le_rfl
  exact .mono ⟨le_of_like a b t h, le_of_like b a t (h.mono fun _ => .symm)⟩ (by linarith)

variable (p) in
structure IsFree (𝕜 : Coef) (u : σ → ℝ) (j : ℕ) : Prop where
  free : IsEmpty p.Rel
  unit : p.HasUnit u
  rows : ∀ᶠ i in σ.𝒰, card (p.Row i) ≤ σ.N i ^ j
  int : ∀ᶠ i in σ.𝒰, ∀ a, Entries 𝕜.int (p.gen a i)

variable (K) in
theorem exists_limit {I : Type*} {𝓕 : Filter I} [𝓕.NeBot] {p : I → Fibre σ α} {u : I → σ → ℝ} {j : ℕ} {S : ℝ}
    (f : ∀ᶠ x in 𝓕, (p x).IsFree 𝕜 (u x) j ∧ (p x).size = S)
    (h : ∀ θ ≥ 0, ∀ ε > 0, ∃ U ∈ 𝓕, ∀ x ∈ U, ∀ y ∈ U, Close ((p x).conf 𝕜 (u x)) ((p y).conf 𝕜 (u y)) θ ε) :
    ∃ q : Fibre σ α, IsEmpty q.Rel ∧ q.size = S ∧ ∀ θ, ∀ ε > 0, ∀ᶠ x in 𝓕, q.Near K (p x) θ ε := by
  choose U mem h using fun m : ℕ => h m m.cast_nonneg (1 / (m + 1)) Nat.one_div_pos_of_nat
  choose x c d using fun m => (f.and ((eventually_all_finite (Set.finite_Iic m)).2 fun k _ => mem k)).exists
  obtain ⟨m, t, k⟩ := σ.exists_slow fun m => (c m).1.rows.and <| (p (x m)).nonempty.and <| (c m).1.int.and <|
    (Metric.tendsto_nhds.1 (c m).1.unit (1 / (m + 1)) Nat.one_div_pos_of_nat).and <| (eventually_all_finite (Set.finite_Iic m)).2 fun k l =>
      let ⟨B, h⟩ := h k _ (d m k l) _ (d k k (le_refl k)) _ (lt_two_mul_self Nat.one_div_pos_of_nat)
      show ∀ᶠ i in σ.𝒰, ((p (x m)).conf 𝕜 (u (x m)) (depth k i) i).Like ((p (x k)).conf 𝕜 (u (x k)) (depth k i) i) (σ.N i) (2 * (1 / (k + 1)) * σ.N i) from
        (h.and (σ.tendsto_N.eventually_ge_atTop B)).mono fun _ h => h.1.mono h.2 le_rfl
  let q : Fibre σ α := ⟨⟨fun i => (p (x (m i))).Row i, ⟨j, k.mono fun _ h => h.1⟩, k.mono fun _ h => h.2.1, S, (c 0).2 ▸ (p _).size_pos⟩,
    fun a i => (p (x (m i))).gen a i, Empty, nofun, fun a => ⟨𝕜, k.mono fun _ h => h.2.2.1 a⟩, nofun⟩
  have z := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have v : q.HasUnit fun i => u (x (m i)) i :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) (k.mono fun i h => by simpa only [(c _).2] using! h.2.2.2.1.le) (z.comp t))
  refine ⟨q, inferInstanceAs (IsEmpty Empty), rfl, fun θ ε e => ?_⟩
  obtain ⟨n, a, b⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop θ).and (z.eventually_le_const (u := ε / 12) (by positivity))).exists
  have l : ∀ᶠ i in σ.𝒰, (q.conf 𝕜 (fun i => u (x (m i)) i) (depth n i) i).Like ((p (x n)).conf 𝕜 (u (x n)) (depth n i) i) (σ.N i) (2 * (1 / (n + 1)) * σ.N i) := by
    filter_upwards [k, t.eventually_ge_atTop n] with i k l
    have := (c (m i)).1.free
    convert k.2.2.2.2 n l using 1
    simp only [conf, q, iSup_of_empty]
  filter_upwards [f, mem n] with y f m
  exact ((Near.trans ⟨le_of_like v (c n).1.unit n.cast_nonneg l, le_of_like (c n).1.unit v n.cast_nonneg (l.mono fun _ => .symm)⟩
    (near_of_close (c n).1.unit f.1.unit n.cast_nonneg (h n _ (d n n (le_refl n)) y m))).depth a).mono (by linarith)

end Fibre

end SteinbergForms.Deform
