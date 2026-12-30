import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.NarrowFormIdeals
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Main

noncomputable section
namespace SteinbergForms.Canonical.Limit
open Filling Lifting Finset Filter Topology CategoryTheory RamanujanBound Degrees Nets
open scoped NNRat
variable {n q : ℕ} [NeZero n] {A : Cox n}

theorem tendsto_beta {Λ : Type} {l : Filter Λ} {f : Λ → (Fin 2 → ℕ) → ℝ} {g : (Fin 2 → ℕ) → ℝ} (h : ∀ a, Tendsto (f · a) l (𝓝 (g a))) : Tendsto (fun j => beta n q (f j)) l (𝓝 (beta n q g)) := by
  simp only [Toric.beta_eq]; exact tendsto_finsetSum _ fun _ _ => (h _).const_mul _

theorem exists_ultra {C : ℕ → LenCat ℚ} (P : ∀ j, A.scheme.nets.Mod (C j)) {𝒰 : Ultrafilter ℕ} (u : ↑𝒰 ≤ (atTop : Filter ℕ)) (b : ∀ j a, len ((P j).obj a) ≤ 1) :
    ∃ (D : LenCat ℚ) (N : (closed A).nets.Mod D), (∀ a, Tendsto (fun j => len ((P j).obj a)) 𝒰 (𝓝 (len (N.obj a)))) ∧
      (∀ W, Tendsto (fun j => A.scheme.nets.defect W (P j)) 𝒰 (𝓝 ((closed A).nets.defect W N))) ∧
        ∀ a b (s : ℕ → A.Sum), (∀ᶠ j in atTop, s j ∈ A.scheme.nets.hom a b ∧ (P j).act a b (s j) = 0) → N.act a b ↑s = 0 := by
  classical
  let 𝔸 : Degrees (ℕ → A.Sum) (Fin 2 → ℕ) := ⟨fun a b => .pi .univ fun _ => A.scheme.nets.hom a b, fun a _ _ => A.scheme.nets.degrees.one_mem a,
    fun h k j m => A.scheme.nets.degrees.mul_mem (h j m) (k j m)⟩
  let F : 𝔸.Mod (BddFamily 𝒰 (C ·)) := {
    obj a := ⟨fun j => (P j).obj a, 1, .of_forall (b · a)⟩
    act a b s := BddFamily.homMk fun j => (P j).act a b (s j)
    act_one _ := BddFamily.hom_ext fun j => (P j).act_one _
    act_add p q := BddFamily.hom_ext fun j => (P j).act_add (p j trivial) (q j trivial)
    act_mul p q := BddFamily.hom_ext fun j => (P j).act_mul (p j trivial) (q j trivial) }
  obtain ⟨D, M, e⟩ := F.exists_copy
  rw [← one_smul ℝ F.ranks] at e
  have zero {a b s} (m : s ∈ 𝔸.hom a b) (h : ∀ᶠ j in atTop, (P j).act a b (s j) = 0) : M.act a b s = 0 := rank_eq_zero_iff.1 <| by
    rw [Mod.rank_of_ranks e m, one_mul]
    exact tendsto_nhds_unique (BddFamily.tendsto_rank _) (tendsto_const_nhds.congr' (u (h.mono fun j z => ((congrArg rank z).trans (by simp)).symm)))
  have H (a b g) : ∃ s ∈ 𝔸.hom a b, g ∈ late A (fun _ => A.scheme.nets.hom a b) → ↑s = g := g.inductionOn fun s =>
    ⟨fun j => if s j ∈ A.scheme.nets.hom a b then s j else 0, fun _ _ => ite_mem.2 ⟨id, fun _ => zero_mem _⟩, fun h => Germ.coe_eq.2 ((mem_eventualSubmodule.1 h).mono fun _ h => ite_eq_left h)⟩
  choose σ mem eq using H
  have L {a b g} (m : g ∈ (closed A).nets.hom a b) : ↑(σ a b g) = g := eq _ _ _ <| by
    obtain rfl | ⟨d, e, m⟩ := Lifting.Forms.hom_cases m
    exacts [zero_mem _, monotone_eventualSubmodule (fun _ _ h => Lifting.Forms.mem_hom h e) ((near_zero _).le m)]
  have same {a b s t} (h : s ∈ 𝔸.hom a b) (k : t ∈ 𝔸.hom a b) (e : (s : Germs A) = t) : M.act a b s = M.act a b t := by
    rw [← sub_eq_zero, ← M.act_sub h k]; exact zero (sub_mem h k) ((Germ.coe_eq.1 e).mono fun _ e => by simp [e])
  let N : (closed A).nets.Mod D := {
    obj := M.obj
    act a b g := M.act a b (σ a b g)
    act_one a := (same (mem _ _ _) (𝔸.one_mem a) (L ((closed A).nets.degrees.one_mem a))).trans (M.act_one a)
    act_add h k := (same (mem _ _ _) (add_mem (mem _ _ _) (mem _ _ _)) (by rw [Germ.coe_add, L h, L k, L (add_mem h k)])).trans (M.act_add (mem _ _ _) (mem _ _ _))
    act_mul h k := (same (mem _ _ _) (𝔸.mul_mem (mem _ _ _) (mem _ _ _)) (by rw [Germ.coe_mul, L h, L k, L ((closed A).nets.degrees.mul_mem h k)])).trans
      (M.act_mul (mem _ _ _) (mem _ _ _)) }
  refine ⟨D, N, fun a => by convert (F.obj a).tendsto_len; exact (Mod.len_of_ranks e a).trans (one_mul _),
    fun W => tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun k _ => ?_, fun a b s h => zero (mem _ _ _) (by
      filter_upwards [h, Germ.coe_eq.1 (eq a b s (mem_eventualSubmodule.2 (h.mono fun _ => And.left)))] with j h e using e ▸ h.2)⟩
  have c : 𝔸.IsChain (fun j => a + Pi.single k j) fun i _ => A.scheme.nets.x k i :=
    ⟨fun i l _ _ => (A.scheme.nets.isChain a k).mem i l, fun _ _ => funext fun _ => A.scheme.nets.x_comm ..⟩
  have := Toric.homology_near M N (fun j => a + Pi.single k j) (fun j => a + Pi.single k j) (fun i _ => A.scheme.nets.x k i) ((closed A).nets.x k) (fun _ => 𝟙 _)
    fun K i m => (Category.comp_id _).trans ((same (mem _ _ _) (c.erase m) (L (((closed A).nets.isChain a k).erase m))).symm.trans (Category.id_comp _).symm)
  rw [sum_eq_zero fun _ _ => @isoError_of_isIso _ _ _ _ _ _ _ (.id _), abs_nonpos_iff, sub_eq_zero] at this
  rw [this, Mod.homology_of_ranks e c, one_mul]; exact F.tendsto_homology ..

theorem Marked.kills_principal (γ : Marked A q) {C : Type*} [Category* C] [Preadditive C] {N : A.scheme.nets.Mod C} {t}
    (z : ∀ a, N.act a a (.single 0 (γ.ϖ t)) = 0) {d s} (m : s ∈ γ.principal t (Scheme.weight d)) (a) : N.act a (a + d) s = 0 := by
  obtain ⟨r, m, rfl⟩ := m
  exact (N.act_mul (Lifting.Forms.mem_hom (γ.weak 0 t).parts.ϖ_mem (add_zero _)) (Lifting.Forms.mem_hom m rfl)).trans (by erw [z]; simp)

variable (n q) [NeZero q] in
theorem Marked.small : ∃ W : ℕ, ∀ {A : Cox n} (γ : Marked A q) {η : ℚ≥0}, 0 < η → η * degree n q ≤ 3 → ∀ ε > 0, ∃ t > 0, ∀ {C : LenCat ℚ} (N : A.scheme.nets.Mod C),
    (∀ p, N.Kills ((γ.weak (2 * η) η).parts.ideal p)) → (∀ a, N.act a a (.single 0 (γ.ϖ t)) = 0) → A.scheme.nets.defect W N = 0 →
      |beta n q fun a => len (N.obj a)| ≤ ε * A.scheme.nets.size (W + n) N := by
  refine ⟨Scheme.Cut.bound n q, fun {A} γ η pos le ε p => ?_⟩
  have B (f g) (h : ∀ a ∈ window (Fin 2) (Scheme.Cut.bound n q + n), f a = g a) : beta n q f = beta n q g := by
    simp only [Toric.beta_eq]; exact sum_congr rfl fun b _ => by rw [h _ (mem_window.2 fun k => by fin_cases k <;> simp <;> omega)]
  by_contra! h
  choose C N kill tor reg lt using fun j : ℕ => h (j + 1)⁻¹ (by positivity)
  have s (j) : 0 < A.scheme.nets.size (Scheme.Cut.bound n q + n) (N j) := (size_nonneg ..).lt_of_ne' fun z => by
    have := lt j
    rw [z, B _ 0 fun a m => ((len_le_size _ _ m).trans z.le).antisymm (len_nonneg _)] at this; simp at this
  let P (j) := ((trunc (Scheme.Cut.bound n q + n)).obj (N j)).map ((C j).toRescale _ (inv_pos.2 (s j))).toFunctor
  have L (j a) : len ((P j).obj a) = (A.scheme.nets.size (Scheme.Cut.bound n q + n) (N j))⁻¹ * if a ∈ window _ (Scheme.Cut.bound n q + n) then len ((N j).obj a) else 0 := by
    rw [← len_trunc]; exact Scales.len_obj (F := ((C j).toRescale _ (inv_pos.2 (s j))).toFunctor) _
  obtain ⟨D, M, l, d, z⟩ := exists_ultra P (Ultrafilter.of_le _) fun j a => by
    rw [L]; split_ifs with m; exacts [inv_mul_le_one_of_le₀ (len_le_size _ _ m) (s j).le, by simp]
  have Z {j a b s} (z : (N j).act a b s = 0) : (P j).act a b s = 0 := by simp [P, z]
  let c := γ.cut pos le (fun j => (j + 1)⁻¹) fun u p => (exists_nat_ge u⁻¹).elim fun k l => (eventually_ge_atTop k).mono fun j h =>
    inv_le_of_inv_le₀ p (l.trans (mod_cast h.trans j.le_succ))
  have side (p) := c.number.valid.side (N := M) (p := fun _ => p) (fun _ => ⟨1, fun a => (pow_one c.parts.ϖ).symm ▸ z a a _ (.of_forall fun j =>
      ⟨Lifting.Forms.mem_hom (γ.weak 0 _).parts.ϖ_mem (add_zero _), Z (tor j a)⟩)⟩) <| by
    rintro - a d _ ⟨s, rfl, h⟩
    refine z _ _ _ (h.mono fun j m => ?_)
    obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 m
    have mx : x ∈ A.scheme.nets.hom a (a + d) := Lifting.Forms.mem_hom (γ.step_le hx) rfl
    have my : y ∈ A.scheme.nets.hom a (a + d) := Lifting.Forms.mem_hom ((γ.isPrincipal _).le _ hy) rfl
    rw [mul_one] at hx
    exact e ▸ ⟨add_mem mx my, Z (by rw [(N j).act_add mx my, γ.kills_principal (tor j) hy, kill j p a d x (γ.step_last pos hx), add_zero])⟩
  have reg : (closed A).nets.defect (Scheme.Cut.bound n q) M = 0 := tendsto_nhds_unique (d _) (tendsto_const_nhds.congr fun j => by
    rw [defect_map, defect_trunc, reg, mul_zero])
  simp only [reg, mul_zero, abs_nonpos_iff, sub_eq_zero] at side
  refine p.not_ge ((ge_of_tendsto' (tendsto_beta (n := n) (q := q) l).abs fun j => ?_).trans (abs_nonpos_iff.2 ((side true).symm.trans (side false))))
  rw [B _ ((A.scheme.nets.size (Scheme.Cut.bound n q + n) (N j))⁻¹ • fun a => len ((N j).obj a)) fun a m => by rw [L, ite_eq_left m]; rfl, map_smul, smul_eq_mul,
    abs_mul, abs_inv, abs_of_pos (s j), le_inv_mul_iff₀' (s j)]
  exact (lt j).le

end SteinbergForms.Canonical.Limit
