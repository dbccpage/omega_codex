import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.HeightConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Basic
import Gln.GaussianModel.RankTwo.TameSystems.RiemannRoch.ChernClassAdditivity
import Gln.GaussianModel.RankTwo.TameSystems.Perturbation.ClassSemicontinuity
import Gln.GaussianModel.RankTwo.BaseChange.Defs

namespace Maass.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Varieties
noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω (Fin 2)} {X Y C D : Ω.Sub Unit} {α : V.family.Cl}

def height (α : V.family.Cl) (Y : Ω.Sub Unit) : ℝ := V.family.dot α (V.family.chern fun _ => Y)

theorem family (y : V.Subsheaf Y) : V.family.Subsheaf fun _ => Y := subsheaf_family_iff.2 y

omit [Complete Ω] in
@[simp] theorem corank_fixed (Y : Ω.Sub Unit) : V.family.corank (fun _ => Y) = 1 - rk Y := lim_const ..

theorem subsheaf_of_const (c : V.const C) : V.Subsheaf C := subsheaf_family_iff.1 (subsheaf_const fun _ => c).1

omit [Complete Ω] in
theorem subsheaf_perm (y : V.Subsheaf Y) (g) : V.Subsheaf (perm g Y) :=
  ⟨V.field.perm_mem g y.1, fun i => by simpa [(V.height i).emb.map_perm g y.1] using y.2 i⟩

theorem height_const (c : V.const C) : height α C = 0 := by rw [height, (subsheaf_const (𝓕 := V.family) fun _ => c).2, map_zero]

@[simp] theorem height_bot : height α ⊥ = 0 := height_const (Class.bot _)
@[simp] theorem height_top : height α ⊤ = 0 := height_const (Class.top _)

omit [Complete Ω] in
@[simp] theorem height_perm (g) : height α (perm g Y) = height α Y := by
  have : quot (Ω := fun _ : ℕ => Ω) (fun _ => perm g Y) = quot fun _ => Y := funext fun _ => by simpa [quot] using sys_perm g ⊤ Y
  simp [height, chern, this]

theorem height_nonneg (a : Nef α) (Y) : 0 ≤ height α Y := a.dot_nonneg (nef_chern _)

theorem height_ruling (y : V.Subsheaf Y) (i) : height (V.family.ruling (i - 1)) Y = ht ((V.height i).emb Y) := by
  rw [height, dot_ruling, sub_add_cancel, (family y).degree_family]

theorem height_rulings (y : V.Subsheaf Y) : height V.family.rulings Y = ∑ i, ht ((V.height i).emb Y) := by
  simp [height, dot_rulings, (family y).degree_family]

theorem height_submodular (a : Nef α) (x : V.Subsheaf X) (y : V.Subsheaf Y) : height α (X ⊔ Y) + height α (X ⊓ Y) ≤ height α X + height α Y := by
  have := a.dot_mono ((family x).submodular (family y))
  rwa [map_add, map_add, add_comm] at this

theorem height_inf (x : V.Subsheaf X) (y : V.Subsheaf Y) (i : Indep X Y) : height α (X ⊓ Y) = rk Y * height α X + rk X * height α Y :=
  (dot_eq_of_length ((family x).chern_tensor (family y) fun _ => i) α).trans (by simp [height])

theorem height_modular (x : V.Subsheaf X) (y : V.Subsheaf Y) (i : Indep X Y) : height α X + height α Y = height α (X ⊔ Y) + height α (X ⊓ Y) := by
  rw [height_inf x y i]
  obtain ⟨S, s, t⟩ := i
  have := ((family x).hasClass fun _ => x.1).mul ((family y).hasClass fun _ => y.1) (S := fun _ => S) (fun _ => ⟨Class.top _, s⟩) fun _ => ⟨Class.top _, t⟩
  rw [mul_one, inf_idem] at this
  rw [show height α (X ⊔ Y) = _ from congrArg (V.family.dot α) this.subsheaf.2]
  simp [height]; ring

theorem height_sup (x : V.Subsheaf X) (y : V.Subsheaf Y) (c : V.const C) (d : V.const D) (l : X ≤ C) (m : Y ≤ D) (n : Disjoint C D) :
    height α (X ⊔ Y) = height α X + height α Y := by
  suffices ∀ α : V.family.Cl, Nef α → height α (X ⊔ Y) = height α X + height α Y by
    obtain ⟨β, γ, b, c, rfl⟩ := α.exists_sub
    simp only [height, map_sub, LinearMap.sub_apply] at this ⊢
    linarith [this β b, this γ c]
  intro α a
  have p := height_submodular a (Class.sup _ x y) (subsheaf_of_const c)
  have q := height_submodular a (Class.sup _ y (subsheaf_of_const c)) (subsheaf_of_const d)
  rw [sup_inf_assoc_of_le _ l, (n.symm.mono_left m).eq_bot, sup_bot_eq, show X ⊔ Y ⊔ C = Y ⊔ C by order, height_const c] at p
  rw [sup_inf_assoc_of_le _ m, n.eq_bot, sup_bot_eq, height_const d] at q
  linarith [height_submodular a x y, height_nonneg a (X ⊓ Y), height_nonneg a (Y ⊔ C ⊔ D)]

theorem height_mix {ι : Type} [Fintype ι] {Q : Partition Ω ι} {A : ι → Ω.Sub Unit} (q : Q.In V.const.toClass) (a : ∀ j, V.Subsheaf (A j))
    (o : ∀ j, Q.Off (A j)) : height α (Q.mix A) = ∑ j, rk (Q j) * height α (A j) := by
  classical
  simp only [Partition.mix, show ∀ Z : Ω.Sub Unit, Z.pow Unit = Z from fun _ => by ext; simp]
  have b j := Class.inf _ (a j) (subsheaf_of_const (q j))
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => simp
  | insert j s n h =>
    rw [Finset.sup_insert, Finset.sum_insert n, ← h, height_sup (D := s.sup Q) (b j) (Class.finsetSup _ fun j _ => b j) (q j) (Class.finsetSup _ fun j _ => q j)
      inf_le_right (Finset.sup_mono_fun fun _ _ => inf_le_right) (by simpa using Q.disjoint_sup (Finset.disjoint_singleton_left.2 n)),
      height_inf (a j) (subsheaf_of_const (q j)) (o j j), height_const (q j)]
    ring

theorem tendsto_height {Z : ℕ → Ω.Sub Unit} {c : ℕ → ℝ} (y : V.Subsheaf Y) (z : ∀ n, V.Subsheaf (Z n)) (t : Tendsto Z atTop (𝓝 Y))
    (l : ∀ n, height V.family.rulings (Z n) ≤ c n) (h : Tendsto c atTop (𝓝 (height V.family.rulings Y))) (α : V.family.Cl) :
    Tendsto (fun n => height α (Z n)) atTop (𝓝 (height α Y)) := by
  refine tendsto_const_nhds.dot_cl (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => ?_)
  obtain ⟨δ, d, k⟩ := (family y).exists_length_le e
  filter_upwards [Metric.tendsto_nhds.1 t δ d, h.eventually_le_const (lt_add_of_pos_right _ d)] with n p q
  exact mem_closedBall_iff_norm.2 (k _ (family (z n)) (by simpa [gap] using p.le) ((l n).trans q))

theorem lowerSemicontinuous_height (a : Nef α) : LowerSemicontinuous fun Y : {Y : Ω.Sub Unit // V.Subsheaf Y} => height α Y.1 := fun Y c l => by
  obtain ⟨ε, e, l⟩ := Degree.exists_small (fun ε => c + ε * V.family.dot V.family.rulings α) (b := height α Y.1) (by simpa)
  obtain ⟨δ, d, k⟩ := (family Y.2).exists_chern_le e
  filter_upwards [Metric.closedBall_mem_nhds Y d] with X m
  exact lt_of_add_lt_add_right (l.trans_le (numLe_add_rulings.1 (k _ (family X.2) (by rwa [gap, lim_const])) α a))

end
end Maass.Gauss
