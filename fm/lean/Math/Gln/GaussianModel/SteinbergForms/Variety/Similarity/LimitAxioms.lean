import Gln.GaussianModel.SteinbergForms.Variety.Similarity.RankLimits
import Gln.GaussianModel.SteinbergForms.Variety.Copies
import Gln.GaussianModel.SteinbergForms.Variety.Connected

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Cell Filter Topology Finset SteinbergForms.Frame

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']

theorem Frame.exists_subgrid (T : Frame Ω G P) {ψ : Cell G} {m n : ℕ} {ε : ℝ} (l : m ≤ n) {x : Fin n → P}
    (h : T.unit * (n * ψ.area) ≤ exc T.space (univ.inf fun j => T.K (x j) ψ) + ε) :
    ∃ x : Fin m → P, T.unit * (m * ψ.area) ≤ exc T.space (univ.inf fun j => T.K (x j) ψ) + ε := by
  induction n, l using Nat.le_induction with
  | base => exact ⟨x, h⟩
  | succ n _ ih =>
    refine ih (x := fun j => x j.succ) ?_
    rw [Fin.univ_succ, inf_cons, inf_map] at h
    have := h.trans (add_le_add (excess_inf_le₂ ..) le_rfl)
    have := T.excess_space_le₂ (x 0) ψ
    simp only [Function.comp_def, Function.Embedding.coeFn_mk] at *; push_cast at *; linarith

theorem Frame.joint_option {I : Type} [Fintype I] (T : Option I → Frame Ω G P) : joint T = (T none).space ⊓ joint fun i => T (some i) := by
  ext; simp [Option.forall]

namespace Frames

variable [Complete Ω] [Complete Ω'] {S : Variety Ω G P} {R : Frames Ω' G P'} {pt : P → P'} {all : Prop} {I J : Type} [Fintype I] {U U' : Frame Ω' G P'}
  {L : I → Frame Ω' G P'} {α : I → Cell G} {ψ A B C D : Cell G}

namespace Mirror

variable {E : J → Lin} [∀ j, Tensor (E j)] [∀ j, Complete (E j)] {Z : J → Type} [∀ j, MulAction G (Z j)] {S : ∀ j, Variety (E j) G (Z j)}
  {x : ∀ j, Z j} {y : P'}

theorem root_wide (M : R.Mirror S (Option.elim' U L)) (s : R.IsStar U L α) (i) : R.bound • (α i).peak ≤ U.width :=
  have ⟨j⟩ := nonempty_of_neBot M.filter
  (smul_le_smul_of_nonneg_left (single_le_sum (f := fun i => (α i).peak) (fun k _ => (α k).peak_nonneg) (mem_univ i))
    (M.bound_eq j ▸ (S j).bound_pos.le)).trans s.wide

theorem excess_kernel_of_mirror (M : R.Mirror S fun _ : Unit => U) (p : M.IsMirrorPoint x y) (f : R.Fits U ψ) : exc U.space (U.K y ψ) = U.unit * ψ.area := by
  have r (j) := (S j).exc_K (M.fits j () f) (x j)
  refine (M.excess_le_of_parallel (fun j => (r j).le) (by simp [joint]) ?e).antisymm (M.le_excess_of_parallel (fun j => (r j).ge) (by simp [joint]) ?e)
  intro j; simp only [area_scale (M.pos j), Fintype.prod_unique]; ring

theorem le_layer (M : R.Mirror S ![U, U']) (p : M.IsMirrorPoint x y) (f : R.Fits U ψ) (f' : R.Fits U' ψ) (l : A ≤ C) (i : InGraphs ψ (C - A) B)
    (k : ∀ u v c b, (u, c) ∈ C → (u, c) ∉ A → (v, b) ∈ B → (v, c + b) ∈ D) :
    (U.D U' ψ ⊔ U.space ⊓ U'.K y D) ⊓ U.K y A ≤ U.K y C ⊓ U'.space ⊔ U.K y A ⊓ U'.K y B := by
  have r (j) := (S j).le_layer (M.fits j 0 f) (M.fits j 1 f') (M.sites j nofun) (x j) (E := M.scale j • D) (scale_mono (M.scale j) l)
    (scale_sub (M.pos j) C A ▸ i.scale _) fun u v c b => by simpa [M.pos j, Pi.div_def, Pi.add_def, add_div] using k u v (c / M.scale j) (b / M.scale j)
  refine M.le r ?_
  rw [joint_pair, Lin.Sub.pow_unit, inf_comm]
  exact inf_le_inf (K_le ..) (sup_le (D_le_right ..) (inf_le_of_right_le (K_le ..)))

open scoped Pointwise in
theorem le_D_sup (M : R.Mirror S ![U, U']) (p : M.IsMirrorPoint x y) (f : R.Fits U ψ) (f' : R.Fits U' ψ) (s : Finset G) (c : C.supp ⊆ (s : Set G) * R.nhd)
    (w : (R.bound * #s) • C.peak ≤ U.width) (k : ψ.Margin (C - A) B) : U.K y A ⊓ U'.K y B ≤ U.D U' ψ ⊔ U.K y C ⊓ U'.space := by
  have r (j) := (S j).le_D_sup_of_cover (M.fits j 0 f) (M.fits j 1 f') (M.sites j nofun) s ((supp_scale_subset ..).trans (M.nhd_eq j ▸ c))
    (M.smul_peak_le j 0 (M.bound_eq j ▸ w)) (x j) (scale_sub (M.pos j) C A ▸ k.scale _)
  refine M.le r ?_
  rw [joint_pair, Lin.Sub.pow_unit]; exact inf_le_inf (K_le ..) (K_le ..)

theorem connected (M : R.Mirror S fun _ : Unit => U) (p : M.IsMirrorPoint x y) (n : ψ ≠ 0) : ⨅ s : ℝ, U.K y (s • ψ) = ⊥ := by
  have ⟨j⟩ := nonempty_of_neBot M.filter
  refine rk_eq_zero.1 ((rk_nonneg _).antisymm' (le_of_forall_gt_imp_ge_of_dense fun ε e => ?_))
  obtain ⟨s, H⟩ := exists_rk_K_le R.bound (nhd := R.nhd) (M.nhd_eq j ▸ (S j).nhd_mem) n (div_pos e U.rk_pos)
  replace H (j) := H (S j) (M.bound_eq j).symm (M.nhd_eq j).symm _ (M.mem j ()) (x j)
  simp only [M.width, ← mul_smul_comm, ← scale_scale (M.pos _)] at H
  refine (rk_mono (iInf_le_of_le ‖s • U.width‖ (U.K_anti y (scale_le_scale (s • U.width).le_norm ψ)))).trans (M.rk_le H (by simp [joint]) fun j => ?_)
  have := U.unit_pos; have := G.vol_pos U.width_pos
  simp only [rk_space, M.width, G.vol_mul, Fintype.prod_unique]; field_simp

theorem star_le (M : R.Mirror S (Option.elim' U L)) (s : R.IsStar U L α) :
    exc (U.space ⊓ univ.inf fun k => (L k).space) (univ.sup fun k => U.D (L k) (α k)) ≤
      U.unit * G.vol (U.width + ∑ k, ((L k).width + R.bound • (α k).peak)) * ∏ k, ((L k).unit * (α k).area) := by
  have := M.root_wide s; have := s.fits
  refine M.excess_le_of_parallel (fun j => (S j).star_le (M.isStar j s)) (by rw [joint_star, Lin.Sub.pow_unit]) fun j => ?_
  simp only [M.width, peak_scale (M.pos j), area_scale (M.pos j), ← mul_smul_comm, ← mul_add, ← mul_sum, G.vol_mul, Fintype.prod_option,
    prod_mul_distrib, Option.elim', M.bound_eq j]
  ring

end Mirror

def Reflected (R : Frames Ω' G P') : Prop := ∀ {I : Type} [Fintype I] {U : I → Frame Ω' G P'}, R.IsFamily U → ∀ y, ∃ (J : Type) (E : J → Lin)
  (_ : ∀ j, Tensor (E j)) (_ : ∀ j, Complete (E j)) (Z : J → Type) (_ : ∀ j, MulAction G (Z j)) (S : ∀ j, Variety (E j) G (Z j)) (M : R.Mirror S U) (x : _),
    M.IsMirrorPoint x y

def Boxes (R : Frames Ω' G P') (w w' : Width) (ψ : Cell G) (ε : ℝ) (A B : I → Cell G) : Prop := ∀ t : Width, t.Pos →
  ∀ U U', R.Fits U (t • ψ) → R.Fits U' (t • ψ) → Disjoint U.sites U'.sites → U.width = t * w → U'.width = t * w' → ∃ x : I → P',
    exc (U.space ⊓ U'.space ⊓ univ.inf fun j => U.box U' (x j) (t • A j) (t • B j)) (U.D U' (t • ψ)) ≤ ε * (rk U.space * rk U'.space)

namespace LimitOf

theorem reflected (h : R.LimitOf S pt True) : R.Reflected := fun u y =>
  have ⟨_, M, p⟩ := h.exists_mirror u; ⟨_, _, _, _, _, _, _, M, p.exists_net trivial y⟩

variable (h : R.LimitOf S pt all)
include h

theorem grids (s : ψ.supp ⊆ R.nhd) : ∃ δ > 0, ∃ w : ℝ, ∀ t : Width, t.Pos → ∀ U ∈ R.frames, w • t ≤ U.width → ∃ n : ℕ,
    δ * G.vol (U.width / t) ≤ n ∧ ∀ ε > 0, ∃ x : Fin n → P', U.unit * (n * (t • ψ).area) ≤ exc U.space (univ.inf fun j => U.K (x j) (t • ψ)) + ε := by
  obtain ⟨δ, p, w, H⟩ := S.grids (h.nhd_eq ▸ s)
  refine ⟨δ, p, w, fun t q U m l => ⟨⌈δ * G.vol (U.width / t)⌉₊, Nat.le_ceil _, fun ε e => ?_⟩⟩
  obtain ⟨J, M, p⟩ := h.exists_mirror (.single m)
  have u := U.unit_pos
  choose n a b using fun j => H _ ((M.pos j).mul q) _ (M.mem j ()) (by rwa [M.width, (M.pos j).smul_mul_le])
  choose x b using fun j => b j _ (mul_pos (div_pos e u) (M.units_pos j))
  choose x b using fun j => exists_subgrid _ (m := ⌈δ * G.vol (U.width / t)⌉₊) (by simpa [M.width, (M.pos j).isUnit.mul_div_mul_left] using a j) (b j)
  choose y p using fun k => p.exists_lim (x · k)
  simp only [← scale_scale (M.pos _), ← sub_le_iff_le_add] at b ⊢
  exact ⟨y, M.le_excess_of_parallel b (by simp [joint]) fun j => by simp only [area_scale (M.pos j), Fintype.prod_unique]; field_simp⟩

theorem lists (w₀ : Width) (w : I → Width) (α : I → Cell G) (u : w₀.Pos) (v : ∀ i, (w i).Pos) (ε) (p : 0 < ε) :
    ∃ (n : ℕ) (β : Fin n → Cell G), (∀ j, (β j).supp ⊆ R.nhd ∧ ∀ i, (β j).peak i ≤ ε) ∧
      ∑ j, (β j).area ≤ G.vol (w₀ + ∑ i, (w i + R.bound • (α i).peak)) + ε ∧
      ∀ t : Width, t.Pos → ∀ U L, R.IsStar U L (t • α ·) → U.width = t * w₀ → (∀ i, (L i).width = t * w i) → ∃ x : Fin n → P',
        U.unit * G.vol t * (G.vol (w₀ + ∑ i, (w i - R.bound • (α i).peak)) - ε) * ∏ i, ((L i).unit * (t • α i).area) ≤
          exc (U.space ⊓ univ.inf fun i => (L i).space) (univ.inf fun j => (univ.sup fun i => U.D (L i) (t • α i)) ⊔ U.K (x j) (t • β j)) := by
  obtain ⟨n, β, a, b, H⟩ := S.lists w₀ w α u v ε p
  rw [h.nhd_eq, h.bound_eq]
  refine ⟨n, β, a, b, fun t q U L s e e' => ?_⟩
  obtain ⟨J, M, p⟩ := h.exists_mirror s.isFamily
  have := M.root_wide s; have := s.fits
  choose x H using fun j => H _ ((M.pos j).mul q) (M.frame j none) (fun i => M.frame j (some i))
    (by simpa only [scale_scale (M.pos j)] using M.isStar j s) (by simp [M.width, e, mul_assoc]) (by simp [M.width, e', mul_assoc])
  choose y p using fun k => p.exists_lim (x · k)
  simp only [← scale_scale (M.pos _)] at H
  refine ⟨y, M.le_excess_of_parallel H (fun j => by rw [joint_option, Lin.Sub.pow_unit]) fun j => ?_⟩
  simp only [area_scale (M.pos j), G.vol_mul, Fintype.prod_option, prod_mul_distrib, Option.elim']
  ring

theorem boxes {w w' ε} {A B : I → Cell G} (H : S.Boxes w w' ψ ε A B) : R.Boxes w w' ψ ε A B := by
  intro t q U U' f f' d e e'
  obtain ⟨J, M, p⟩ := h.exists_mirror (.pair f.mem f'.mem d)
  replace H (j) := H _ ((M.pos j).mul q)
  simp only [← scale_scale (M.pos _)] at H
  choose x H using fun j => H j _ _ (M.fits j 0 f) (M.fits j 1 f') (M.sites j nofun) (by simp [M.width, e, mul_assoc]) (by simp [M.width, e', mul_assoc])
  choose y p using fun k => p.exists_lim (x · k)
  refine ⟨y, M.excess_le_of_parallel H (by rw [joint_pair, Lin.Sub.pow_unit]; exact inf_le_left) fun j => ?_⟩
  simp only [rk_space, M.width, G.vol_mul, Fin.prod_univ_two, Matrix.cons_val]; ring

@[simps toFrames] def variety (r : R.Reflected) (e : ∀ {w : Width}, w.Pos → ∃ U ∈ R.frames, U.width = w)
    (a : ∀ {U}, U ∈ R.frames → ∀ g, U.translate g ∈ R.frames) (b : ∀ {U}, U ∈ R.frames → ∀ g, U.move g ∈ R.frames) : Variety Ω' G P' where
  toFrames := R
  one_le_bound := h.bound_eq ▸ S.one_le_bound
  nhd_mem := h.nhd_eq ▸ S.nhd_mem
  compact_nhd := h.nhd_eq ▸ S.compact_nhd
  exists_frame := e
  translate_mem := a
  move_mem := b
  exc_K f y := have ⟨_, _, _, _, _, _, _, M, _, p⟩ := r (.single f.mem) y; M.excess_kernel_of_mirror p f
  le_layer f f' d y _ _ _ _ := have ⟨_, _, _, _, _, _, _, M, _, p⟩ := r (.pair f.mem f'.mem d) y; M.le_layer p f f'
  le_D_sup_of_cover f f' d s c w y := have ⟨_, _, _, _, _, _, _, M, _, p⟩ := r (.pair f.mem f'.mem d) y; M.le_D_sup p f f' s c w
  connected m n y := have ⟨_, _, _, _, _, _, _, M, _, p⟩ := r (.single m) y; M.connected p n
  star_le s := have ⟨_, _, _, _, _, _, _, M, _⟩ := r s.isFamily (pt S.nonempty.some); M.star_le s
  grids := h.grids
  lists := h.lists
  boxed w w' ψ ε p := have ⟨n, A, B, k, H⟩ := S.boxed w w' ψ ε p; ⟨n, A, B, k, h.boxes H⟩

end LimitOf

end Frames

end SteinbergForms
