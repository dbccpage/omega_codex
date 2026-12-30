import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BigradedPresentation

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix NearSectionPair
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_eq_zero_of_le relLength_map_left relLength_mono₂ excess_eq_sup_bot_sub_bot relLength_of_le₂ relLength_sup_le₂ relLength_triangle₂ relLength_inf_le₂ relLength_map_le₂ relLength_self_inf)

section
variable {K M N : Type} [OpField K] [AddCommGroup M] [Module Kᵐᵒᵖ M] [Module.Finite Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N] {A B C D : Submodule Kᵐᵒᵖ M} {r s : ℝ}

def Close (r : ℝ) (A B : Submodule Kᵐᵒᵖ M) : Prop := xs A B ≤ r ∧ xs B A ≤ r

theorem relLength_eq_mass_sup_sub (A B : Submodule Kᵐᵒᵖ M) : xs A B = mass (A ⊔ B) - mass B := excess_eq_sup_bot_sub_bot A B

theorem relLength_sup_sup_le : xs (A ⊔ C) (B ⊔ D) ≤ xs A B + xs C D := (relLength_sup_le₂ ..).trans (add_le_add (relLength_mono₂ le_rfl le_sup_left) (relLength_mono₂ le_rfl le_sup_right))

theorem mass_inf (A B : Submodule Kᵐᵒᵖ M) : mass (A ⊓ B) = mass A - xs A B := by rw [← relLength_self_inf, relLength_eq_mass_sup_sub, sup_inf_self, sub_sub_cancel]

namespace Close

omit [Module.Finite Kᵐᵒᵖ M] in
theorem mono (h : Close r A B) (l : r ≤ s) : Close s A B := ⟨h.1.trans l, h.2.trans l⟩

theorem abs_le (h : Close r A B) : |mass A - mass B| ≤ r :=
  abs_sub_le_iff.2 ⟨(sub_le_iff_le_add.2 (relLength_triangle₂ A B ⊥)).trans h.1, (sub_le_iff_le_add.2 (relLength_triangle₂ B A ⊥)).trans h.2⟩

theorem sup (h : Close r A B) (k : Close s C D) : Close (r + s) (A ⊔ C) (B ⊔ D) := ⟨relLength_sup_sup_le.trans (add_le_add h.1 k.1), relLength_sup_sup_le.trans (add_le_add h.2 k.2)⟩

theorem map (h : Close r A B) (f : M →ₗ[Kᵐᵒᵖ] N) : Close r (A.map f) (B.map f) := ⟨(relLength_map_le₂ ..).trans h.1, (relLength_map_le₂ ..).trans h.2⟩

theorem of_mass (h : xs B A ≤ r) (l : mass A + xs B A ≤ mass B + r) : Close r A B := ⟨by rw [relLength_eq_mass_sup_sub] at l ⊢; rw [sup_comm]; linarith, h⟩

end Close

theorem mass_img {α β : Type} [Fintype α] [Fintype β] (x : Matrix α β K) : mass (Mx.img x) = Mx.rk x := by rw [mass, Mx.Rk_img, ENNReal.toReal_ofReal (Mx.rk_nonneg _)]

end

variable {F Ω P ι κ : Type} [OpField F] [OpField Ω] [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι] [Fintype κ]
  {S : Exchange Y.C F} {T : NearSectionPair H S} (L : Flat fun _ => M) {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {𝒪 : Order Y.C F} {a : ι → Deg H} {b : κ → Deg H} {k : ι → ℕ} {l : κ → ℕ}
  {u v w : ℝ × ℝ} {ε : ℝ}

variable (T a) in
abbrev NearSectionPair.Family := ∀ v : ℝ × ℝ, Submodule Y.flat.Cᵐᵒᵖ (∀ i, L.mod.obj (a i + T.deg (v + 1)))

def NearSectionPair.push (f : ∀ j i, T.Maps M (a i) (b j)) (v : ℝ × ℝ) : (∀ i, L.mod.obj (a i + T.deg v)) →ₗ[Y.flat.Cᵐᵒᵖ] ∀ j, L.mod.obj (b j + T.deg v) :=
  .pi fun j => ∑ i, (f j i).lim L v ∘ₗ .proj i

omit [Fintype κ] in
theorem NearSectionPair.push_apply (f : ∀ j i, T.Maps M (a i) (b j)) (x j) : push L f v x j = ∑ i, (f j i).lim L v (x i) := LinearMap.sum_apply ..

variable (M a) in
structure Plane.Vectors where
  (γ β : Type)
  [letters : Fintype γ]
  [columns : Fintype β]
  e : ∀ i, γ → T.Letter M (a i)
  y : Matrix (Σ _ : ι, γ) β (Up W.E)
  mem (r c) : y r c ∈ W.ring

attribute [instance] Plane.Vectors.letters Plane.Vectors.columns

variable {L} (A : ∀ i, T.Frame L 𝒪 (a i) (k i)) (B : ∀ j, T.Frame L 𝒪 (b j) (l j))

def NearSectionPair.pushMat [Serves Y.C F] (f : ∀ j i, T.Maps M (a i) (b j)) : Matrix (Σ j, Fin (l j)) (Σ i, Fin (k i)) (Up F) := .of fun r c => mat (A c.1) (B r.1) (f r.1 c.1) r.2 c.2

namespace Plane.Vectors
variable {W} (p q : W.Vectors M a)

def val : Matrix (Σ i, Fin (k i)) p.β (Up W.E) := .of fun r c => ∑ g, up W.j ((A r.1).G (p.e r.1 g) r.2) * p.y ⟨r.1, g⟩ c

variable (L) in
def lin (u v : ℝ × ℝ) : (p.β → W.Γ (v - u)) →ₗ[(Up Y.C)ᵐᵒᵖ] ∀ i, L.mod.obj (a i + T.deg (v + 1)) :=
  (.piMap (fun i => W.sum L (p.e i) v) ∘ₗ (LinearEquiv.piCurry _ fun (_ : ι) (_ : p.γ) => W.Γ v).toLinearMap) ∘ₗ W.block p.y u v

omit [Fintype ι] in
theorem lin_apply (x i) : p.lin L u v x i = ∑ g, ∑ c, W.Ψ L (p.e i g) v (W.act _ v (up W.ψ (p.y ⟨i, g⟩ c)) (x c)) :=
  (W.sum_apply ..).trans (Finset.sum_congr rfl fun g _ => (congrArg (W.Ψ L (p.e i g) v) (W.block_apply p.y x ⟨i, g⟩)).trans (map_sum ..))

abbrev add : W.Vectors M a := ⟨p.γ ⊕ q.γ, p.β ⊕ q.β, fun i => Sum.elim (p.e i) (q.e i), .of fun r => r.2.elim (fun g => Sum.elim (p.y ⟨r.1, g⟩) 0) fun g => Sum.elim 0 (q.y ⟨r.1, g⟩), by
  rintro ⟨_, _ | _⟩ (_ | _); exacts [p.mem .., zero_mem _, zero_mem _, q.mem ..]⟩

abbrev map (f : ∀ j i, T.Maps M (a i) (b j)) : W.Vectors M b := ⟨Σ _ : ι, p.γ, p.β, fun j g => (p.e g.1 g.2).map (f j g.1), .of (p.y ·.2), fun _ => p.mem _⟩

theorem range_sum {K U V α β : Type} [Ring K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] {f : (α → U) →ₗ[K] V} {g : (β → U) →ₗ[K] V} {h : (α ⊕ β → U) →ₗ[K] V}
    (e : ∀ x, h x = f (x ∘ .inl) + g (x ∘ .inr)) : h.range = f.range ⊔ g.range := Submodule.ext fun _ => by
  rw [Submodule.mem_sup]
  exact ⟨fun ⟨x, k⟩ => ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, (e x).symm.trans k⟩, by rintro ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩; exact ⟨Sum.elim x y, e _⟩⟩

omit [Fintype ι] in
theorem range_add : ((p.add q).lin L u v).range = (p.lin L u v).range ⊔ (q.lin L u v).range := range_sum fun x => funext fun i =>
  ((p.add q).lin_apply x i).trans (by simp [lin_apply, W.act_zero])

omit [Fintype ι] in
theorem img_add : Mx.img ((p.add q).val A) = Mx.img (p.val A) ⊔ Mx.img (q.val A) := range_sum fun x => funext fun i => by simp [val, mulVec, dotProduct]

omit [Fintype κ] in
theorem range_map (f : ∀ j i, T.Maps M (a i) (b j)) (z : 0 ≤ v) : ((p.map f).lin L u v).range = (p.lin L u v).range.map (push L f (v + 1)) :=
  .trans (congrArg _ (LinearMap.ext fun x => funext fun j => by
    refine (lin_apply ..).trans (.trans ?_ (push_apply L f (p.lin L u v x) j).symm)
    simp only [lin_apply, map_sum, Fintype.sum_sigma, W.Ψ_apply L _ z]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Maps.lim_trans ..)) (LinearMap.range_comp ..)

variable [Serves Y.C F]

omit [Fintype κ] in
theorem val_map (f : ∀ j i, T.Maps M (a i) (b j)) : (p.map f).val B = W.lift (pushMat A B f) * p.val A := Matrix.ext fun r c => by
  simp only [val, pushMat, map_apply, of_apply, mul_apply, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => .trans (Finset.sum_congr rfl fun g _ => ?_) Finset.sum_comm
  simp only [← mat_G (A i), mulVec, dotProduct, map_sum, map_mul (up W.j), Finset.sum_mul, mul_assoc]

theorem eventually_len (c : T.Clears) (z : 0 < ε) : ∀ᶠ u in atTop, ∀ᶠ v in atTop, |mass (p.lin L u v).range - mass (Mx.img (p.val A)) * area v| ≤ ε * area v := by
  classical
  rw [mass_img, show p.val A = (blockDiagonal' fun i => W.lift (mx (A i).G (p.e i))) * p.y from Matrix.ext fun ⟨i, r⟩ c => by
    rw [mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun j n => Finset.sum_eq_zero fun _ _ => by rw [blockDiagonal'_apply_ne _ _ _ n.symm, zero_mul]]
    simp only [blockDiagonal'_apply_eq]; rfl]
  exact (Presents.pi fun i => W.presents c (A i) (p.e i)).eventually p.mem z

end Plane.Vectors

def Plane.Matches (𝒵 : T.Family L a) (Z : Submodule (Up W.E)ᵐᵒᵖ ((Σ i, Fin (k i)) → Up W.E)) : Prop :=
  ∀ ε > 0, ∃ p : W.Vectors M a, Close ε Z (Mx.img (p.val A)) ∧ ∀ᶠ u in atTop, ∀ᶠ v in atTop, Close (ε * area v) (𝒵 v) (p.lin L u v).range

variable {W} in
theorem Plane.Vectors.matches (p : W.Vectors M a) (z : 0 ≤ u) (m : ∀ r c, up W.ψ (p.y r c) ∈ W.wide u) : W.Matches A (fun v => (p.lin L u v).range) (Mx.img (p.val A)) := fun ε pos => by
  classical
  refine ⟨p, and_self_iff.2 ((relLength_eq_zero_of_le le_rfl).trans_le pos.le), (eventually_ge_atTop u).mono fun w le => ?_⟩
  filter_upwards [(((tendsto_ratio u).sub (tendsto_ratio w)).const_mul (Fintype.card p.β : ℝ)).eventually_le_const (u := ε) (by simpa), eventually_ge_atTop w, eventually_ge_atTop 1] with v small big one
  replace one := one_pos.trans_le (one_le_area one)
  have mem := W.one_mem (sub_nonneg.2 (sub_le_sub_left le v))
  have k := (W.even (y := (1 : Matrix p.β p.β _)) (sub_nonneg.2 big) (sub_le_sub_left le v) fun a b => by rw [one_apply]; split; exacts [mem, zero_mem _]).1
  have e : p.lin L w v = p.lin L u v ∘ₗ blocks (W.act _ _ <| (1 : Matrix p.β p.β _) · ·) := LinearMap.ext fun x => funext fun i => by
    simp only [LinearMap.comp_apply, lin_apply, blocks_apply]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_eq_single c fun _ n => by rw [one_apply_ne' n, W.act_zero], one_apply_eq, W.act_act mem ((sub_sub_cancel v u).symm ▸ m ..), _root_.mul_one]
  have l := (len_comp (p.lin L u v) (blocks (W.act (v - w) _ <| (1 : Matrix p.β p.β _) · ·))).2.2
  have null := relLength_eq_zero_of_le (e ▸ LinearMap.range_comp_le_range .. : (p.lin L w v).range ≤ (p.lin L u v).range)
  rw [← e, W.Rk_top (sub_nonneg.2 (le.trans big))] at l; rw [← sub_div, ← mul_div_assoc, div_le_iff₀ one] at small; rw [Mx.rk_one] at k
  exact .of_mass (null.trans_le (by positivity)) (show len _ + xs (p.lin L w v).range (p.lin L u v).range ≤ len (p.lin L w v) + _ by linarith)

namespace Plane.Matches
variable {W A} {𝒳 𝒵 : T.Family L a} {U Z : Submodule (Up W.E)ᵐᵒᵖ ((Σ i, Fin (k i)) → Up W.E)} (h : W.Matches A 𝒵 Z)

theorem bot : W.Matches A (fun _ => ⊥) ⊥ := by
  convert (⟨Empty, Empty, nofun, 0, fun _ _ => zero_mem _⟩ : W.Vectors M a).matches A le_rfl nofun <;> exact (LinearMap.range_eq_bot.2 (Subsingleton.elim ..)).symm

include h

theorem sup (g : W.Matches A 𝒳 U) : W.Matches A (fun v => 𝒵 v ⊔ 𝒳 v) (Z ⊔ U) := fun ε pos =>
  let ⟨⟨p, a, x⟩, q, b, y⟩ := And.intro (h _ (half_pos pos)) (g _ (half_pos pos))
  ⟨p.add q, p.img_add A q ▸ (a.sup b).mono (by simp), (x.and y).mono fun _ k => (k.1.and k.2).mono fun _ k => p.range_add q ▸ (k.1.sup k.2).mono (by linarith)⟩

variable [Serves Y.C F]

theorem map (f : ∀ j i, T.Maps M (a i) (b j)) : W.Matches B (fun v => (𝒵 v).map (push L f _)) (Z.map (Mx.lin (W.lift <| pushMat A B f))) := fun ε pos =>
  let ⟨p, a, x⟩ := h ε pos
  ⟨p.map f, by rw [p.val_map A, Mx.img_mul]; exact a.map _, x.mono fun _ k => (k.and (eventually_ge_atTop 0)).mono fun _ k => p.range_map f k.2 ▸ k.1.map _⟩

theorem tendsto (c : T.Clears) : Tendsto (fun v => mass (𝒵 v) / area v) atTop (𝓝 (mass Z)) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => by
  obtain ⟨p, a, x⟩ := h _ (div_pos pos three_pos)
  obtain ⟨u, x, y⟩ := (x.and (p.eventually_len A c (div_pos pos three_pos))).exists
  filter_upwards [x, y, eventually_ge_atTop 1] with v x y one
  replace one := one_pos.trans_le (one_le_area one)
  obtain ⟨a, x, y⟩ := And.intro (abs_le.1 a.abs_le) (And.intro (abs_le.1 x.abs_le) (abs_le.1 y))
  rw [Real.closedBall_eq_Icc, Set.mem_Icc, le_div_iff₀ one, div_le_iff₀ one]
  constructor <;> linarith [x.1, x.2, y.1, y.2, mul_le_mul_of_nonneg_right a.1 one.le, mul_le_mul_of_nonneg_right a.2 one.le]

theorem tendsto_excess_div_area (g : W.Matches A 𝒳 U) (c : T.Clears) : Tendsto (fun v => xs (𝒵 v) (𝒳 v) / area v) atTop (𝓝 (xs Z U)) := by
  simpa only [relLength_eq_mass_sup_sub, sub_div] using ((h.sup g).tendsto c).sub (g.tendsto c)

theorem inf {𝒴 V} (g : W.Matches B 𝒴 V) (c : T.Clears) (f : ∀ j i, T.Maps M (a i) (b j))
    (dense : ∀ ε > 0, ∃ p : W.Vectors M a, Close ε (Z ⊓ V.comap (Mx.lin (W.lift <| pushMat A B f))) (Mx.img (p.val A))) :
    W.Matches A (fun v => 𝒵 v ⊓ (𝒴 v).comap (push L f _)) (Z ⊓ V.comap (Mx.lin (W.lift <| pushMat A B f))) := fun ε pos => by
  obtain ⟨p, near⟩ := dense _ (div_pos pos four_pos)
  refine ⟨p, near.mono (by linarith), ((eventually_ge_atTop 0).and (eventually_all.2 fun r => eventually_all.2 (p.mem r))).mono fun u k => ?_⟩
  have m := p.matches A k.1 k.2
  have t := (m.tendsto_excess_div_area h c).add ((m.map B f).tendsto_excess_div_area g c)
  have x := (relLength_mono₂ le_rfl inf_le_left).trans near.2
  have y := (relLength_map_left ..).trans_le ((relLength_mono₂ le_rfl inf_le_right).trans near.2)
  have z := (abs_le.1 near.abs_le).2
  rw [mass_inf, ← relLength_map_left] at z
  filter_upwards [t.eventually_le_const (u := ε) (by linarith), ((((h.tendsto c).sub ((h.map B f).tendsto_excess_div_area g c)).sub (m.tendsto c)).add t).eventually_le_const (u := ε) (by linarith),
    eventually_ge_atTop 1] with v x y one
  simp only [← add_div, ← sub_div, div_le_iff₀ (one_pos.trans_le (one_le_area one)), relLength_map_left] at x y
  have := relLength_inf_le₂ (p.lin L u v).range (𝒵 v) ((𝒴 v).comap (push L f _))
  exact .of_mass (this.trans x) (by rw [mass_inf]; linarith)

end FormsAsCovers.Summit.Prime.Yoneda.Plane.Matches
