import Gln.GaussianModel.Varieties.Jets.Syzygy
import Gln.GaussianModel.Varieties.Jets.BundleResolution

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety Finset Filter Matrix
open Fintype (card)

variable {k σ ι : Type} [CommRing k] {X : Variety k} {S : Blocks}

theorem exists_splits [Fintype σ] [Fintype ι] [DecidableEq ι] {x : X.System σ} {c : ℕ} (P : σ → Matrix ι ι X.A) (maps : ∀ j, x.scale.Maps 0 c (P j))
    {K : Submodule X.A (ι → X.A)} (mem : ∀ j i, P j i ∈ K) (eq : ∀ j, ∀ v ∈ K, v ᵥ* P j = x.val j ^ c • v) (a : ℕ) :
    ∃ (f : Matrix (σ × ι) ι X.A) (g : Matrix ι (σ × ι) X.A), x.scale.Splits (2 * a + c) (-(a + c : ℕ)) a (a + c : ℕ) f g ∧ (∀ i, f i ∈ K) ∧ ∀ v ∈ K, v ᵥ* g = 0 := by
  classical
  let f : Matrix (σ × ι) ι X.A := fun i => (x.scale.pow ι i.1 (2 * a) * P i.1) i.2
  let g : Matrix ι (σ × ι) X.A := fun r i => (x.scale.pow ι i.1 c - P i.1) r i.2
  have hf (i) : f i ∈ K := by simpa [f, pow_eq] using! K.smul_mem (x.val i.1 ^ (2 * a)) (mem i.1 i.2)
  have hg (v) (m : v ∈ K) : v ᵥ* g = 0 := funext fun i =>
    congrFun (show v ᵥ* (x.scale.pow ι i.1 c - P i.1) = 0 by simp [vecMul_sub, pow_eq, vecMul_smul, eq _ v m]) i.2
  refine ⟨f, g, ⟨fun i => (x.scale.maps_pow i.1 rfl).mul (maps i.1).cast i.2, fun r i => (x.scale.maps_pow i.1 (by simp)).sub (maps i.1).cast r i.2,
    funext fun i => hg _ (hf i), fun j => ?_⟩, hf, hg⟩
  let h : Matrix (σ × ι) ι X.A := fun r i => (1 : Matrix (σ × ι) _ X.A) r (j, i)
  let h' : Matrix ι (σ × ι) X.A := fun i => (1 : Matrix (σ × ι) _ X.A) (j, i)
  refine ⟨h * x.scale.pow ι j (2 * a), h', .mul (b := (a + c : ℕ)) (fun r i => Scale.maps_one r (j, i)) (x.scale.maps_pow j (by omega)),
    .cast (a := 0) (b := 0) fun i => Scale.maps_one (j, i), ?_⟩
  rw [← Matrix.mul_assoc, show g * h = x.scale.pow ι j c - P j from funext₂ fun r i => congrFun₂ (Matrix.mul_one g) r (j, i),
    show h' * f = x.scale.pow ι j (2 * a) * P j from funext fun i => congrFun (Matrix.one_mul f) (j, i), ← x.scale.pow_comm, ← mul_add, sub_add_cancel, Scale.pow_add]

variable (X) [e : Embedded X S] [base : Base X]

instance (z : Size S) (a) : Nonempty (z.Middle X a) := have ⟨β, ⟨b⟩⟩ := nonempty_basis X (a • e.unit z.u + a • e.unit z.u); ⟨β, b⟩

theorem Size.vol_pos (z : Size S) : 0 < z.vol := S.vol_pos fun i => mod_cast z.pos i

theorem exists_card_middle (a : ℕ) : ∃ C : ℝ, ∀ (z : Size S) (m : z.Middle X a), card m.β ≤ C * z.vol := by
  have := base.domain
  refine (exists_basis X (a + a)).imp fun C h z m => ?_
  have := h z.u z.pos (fun i => ((a + a) • z.u) i) (by simp)
  rw [← Embedded.unit, e.unit_times, add_smul] at this
  obtain ⟨β, b, l⟩ := this
  rwa [Fintype.card_congr (m.basis.indexEquiv b)]

theorem eventually_projection : ∀ᶠ a : ℕ in atTop, ∀ᶠ l in atTop, ∃ c : ℕ, ∀ (z : Sizes S) (m : (z.nth 0).Middle X a) j,
    ∃ P : Matrix (Fin l → m.β) (Fin l → m.β) (X.prod X).A, ((z.nth 0).axes₂ X).scale.Maps 0 c P ∧ (∀ i, P i ∈ chain (fun i => e.thick (z.t i)) m.basis l) ∧
      ∀ v ∈ chain (fun i => e.thick (z.t i)) m.basis l, v ᵥ* P = ((z.nth 0).axes₂ X).val j ^ c • v := by
  filter_upwards [eventually_large X, eventually_model X] with a large h
  refine h.mono fun l ⟨c, h⟩ => ⟨c + (l + 1) * a, fun z m j => ?_⟩
  obtain ⟨ι, ψ, v, lin, deg, sum⟩ := h z m j
  have M := (large.model z m l).2.2
  set x := (z.nth 0).axes₂ X
  set ν := (z.model m l).2
  let F : (X.prod X).Mod := .pi fun _ : Fin l → m.β => (X.prod X).O
  let s := x.val j ^ ((l + 1) * a)
  let n (w) : F := ∑ i, (s * ψ i (Pi.single w 1)) • ν (v i)
  let P : Matrix _ _ (X.prod X).A := .of fun w => F.proj ((c + (l + 1) * a) • x.deg) (n w)
  refine ⟨P, fun w r => Mod.mem_of_eq (X.prod X).O (Mod.mem_pi.1 (F.proj_mem ((c + (l + 1) * a) • x.deg) (n w)) r) (by rw [sub_zero, natCast_zsmul]),
    fun w => F.proj_mem_of_mem (sum_mem fun i _ => Submodule.smul_mem _ _ ((mem_chain ..).2 ?_)) _,
    fun _ h => LinearMap.eqOn_span (f := P.vecMulLinear) (g := .lsmul _ _ (x.val j ^ (c + (l + 1) * a))) (fun f hf => ?_) h⟩
  · obtain ⟨g, c, h⟩ := deg i
    rw [add_zero] at h
    exact (M.iff (e.mem_cone_prod.1 c).1 (e.mem_cone_prod.1 c).2 (M.mem h)).2 ⟨_, h, rfl⟩
  obtain ⟨chain, g, hf⟩ := hf
  by_cases cone : g ∈ (Embedded.prod (e := e) (e' := e)).cone
  swap; rw [show f = 0 from funext fun w => Embedded.eq_zero_of_notMem _ (hf w) cone, map_zero, map_zero]
  have cone' : g + (l • a • e.unit z.u, 0) ∈ (Embedded.prod (e := e) (e' := e)).cone := add_mem cone (e.mem_cone_prod.2 ⟨nsmul_mem (e.smul_mem_cone ..) l, zero_mem _⟩)
  obtain ⟨ξ, mem, q⟩ := (M.iff (f := s • f) (e.mem_cone_prod.1 cone').1 (e.mem_cone_prod.1 cone').2 fun w => (X.prod X).mul_mem ((X.prod X).pow_mem (x.mem j) _) (hf w) <|
    Prod.ext (show ((l + 1) * a) • e.unit z.u + g.1 = g.1 + l • a • e.unit z.u + a • e.unit z.u by module)
      (show ((l + 1) * a) • e.unit z.u + g.2 = g.2 + 0 + (l + 1) • a • e.unit z.u by module)).1 (chain.smul s)
  have key : ∑ w, f w • n w = x.val j ^ (c + (l + 1) * a) • f := by
    have := congrArg ν (sum _ cone' ξ (Mod.mem_of_eq _ mem (add_zero _).symm))
    simp only [map_sum, map_smul, q, Map.id_ring, RingHom.id_apply] at this lin
    rw [pow_add, mul_smul, ← this]
    simp only [n, smul_sum, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [lin, pi_eq_sum_univ' f]
    simp only [map_sum, lin, mul_sum, sum_smul, mul_left_comm s]
  refine (vecMul_eq_sum ..).trans (.trans ?_ (F.proj_of_mem (F.smul_mem ((X.prod X).pow_mem (x.mem j) (c + (l + 1) * a)) (Mod.mem_pi.2 hf))))
  rw [LinearMap.lsmul_apply, ← key, map_sum]
  exact sum_congr rfl fun w _ => by rw [add_comm _ g, F.proj_add_smul (hf w)]; rfl

theorem bundles_syzygy : ∀ᶠ a : ℕ in atTop, ∀ᶠ l in atTop, ∃ c C, ∀ (z : Sizes S) (m : (z.nth 0).Middle X a),
    IsBundle ((z.nth 0).axes₂ X) c (C * (z.nth 0).vol ^ l) (z.Ω m l) := by
  refine (eventually_projection X).mono fun a h => h.mono fun l ⟨c, h⟩ => ?_
  obtain ⟨C, le⟩ := exists_card_middle X a
  refine ⟨a + c, C ^ l, fun z m => isBundle_of fun j => ?_⟩
  obtain ⟨P, maps, mem, eq⟩ := h z m j
  set x := (z.nth 0).axes₂ X
  refine ⟨.of (Fin l → m.β), fun w => x.val j ^ (2 * a) • ⟨P w, mem w⟩, fun w => x.val j ^ c • LinearMap.proj (φ := fun _ => (X.prod X).A) w ∘ₗ Submodule.subtype _,
    by simpa [mul_pow] using pow_le_pow_left₀ (by simp) (le _ m) l, fun w => Mod.mem_pi.2 fun r => (X.prod X).mul_mem ((X.prod X).pow_mem (x.mem j) _) (maps w r)
      (show (2 * a) • x.deg + (c - 0 : ℤ) • x.deg = (a + c) • x.deg + a • x.deg by module), fun f => Subtype.ext ?_⟩
  rw [Submodule.coe_sum, Submodule.coe_smul, show 2 * (a + c) = 2 * a + c + c by ring, pow_add, mul_smul, ← eq _ f.2, vecMul_eq_sum, smul_sum]
  exact sum_congr rfl fun w _ => show (x.val j ^ c * f.1 w) • x.val j ^ (2 * a) • P w = _ by module

theorem splits_syzygy : ∀ᶠ a : ℕ in atTop, ∀ᶠ l in atTop, ∃ (c b : ℕ) (C : ℝ), ∀ (z : Sizes S) (m : (z.nth 0).Middle X a),
    ∃ (ι κ : Idx) (f : Matrix ι (Fin l → m.β) (X.prod X).A) (g : Matrix (Fin l → m.β) κ (X.prod X).A),
      ((z.nth 0).axes₂ X).scale.Splits c (-b) a b f g ∧ card ι ≤ C * (z.nth 0).vol ^ l ∧ card κ ≤ C * (z.nth 0).vol ^ l ∧
      (∀ i, IsChain (fun i => e.thick (z.t i)) m.basis l (f i)) ∧ ∀ v, IsChain (fun i => e.thick (z.t i)) m.basis l v → Matrix.vecMul v g = 0 := by
  refine (eventually_projection X).mono fun a h => h.mono fun l ⟨c, h⟩ => ?_
  obtain ⟨C, le⟩ := exists_card_middle X a
  refine ⟨2 * a + c, a + c, ((S.prod S).width + 1) * C ^ l, fun z m => ?_⟩
  choose P maps mem eq using h z m
  obtain ⟨f, g, s, hf, hg⟩ := exists_splits P maps mem eq a
  have : card (Fin ((S.prod S).width + 1) × (Fin l → m.β)) ≤ ((S.prod S).width + 1) * C ^ l * (z.nth 0).vol ^ l := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc, ← mul_pow]; push_cast; gcongr; exact le _ m
  exact ⟨.of _, .of _, f, g, s, this, this, fun i => (mem_chain ..).1 (hf i), fun v h => hg v ((mem_chain ..).2 h)⟩

end GaussianVarieties.Jets
