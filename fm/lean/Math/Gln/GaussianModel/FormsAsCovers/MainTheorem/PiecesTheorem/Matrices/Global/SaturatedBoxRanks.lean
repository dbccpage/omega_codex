import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.RayMeans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BoundedSubspaces

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix NearSectionPair
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_map_left relLength_mono₂ relLength_sup_le₂ relLength_eq_zero_of_le relLength_triangle₂)
open Fintype (card)

variable {F Ω P ι κ α β γ : Type} [OpField F] [OpField Ω] [Divisors P] {d m : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι] [Fintype κ]
  [Fintype β] [Fintype γ] {S : Exchange Y.C F} {T : NearSectionPair H S} (L : Flat fun _ => M) {φ : F →ₒ Ω} (W : Plane S φ T.reserved) {𝒪 : Order Y.C F} {a : ι → Deg H} {b : κ → Deg H} {k : ι → ℕ} {l : κ → ℕ}
  {u v w θ g : ℝ × ℝ} {ε δ μ r : ℝ} {y : Up Ω} {z : Up F}

variable (κ γ) in
abbrev padded {R : Type} [Zero R] (x : Matrix α β R) : Matrix (Σ _ : κ, α ⊕ γ) β R := of fun r j => r.2.elim (x · j) fun _ => 0

namespace NearSectionPair

def Letter.IsExact {a} (e : T.Letter M a) : Prop := ∀ ⦃u z v w x⦄, 0 ≤ w → 0 ≤ u → S.IsPoly u z → Lies T.reserved z → v + u ≤ w → x ∈ S.O v → z • x ∈ S.O w →
  e.π L w (z • x) = Free.act L _ _ (up T.ι z) (e.π L v x)

variable (T a) in
abbrev Rays := ∀ v : ℝ × ℝ, Submodule Y.flat.Cᵐᵒᵖ (∀ i, L.mod.obj (a i + T.deg v))

variable (T a) in
def times (z : Up F) (v w : ℝ × ℝ) := LinearMap.piMap fun i => Free.act L (a i + T.deg v) (a i + T.deg w) (up T.ι z)

variable {L}

def Rays.IsPure (𝒩 : T.Rays L a) (θ : ℝ × ℝ) (z : Up F) : Prop := ∀ ⦃v w⦄, 0 ≤ v → v + θ = w → (𝒩 w).comap (T.times L a z v w) = 𝒩 v

def Rays.box (𝒦 : T.Rays L a) (θ : ℝ × ℝ) (z : Up F) : T.Rays L a := fun v => 𝒦 v ⊔ (T.times L a z (v - θ) v).range

end NearSectionPair

def IsMargin (g : ℝ × ℝ) : Prop := ∃ t ∈ Set.Ioc (0 : ℝ) 1, (t, t) = g

theorem IsMargin.mem : IsMargin g → g ∈ Set.Icc 0 1 | ⟨_, m, e⟩ => e ▸ ⟨⟨m.1.le, m.1.le⟩, m.2, m.2⟩

namespace Plane

structure Scalar (θ : ℝ × ℝ) (y : Up Ω) (z : Up F) : Prop where
  nonneg : 0 ≤ θ
  mem : y ∈ W.wide θ
  comm (x : Up W.E) : Commute y (up W.ψ x)
  poly : S.IsPoly θ z
  lies : Lies T.reserved z
  unit : IsUnit z
  jets {v w : ℝ × ℝ} : 0 ≤ v → v + θ = w → ∀ x, W.κ w (W.act v w y x) = z • W.κ v x

def reduced (y : Up Ω) (θ : ℝ × ℝ) (m : ℕ) (x : Matrix α β (Up W.E)) (u v : ℝ × ℝ) : Submodule (Up Y.C)ᵐᵒᵖ (α → W.Γ v) :=
  (W.block x u (v + m • θ)).range.comap ((W.act v _ (y ^ m)).compLeft α) ⊔ ((W.act (v - θ) v y).compLeft α).range

def MatchesCellLattice (C : Reduction (Up W.E)) (y : Up Ω) (θ : ℝ × ℝ) (μ δ : ℝ) : Prop := ∀ ⦃α β γ : Type⦄ [Fintype α] [Fintype β] [Fintype γ] (x : Matrix α β (Up W.E)) (z : Matrix α γ (Up W.E)),
  (∀ i j, x i j ∈ W.ring) → (∀ i j, z i j ∈ W.ring) → ∀ᶠ u in atTop, ∀ᶠ m in atTop, ∀ᶠ s in atTop, ∀ᶠ p in atTop,
    |xs (W.reduced y θ m x u (p, s)) (W.reduced y θ m z u (p, s)) - μ * xs (C.red x) (C.red z) * p| ≤ card α * δ * p ∧
      xs ⊤ (W.reduced y θ m z u (p, s)) ≤ (μ * (card α - Mx.rk z) + card α * δ) * p

theorem scalar_one (p : 0 ≤ u) : W.Scalar u 1 1 := ⟨p, W.one_mem p, fun _ => .one_left _, Pads.IsPoly.one.mono p, .of_fixed smul_one, isUnit_one,
  fun z e x => (W.act_one z (e ▸ le_add_of_nonneg_right p) x).trans (one_smul ..).symm⟩

theorem κ_near (m : IsMargin g) (p : 0 ≤ v) (e : v + g = w) (x) : W.κ v x ∈ S.O w :=
  let ⟨t, z, k⟩ := m; S.mem_O.2 ⟨t, z.1, by simpa [k, ← e] using (W.range p).le ⟨x, rfl⟩⟩

theorem exists_near (e : ∀ i, γ → T.Letter M (a i)) (v w) : ∃ f : ((Σ _ : ι, γ) → W.Γ v) →ₗ[(Up Y.C)ᵐᵒᵖ] ∀ i, L.mod.obj (a i + T.deg w),
    (∀ x, W.κ v x ∈ S.O w) → ∀ x i, f x i = ∑ c, (e i c).π L w (W.κ v (x ⟨i, c⟩)) := by
  by_cases m : ∀ x, W.κ v x ∈ S.O w
  swap; · exact ⟨0, (absurd · m)⟩
  have (i) (e : T.Letter M (a i)) : ∃ f : W.Γ v →ₗ[(Up Y.C)ᵐᵒᵖ] L.mod.obj (a i + T.deg w), ∀ x, f x = e.π L _ (W.κ v x) :=
    ⟨⟨⟨fun x => e.π L _ (W.κ v x), fun x y => (congrArg (e.π L _) (LinearMap.map_add ..)).trans ((congrArg _ (T.π_add L e.good (m x) (m y))).trans (LinearMap.map_add ..))⟩,
      fun c x => (congrArg (e.π L _) (LinearMap.map_smul ..)).trans ((congrArg _ (T.π_smul L e.good (m x) c.unop)).trans (LinearMap.map_smul ..))⟩, fun _ => rfl⟩
  choose f k using this
  exact ⟨.pi fun i => ∑ c, f i (e i c) ∘ₗ .proj ⟨i, c⟩, fun _ x i => (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun _ _ => k ..)⟩

def cover (e : ∀ i, γ → T.Letter M (a i)) (v w : ℝ × ℝ) := (W.exists_near L e v w).choose

variable {L W} {e : ∀ i, γ → T.Letter M (a i)} {𝒦 𝒩 : T.Rays L a} (margin : IsMargin g)

include margin in
theorem cover_apply (p : 0 ≤ v) (k : v + g = w) (x i) : W.cover L e v w x i = ∑ c, (e i c).π L w (W.κ v (x ⟨i, c⟩)) := (W.exists_near L e v w).choose_spec (W.κ_near margin p k) x i

include margin in
theorem cover_one [Serves Y.C F] (p : 0 ≤ v) (k : v + g = w) (x) : T.times L a 1 w (v + 1) (W.cover L e v w x) = fun i => W.sum L (e i) v (x ⟨i, ·⟩) := funext fun i => by
  rw [NearSectionPair.times, LinearMap.coe_piMap, Pi.map_apply, cover_apply margin p k, sum_apply, map_sum, map_one]
  exact Finset.sum_congr rfl fun c _ => ((W.Ψ_apply L _ p _).trans ((e i c).π_one L (k ▸ add_le_add le_rfl margin.mem.2) (W.κ_near margin p k _))).symm

namespace Scalar
variable (h : W.Scalar θ y z)
include h

theorem pow : ∀ m : ℕ, W.Scalar (m • θ) (y ^ m) (z ^ m)
  | 0 => by
    rw [zero_smul, pow_zero, pow_zero]
    exact ⟨le_rfl, W.one_mem le_rfl, fun _ => .one_left _, .one, .of_fixed smul_one, isUnit_one, fun p e x => (W.act_one p (by simp [← e]) x).trans (one_smul ..).symm⟩
  | m + 1 => by
    have k := pow m
    rw [succ_nsmul, pow_succ, pow_succ]
    refine ⟨add_nonneg k.1 h.1, W.mul k.2 h.2, fun x => (k.3 x).mul_left (h.3 x), k.4.mul h.4, (lying _ _).mul_mem k.5 h.5, k.6.mul h.6, fun {v w} p e x => ?_⟩
    rw [← add_assoc, add_right_comm] at e
    rw [← W.act_act (v := v + θ) (by simpa using h.2) (by simpa [← e] using k.2), k.jets (add_nonneg p h.1) e, h.jets p rfl, mul_smul]

theorem injective (p : 0 ≤ v) (e : v + θ = w) : Function.Injective (W.act v w y) := fun _ _ k => W.injective p (h.unit.smul_bijective.1 (by simp only [← h.jets p e, k]))

theorem reduced_pad [Nonempty κ] (x : Matrix α β (Up W.E)) (p : 0 ≤ v) : letI J : (α → W.Γ v) →ₗ[(Up Y.C)ᵐᵒᵖ] _ := .pi fun r : Σ _ : κ, α ⊕ γ => r.2.elim .proj 0
    W.reduced y θ m (padded κ γ x) u v = (W.reduced y θ m x u v).map J ⊔ ((W.act (v - θ) v y).compLeft _).range := by
  have val (t) (r : Σ _ : κ, α ⊕ γ) : W.block (padded κ γ x) u (v + m • θ) t r = r.2.elim (W.block x u _ t) 0 := by obtain ⟨_, _ | _⟩ := r <;> simp [block_apply, W.act_zero]
  refine le_antisymm (sup_le_sup_right ?_ _) (sup_le (Submodule.map_le_iff_le_comap.2 (sup_le ?_ ?_)) le_sup_right)
  · rintro w ⟨t, e⟩
    replace e (r) := (val t r).symm.trans (congrFun e r)
    refine ⟨(w ⟨Classical.ofNonempty, .inl ·⟩), Submodule.mem_sup_left ⟨t, funext (e ⟨_, .inl ·⟩)⟩, funext fun r => (h.pow m).injective p rfl (.trans ?_ (e r))⟩
    obtain ⟨_, i | _⟩ := r; exacts [(e ⟨_, .inl i⟩).symm, map_zero _]
  · refine fun w ⟨t, e⟩ => Submodule.mem_sup_left ⟨t, funext fun r => ?_⟩
    rw [val, e]; obtain ⟨_, _ | _⟩ := r <;> simp
  rintro _ ⟨w, rfl⟩; exact Submodule.mem_sup_right ⟨(·.2.elim w 0), by ext ⟨_, _ | _⟩ <;> simp⟩

variable [Serves Y.C F]

omit [Fintype ι] in
theorem times {y' z'} (g : W.Scalar u y' z') {t} (p : v + θ = t) (q : t + u = w) (x) : T.times L a z' t w (T.times L a z v t x) = T.times L a (z' * z) v w x :=
  funext fun i => by
    simp only [NearSectionPair.times, LinearMap.coe_piMap, Pi.map_apply, map_mul (up T.ι)]
    exact Free.act_act L (by simpa [← p] using T.poly_mem h.1 h.poly) (by simpa [← q] using T.poly_mem g.1 g.poly) (x i)

omit [Fintype ι] in
theorem pure (k : 𝒩.IsPure θ z) : ∀ m : ℕ, 𝒩.IsPure (m • θ) (z ^ m)
  | 0 => fun v w _ e => by
    obtain rfl : v = w := by simpa using e
    exact Submodule.ext fun x => Iff.of_eq (congrArg (· ∈ 𝒩 v) (funext fun i => by simpa [NearSectionPair.times] using Free.act_one L (x i)))
  | m + 1 => fun v w p e => by
    rw [succ_nsmul', ← add_assoc] at e
    rw [← k p rfl, ← pure k m (add_nonneg p h.1) e, ← Submodule.comap_comp, pow_succ]; exact congrArg (Submodule.comap · _) (LinearMap.ext (h.times (h.pow m) rfl e · |>.symm))

variable (exact : ∀ i c, (e i c).IsExact L) {x : Matrix (Σ _ : ι, γ) β (Up W.E)}
include margin exact

omit [Serves Y.C F] in
theorem cover {v' w'} (p : 0 ≤ v) (a : v + g = w) (k : v + θ = v') (l : w + θ = w') (x) :
    W.cover L e v' w' ((W.act v v' y).compLeft _ x) = T.times L _ z w w' (W.cover L e v w x) := funext fun i => by
  have q := k ▸ add_nonneg p h.nonneg
  have b : v' + g = w' := by rw [← k, ← l, ← a, add_right_comm]
  rw [NearSectionPair.times, LinearMap.coe_piMap, Pi.map_apply, cover_apply margin p a, cover_apply margin q b, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← exact i c (b ▸ add_nonneg q margin.mem.1) h.nonneg h.poly h.lies l.le (W.κ_near margin p a _) (h.jets p k _ ▸ W.κ_near margin q b _)]
  exact congrArg _ (h.jets p k _)

omit [Serves Y.C F] in
theorem reduced_le (p : θ ≤ w - g) : (W.reduced y θ m x u (w - g)).map (W.cover L e _ w) ≤
    (W.cover L e _ (w + m • θ) ∘ₗ W.block x u (w - g + m • θ)).range.comap (T.times L a (z ^ m) w _) ⊔ (T.times L a z (w - θ) w).range := by
  rw [reduced, Submodule.map_sup]
  refine sup_le_sup ?_ ?_
  · rintro _ ⟨s, ⟨t, k⟩, rfl⟩; exact ⟨t, (congrArg (W.cover L e _ _) k).trans ((h.pow m).cover margin exact (h.1.trans p) (sub_add_cancel ..) rfl rfl s)⟩
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨_, (h.cover margin exact (sub_nonneg.2 p) (by abel) (sub_add_cancel ..) (sub_add_cancel ..) s).symm⟩

theorem relations_le (pure : 𝒦.IsPure θ z) (one : 𝒦.IsPure (1 - g) 1) (null : ∀ v ≥ u, ∀ t, (fun i => W.sum L (e i) v (W.block x u v t ⟨i, ·⟩)) = 0) (p : θ ≤ w - g) (q : u ≤ w - g) :
    W.reduced y θ m x u (w - g) ≤ (𝒦.box θ z w).comap (W.cover L e _ w) := by
  have w0 := margin.mem.1.trans (sub_nonneg.1 (h.1.trans p))
  refine Submodule.map_le_iff_le_comap.1 ((h.reduced_le margin exact p).trans (sup_le_sup_right ((Submodule.comap_mono ?_).trans (h.pure pure m w0 rfl).le) _))
  rintro _ ⟨t, rfl⟩
  rw [← one (w := w - g + m • θ + 1) (add_nonneg w0 (h.pow m).1) (by abel), Submodule.mem_comap, LinearMap.comp_apply,
    cover_one margin (add_nonneg (h.1.trans p) (h.pow m).1) (by abel), null _ (le_add_of_le_of_nonneg q (h.pow m).1)]
  exact Submodule.zero_mem _

theorem mean_outside (pos : 0 < θ.2) (pure : 𝒩.IsPure θ z) (unit : 𝒩.IsPure (1 - g) 1) (mem : ∀ i j, up W.ψ (x i j) ∈ W.wide u) (p : 0 < ε) (ring)
    (near : ∀ᶠ v in atTop, xs ((Vectors.mk (W := W) γ β e x ring).lin L u v).range (𝒩 (v + 1)) ≤ ε * area v) :
    Mean θ (fun w => xs ((W.reduced y θ m x u (w - g)).map (W.cover L e _ w)) (𝒩 w ⊔ 𝒦.box θ z w)) ((2 * (2 * ε) - 0) * θ.2) := by
  refine (Mean.difference pos (f := fun w => xs ((W.cover L e _ (w + m • θ) ∘ₗ W.block x u (w - g + m • θ)).range.comap (T.times L a (z ^ m) w _)) (𝒩 w)) ?_).mono pos ?_
  · filter_upwards [(tendsto_atTop_add_const_right _ (m • θ) (tendsto_back g)).eventually near, (tendsto_ratio (g - m • θ)).eventually_le_const one_lt_two, eventually_ge_atTop 1] with w near two one
    have w0 := zero_le_one.trans one
    have z := one_pos.trans_le (one_le_area one)
    rw [← sub_add, div_le_iff₀ z] at two
    refine ⟨div_nonneg (relLength_nonneg ..) z.le, (div_le_iff₀ z).2 (le_trans ?_ (near.trans (by nlinarith only [two, p])))⟩
    rw [← h.pure pure m w0 rfl, ← unit (w := w - g + m • θ + 1) (add_nonneg w0 (h.pow m).1) (by abel), ← relLength_map_left, ← relLength_map_left]
    refine relLength_mono₂ ((Submodule.map_mono (Submodule.map_comap_le ..)).trans ?_) le_rfl
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (cover_one margin (add_nonneg (sub_nonneg.2 (margin.mem.2.trans one)) (h.pow m).1) (by abel) (W.block x u _ t)).symm⟩
  filter_upwards [(tendsto_back g).eventually_ge_atTop θ] with w l
  have e₁ : w - θ + m • θ + θ = w + m • θ := by abel
  refine (relLength_mono₂ (h.reduced_le margin exact l) (sup_le_sup_left (le_sup_right (a := 𝒦 w)) _)).trans ?_
  grw [relLength_sup_le₂, relLength_eq_zero_of_le (le_sup_right (a := 𝒩 w)), add_zero, ← pure (sub_nonneg.2 (l.trans (sub_le_self _ margin.mem.1))) (sub_add_cancel ..)]
  refine relLength_sup_range_le_sub ?_ _
  rintro _ ⟨s, ⟨t, k⟩, rfl⟩
  refine ⟨fun j => W.act _ _ y (t j), ?_⟩
  rw [h.times (h.pow m) (sub_add_cancel ..) rfl, ← pow_succ, pow_succ', ← (h.pow m).times h rfl e₁, ← k, LinearMap.comp_apply, LinearMap.comp_apply,
    ← h.cover (v' := w - g + m • θ) margin exact (add_nonneg (sub_right_comm w g θ ▸ sub_nonneg.2 l) (h.pow m).1) (by abel) (by abel) e₁]
  refine congrArg _ (funext fun i => ?_)
  simp only [LinearMap.compLeft_apply, Function.comp_apply, block_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [W.act_act (by simpa using h.mem) (by simpa using mem i j), W.act_act (by simpa using mem i j) (by simpa using h.mem), (h.comm _).eq]

end Scalar

theorem eventually_Icc {f : ℝ × ℝ → ℝ} (t : Tendsto f atTop (𝓝 r)) (p : 0 < ε) : ∀ᶠ v in atTop, f v ∈ Set.Icc (r - ε) (r + ε) := t (Icc_mem_nhds (by linarith) (by linarith))

theorem mean_unseen (θ0 : 0 < θ.2) (pure : 𝒦.IsPure θ z) (size : Tendsto (fun v => xs ⊤ (𝒦 v) / area v) atTop (𝓝 r)) {Z : ∀ v, Submodule (Up Y.C)ᵐᵒᵖ (_ → W.Γ v)}
    (tie : ∀ᶠ s in atTop, ∀ᶠ p in atTop, xs ⊤ (Z (p, s)) ≤ δ * p) (gen : Mean θ (fun w => xs ⊤ ((W.cover L e (w - g) w).range ⊔ (T.times L a z (w - θ) w).range)) ε) (p : 0 < ε) :
    Mean θ (fun w => unseen (W.cover L e _ w) (Z (w - g)) (𝒦.box θ z w)) (δ + (2 * (-r + ε) - (-r - ε)) * θ.2 + ε) :=
  (((Mean.of_back θ0 (f := (xs ⊤ <| Z ·)) g tie).add (.difference θ0 (f := fun v => -xs ⊤ (𝒦 v)) (eventually_Icc (by simpa only [neg_div] using size.neg) p))).add gen).mono θ0 <|
    (eventually_ge_atTop θ).mono fun v l => by
      have k := layer_top (s := T.times L a z (v - θ) v) (𝒦 v)
      rw [pure (sub_nonneg.2 l) (sub_add_cancel ..)] at k
      exact add_le_add (by change _ ≤ xs ⊤ (𝒦.box θ z v) at k; linarith) (relLength_mono₂ le_rfl (sup_le_sup_left le_sup_right _))

end FormsAsCovers.Summit.Prime.Yoneda.Plane
