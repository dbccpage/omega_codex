import Gln.GaussianModel.QuaternionForms.Tree.Circles
import Gln.GaussianModel.QuaternionForms.Tree.Rays

noncomputable section
namespace QuaternionForms.Ram
open Set Function MeasureTheory Topology Filter
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F E D B R : Type} [VField F] [VComplete F] [VField E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  {S : Scaling F D} (Δ : Disc S) {φ ψ : C(inertia D, ℝ)} {σ : inertia D} {r s : ℝ}
  [NRing B] [NRing R] [HasConst B] {c : Const F →ᵣ B} {d : Const F →ᵣ R} {V : Vars c d Unit} {y : Pt B} {p q : Pt R} {a b z : Point c}

scoped instance hasConst_int : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩

@[simp] theorem greenAt_ground {e : Const F →ᵣ 𝒪 E} (x z : Point e) : Δ.greenAt x z (.ground E) = Δ.green x z := rfl
@[simp] theorem greenFunctionAt_ground {e : Const F →ᵣ 𝒪 E} (x z : Point e) (P) : Δ.GAt P x z (.ground E) = Δ.G P x z := rfl
@[simp] theorem depthAt_ground {e : Const F →ᵣ 𝒪 E} (x : Point e) : x.depthAt (.ground E) = x.depth := x.depthAt_pt _

def ray (s : ℝ) := Classical.epsilon (h := ⟨(Vars.tensor _).point (.ground F) (.id F)⟩) (Generic Δ (.tensor _) (.ground F) (.id F) s)

theorem generic_ray (p : 0 < s) : Generic Δ (.tensor _) (.ground F) (.id F) s (ray Δ s) :=
  Classical.epsilon_spec (exists_generic Δ _ (by simp [Point.depth]) p)

def nu (s : ℝ) : Dual (inertia D) := gd Δ (.tensor _) (ray Δ s) (.id F)

def kappa : C(inertia D, ℝ) → ℝ := ev (Δ.green (.id F) (.id F))

theorem comap_eq_ground (t : a.depthAt y = 1) : y.comap a.hom = .ground F := by
  rw [Pt.comap_eq, Pt.ground, NHom.pt_eq_iff_depth, NHom.depth_id]; exact t

theorem greenAt_self (t : a.depthAt y = 1) : Δ.greenAt a a y = Δ.green (.id F) (.id F) := by
  rw [← greenAt_ground, ← comap_eq_ground t]; exact (greenAt_comap Δ y).symm

theorem functional_greenAt_comp_inv (a b : Point c) (y) : du (Δ.greenAt a b y) ∘L iv = du (Δ.greenAt b a y) := by simp only [Δ.greenAt_eq, functional_green_comp_inv]
theorem greenFunctionAt_comm (a b : Point c) (y) : Δ.GAt (unit D) a b y = Δ.GAt (unit D) b a y := by simp only [Δ.greenAt_eq_green_map, G_unit]; apply Δ.overlap_comm

theorem depthAt_eq_one (t : b.depthAt y = 1) (e : 1 < Δ.GAt (unit D) a b y) : a.depthAt y = 1 :=
  (depth_eq Δ (t.trans_lt (by rwa [Δ.greenAt_eq_green_map, G_unit] at e))).trans t

variable {Δ} [y.IsAnchored]

theorem Generic.eq_nu (h : Generic Δ V y a s p) (t : a.depthAt y = 1) : ∃ σ, gd Δ V p a = nu Δ s ∘L lt σ := by
  obtain ⟨σ, e⟩ := (generic_ray Δ h.pos).unique
    (h.comap (φ := (Vars.tensor _).lift (V.alg.comp a.hom) V.var) (comap_eq_ground t) (Vars.lift_alg _ _ _ _) (Vars.lift_var _ _ _ _ _) (by simp))
  refine ⟨σ, ?_⟩
  rw [nu, ← greenDistribution_move, e]; exact congrArg du (greenAt_comap Δ p (Vars.lift_var _ _ _ _ _) (Vars.lift_alg _ _ _ _)).symm

variable (Δ)

theorem balanced_nu (p : 0 < s) : Balanced (nu Δ s) := fun τ => by
  obtain ⟨σ, e⟩ := ((generic_ray Δ p).centre (b := S.move ↑τ⁻¹ (.id F)) (by simp [overlap_self, Point.depth])).eq_nu (by simp; simp [Point.depth])
  rw [gd, Δ.greenAt_eq, Vars.extendedPoint_move, S.map_move, functional_green_move_right, ← Δ.greenAt_eq, inv_inv] at e
  exact ⟨σ, fun φ => congr($e φ)⟩

theorem below_nu (t : b.depthAt y = 1) (e : Δ.GAt (unit D) a b y = .ofReal s) (ps : 0 < s) : Below (du (Δ.greenAt a b y)) (nu Δ s) := by
  obtain ⟨p, h⟩ := exists_generic Δ (.tensor c) (y := y) (a := a) (fun z => by simp [Δ.greenAt_eq_green_map, overlap_of_depth Δ (.inl z), ps.not_ge] at e) ps
  obtain ⟨σ, k⟩ := (h.centre e.ge).eq_nu t
  rw [greenFunctionAt_comm] at e
  exact .trans (below_iff.2 fun φ => by simpa [top₂, top, k] using h.top₂_le e ⟨ps, le_rfl⟩ e ⟨ps, le_rfl⟩ φ 0) (lt_below _ σ)

structure Far (y : Pt B) (r : ℝ) (z a : Point c) : Prop where
  one : 1 < r
  depth : a.depthAt y = 1
  overlap : Δ.GAt (unit D) z a y = .ofReal r
  eq : ∃ σ, du (Δ.greenAt z a y) = nu Δ r ∘L lt σ

variable {Δ}

namespace Far
variable (h : Far Δ y r z a)
include h

theorem exists_sheet (V : Vars c d Unit) (l : r < s) : ∃ p, Generic Δ V y a s p ∧ gd Δ V p z = du (Δ.greenAt a z y) := by
  have pr := one_pos.trans h.one
  obtain ⟨p, g⟩ := exists_generic Δ V (h.depth.trans_ne one_ne_zero) (pr.trans l)
  obtain ⟨τ, e⟩ := h.eq
  have := V.hasConst; have := V.isAnchored g.mem
  refine (Below.antisymm_inversion (μ := gd Δ V p z) (ν := du (Δ.greenAt a z y)) ?_ (below_iff.2 fun φ => ?_) ?_).elim fun σ e => ⟨_, g.move σ, by rwa [greenDistribution_move]⟩
  · rw [gd, functional_greenAt_comp_inv, functional_greenAt_comp_inv, e]
    exact (below_nu Δ (depthAt_eq_one Δ ((depthAt_of_mem_space g.mem).trans h.depth) ((ENNReal.one_lt_ofReal.2 (h.one.trans l)).trans_eq g.overlap_self.symm))
      ((greenFunctionAt_comm ..).trans (g.overlap_far h.overlap pr l.le)) pr).trans (below_lt _ _)
  · simpa [top₂, top] using g.top₂_le h.overlap ⟨pr, l.le⟩ h.overlap ⟨pr, l.le⟩ φ 0
  · rw [functional_greenAt_comp_inv, e]; exact (balanced_nu Δ pr).lt τ

theorem mem_stab (e : du (Δ.greenAt a z y) ∘L lt σ = du (Δ.greenAt a z y)) : σ ∈ stab (nu Δ r) := by
  obtain ⟨τ, k⟩ := h.eq
  rw [← stab_lt (σ := τ), ← k, ← functional_greenAt_comp_inv, ← inv_mem_iff]
  exact fun φ => by simpa using congr($e (iv φ))

theorem lt_eq (i : Inv (stab (nu Δ r)) φ) (σ) (e : du (Δ.greenAt a z y) ∘L lt σ = du (Δ.greenAt a z y)) : lt σ φ = φ :=
  have := (balanced_nu Δ (one_pos.trans h.one)).normal; i.lt_eq (h.mem_stab e)

theorem agrees_ray (l : r < s) (g : Generic Δ V y a s p) (e : gd Δ V p z = du (Δ.greenAt a z y)) : Agrees (kappa Δ) (stab (nu Δ r)) (gd Δ V p a) := by
  have pr := one_pos.trans h.one
  have : Nonempty (Pt R) := ⟨p⟩
  have this (t) (k : r < t) : ∃ q, Generic Δ V y a t q ∧ gd Δ V q z = du (Δ.greenAt a z y) ∧ (t = s → q = p) := by
    by_cases n : t = s
    exacts [⟨p, n ▸ g, e, fun _ => rfl⟩, by simpa [n] using h.exists_sheet V k]
  choose! P g e k using this
  obtain ⟨U, τ, u, t⟩ := exists_tendsto h.depth g
  have g' (t k) := (g t k).move τ
  have i : du (Δ.greenAt a z y) ∘L lt τ = du (Δ.greenAt a z y) := by
    ext φ
    have f := (greenFunctionAt_comm Δ a z y).trans h.overlap
    have d := (depthAt_eq_one Δ h.depth (by simpa [h.overlap] using h.one : 1 < Δ.GAt _ z a y)).trans_ne one_ne_zero
    rw [measureFunctional_apply (φ := φ), ← greenFunctionAt_unit, f, ite_eq_right ENNReal.ofReal_ne_top]
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' (u ((eventually_gt_atTop r).mono fun s l => by simp [greenDistribution_move, e s l]))) (tendsto_greenDistribution u g' t d fun σ _ e => ?_)
    rw [Δ.greenAt_eq_green_map, show a.map _ = _ from e] at f
    simp [overlap_self Δ d] at f
  have v (φ) (i : Inv (stab (nu Δ r)) φ) : ConvexOn ℝ (Ioi r) fun s => gd Δ V (P s) a φ := ⟨convex_Ioi r, fun s m t n α β pα pβ one =>
    le_on_sheet pα pβ one (h.lt_eq i) fun ψ => by
      simpa only [e s m, e t n, e _ (convex_Ioi r m n pα pβ one)] using! (convexOn_top₂ pr.le g (.inr ⟨pr, h.overlap⟩) φ ψ).2 m n pα pβ one⟩
  have key (φ κ) (i : Inv (stab (nu Δ r)) φ) (t : Tendsto (fun s => gd Δ V (P s) a φ) U (𝓝 κ)) : κ ≤ gd Δ V p a φ :=
    le_of_tendsto t (u ((eventually_ge_atTop s).mono fun _ o => k s l rfl ▸
      antitoneOn_of_convexOn (v φ i) ((t.eventually_le_const (lt_add_one κ)).frequently.filter_mono u) l (l.trans_le o) o))
  intro φ j n
  have t := tendsto_greenDistribution u g' t (h.depth.trans_ne one_ne_zero) (φ := φ) fun σ m e => notMem_tsupport_iff_eventuallyEq.2 n <| by
    convert m; exact Subtype.ext (S.move_injective (h.depth.trans_ne ENNReal.one_ne_top) (by simpa using! e))
  simp only [greenDistribution_move, ContinuousLinearMap.comp_apply, h.lt_eq j τ i, greenAt_self Δ h.depth] at t
  exact le_antisymm (by simpa using key (-φ) (-kappa Δ φ) (fun τ m => by simp [j τ m]) (by simpa using! t.neg)) (key φ _ j t)

theorem agrees (k : Far Δ y r z b) (l : r < s) (e : Δ.GAt (unit D) a b y = .ofReal s) :
    ∃ γ, du (Δ.greenAt a z y) ∘L lt γ = du (Δ.greenAt b z y) ∧ Agrees (kappa Δ) (stab (nu Δ r)) (du (Δ.greenAt a b y) ∘L lt γ) := by
  have pr := one_pos.trans h.one
  obtain ⟨p, g, f⟩ := h.exists_sheet (.tensor c) l
  obtain ⟨q, g', f'⟩ := k.exists_sheet (.tensor c) l
  obtain ⟨γ, rfl⟩ := (g.centre e.ge).unique g'
  have key (φ) (i : Inv (stab (nu Δ r)) φ) : du (Δ.greenAt a b y) φ ≤ gd Δ (.tensor c) p b φ := by
    simpa using le_on_sheet (μ := du (Δ.greenAt a b y)) (a := gd Δ (.tensor c) p b) (b := 0) zero_le_one le_rfl (add_zero 1) (h.lt_eq i) fun ψ => by
      simpa [f] using g.top₂_le ((greenFunctionAt_comm ..).trans e) ⟨pr.trans l, le_rfl⟩ h.overlap ⟨pr, l.le⟩ φ ψ
  refine ⟨γ, by rw [← f, ← f', greenDistribution_move], fun φ i n => ?_⟩
  rw [← k.agrees_ray l g' f' φ i n, greenDistribution_move]
  exact (key _ (i.lt γ)).antisymm (by simpa using key (-lt γ φ) fun τ m => by rw [map_neg, i.lt γ τ m])

end Far

theorem Generic.far (h : Generic Δ V y a r p) (one : 1 < r) (t : b.depthAt y = 1) (l : .ofReal r ≤ Δ.GAt (unit D) a b y) : Far Δ p r (V.var ()) (V.old b) :=
  ⟨one, (depthAt_of_mem_space h.mem).trans t, (h.centre l).overlap_self, (h.centre l).eq_nu t⟩

variable (Δ)

theorem exists_agrees (t : b.depthAt y = 1) (e : Δ.GAt (unit D) a b y = .ofReal s) (one : 1 < r) (l : r < s) :
    ∃ γ, Agrees (kappa Δ) (stab (nu Δ r)) (du (Δ.greenAt a b y) ∘L lt γ) := by
  have t' := depthAt_eq_one Δ t ((ENNReal.one_lt_ofReal.2 (one.trans l)).trans_eq e.symm)
  obtain ⟨p, h⟩ := exists_generic Δ (.tensor c) (t'.trans_ne one_ne_zero) (one_pos.trans one)
  have := Vars.isAnchored _ h.mem
  obtain ⟨γ, -, k⟩ := (h.far one t' (by simp [Δ.greenAt_eq_green_map, overlap_self Δ h.depth])).agrees (h.far one t (by rw [e]; gcongr)) l ((GAt_extendedPoint Δ h.mem).trans e)
  exact ⟨γ, by rwa [greenAt_extendedPoint Δ h.mem] at k⟩

def rays : Rays (inertia D) where
  ν := nu Δ
  κ := kappa Δ
  le _ p := top_measureFunctional_le ((greenFunctionAt_unit Δ).symm.trans (generic_ray Δ p).overlap_self) p.le
  one p := measureFunctional_one ((greenFunctionAt_unit Δ).symm.trans (generic_ray Δ p).overlap_self) p.le
  convex φ := by simpa [top₂, top, nu] using convexOn_top₂ le_rfl (fun _ => generic_ray Δ) (.inl rfl) φ 0
  balanced := balanced_nu Δ
  central σ φ := by
    rw [kappa, ← ev_move_right, ← ev_move_left, ← greenAt_ground, greenAt_self Δ (by simp; simp [Point.depth])]
  agrees one l :=
    have h := generic_ray Δ (one_pos.trans (one.trans l)); have := Vars.isAnchored _ h.mem
    exists_agrees Δ ((depthAt_of_mem_space h.mem).trans (by simp [Point.depth])) h.overlap_self one l

@[simp] theorem rays_ν : (rays Δ).ν = nu Δ := rfl
@[simp] theorem rays_κ : (rays Δ).κ = kappa Δ := rfl

theorem exists_centred (t : b.depthAt y = 1) (e : Δ.GAt (unit D) a b y = .ofReal s) (one : 1 < s) : ∃ γ, (rays Δ).Centred (du (Δ.greenAt a b y) ∘L lt γ) s :=
  (rays Δ).exists_centred one (below_nu Δ t e (one_pos.trans one)) (measureFunctional_one ((greenFunctionAt_unit Δ).symm.trans e) (by linarith)) fun _ => exists_agrees Δ t e

structure Links (y : Pt B) (r : ℝ) (a b : Point c) (γ : inertia D) : Prop where
  gt : .ofReal r < Δ.GAt (unit D) a b y
  or : (S.move γ a).EqAt b y ∨ ∃ s, Δ.GAt (unit D) a b y = .ofReal s ∧ (rays Δ).Centred (du (Δ.greenAt a b y) ∘L lt γ) s

theorem links_mul {γ γ' γ''} (one : 1 < r) (t : b.depthAt y = 1) (h : Links Δ y r a b γ) (h' : Links Δ y r b z γ') (h'' : Links Δ y r a z γ'') :
    γ''⁻¹ * γ' * γ ∈ (rays Δ).L r := by
  have pr := one_pos.trans one
  let V := Vars.tensor c
  obtain ⟨p, g⟩ := exists_generic Δ V (t.trans_ne one_ne_zero) pr
  have := Vars.isAnchored _ g.mem
  have f {a} (l : .ofReal r ≤ Δ.GAt (unit D) b a y) := g.far one (depthAt_eq_one Δ t (lt_of_lt_of_le (by simpa) (l.trans_eq (greenFunctionAt_comm ..)))) l
  have fa := f (a := a) (h.gt.le.trans_eq (greenFunctionAt_comm ..))
  have fb := f (a := b) (by simp [Δ.greenAt_eq_green_map, overlap_self Δ g.depth])
  have fz := f (a := z) h'.gt.le
  have k {a b γ} (fa : Far Δ p r (V.var ()) (V.old a)) (fb : Far Δ p r (V.var ()) (V.old b)) (h : Links Δ y r a b γ) :
      ∃ σ, du (Δ.greenAt (V.old a) (V.var ()) p) ∘L lt σ = du (Δ.greenAt (V.old b) (V.var ()) p) ∧ (σ : inertia D ⧸ (rays Δ).L r) = γ := by
    obtain ⟨l, e | ⟨s, d, h⟩⟩ := h
    · rw [← (V.mem_space.1 g.mem).1, Point.eqAt_comap] at e
      exact ⟨γ, by rw [Δ.greenAt_eq, Δ.greenAt_eq, ← functional_green_move_left]; congr 2, rfl⟩
    rw [d, ENNReal.ofReal_lt_ofReal_iff_of_nonneg pr.le] at l
    obtain ⟨σ, e, k⟩ := fa.agrees fb l ((GAt_extendedPoint Δ g.mem).trans d)
    refine ⟨σ, e, QuotientGroup.eq_iff_div_mem.2 (div_eq_mul_inv σ γ ▸ h.mem one l ?_)⟩
    simpa [Agrees, greenAt_extendedPoint Δ g.mem, Rays.L_eq _ pr] using k
  obtain ⟨σ, e, i⟩ := k fa fb h
  obtain ⟨σ', e', i'⟩ := k fb fz h'
  obtain ⟨σ'', e'', i''⟩ := k fa fz h''
  have : σ''⁻¹ * σ' * σ ∈ (rays Δ).L r := (rays Δ).mem_L.2 fun _ => fa.mem_stab <| by
    ext φ; rw [← e, ← e''] at e'; simpa using congr($e' (lt σ''⁻¹ φ))
  rw [← QuotientGroup.eq_one_iff] at this ⊢
  simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, i, i', i''] using this

theorem tendsto_kappa (γ : ℝ → inertia D) : ∃ (U : Ultrafilter ℝ) (τ : inertia D), ↑U ≤ (atTop : Filter ℝ) ∧
    ∀ φ : C(inertia D, ℝ), 1 ∉ tsupport φ → Tendsto (fun s => nu Δ s (lt (γ s) (lt τ φ))) U (𝓝 (kappa Δ φ)) := by
  have g (s) (p : 0 < s) := (generic_ray Δ p).move (γ s)
  have d : (Point.id F).depthAt (.ground F) = 1 := by simp [Point.depth]
  obtain ⟨U, τ, u, t⟩ := exists_tendsto d g
  refine ⟨U, τ, u, fun φ n => ?_⟩
  simpa only [greenDistribution_move] using! tendsto_greenDistribution u (fun s p => (g s p).move τ) t (d.trans_ne one_ne_zero) (φ := φ) fun σ m e => n <| by
    convert m; exact Subtype.ext (S.move_injective (d.trans_ne ENNReal.one_ne_top) (by simpa using! e))

end QuaternionForms.Ram
