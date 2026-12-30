import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.GenericRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SolutionSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RealLengths

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix
open Submodule (span)
open Fintype (card)

variable {K F Ω α β γ ι : Type} [OpField K] [OpField F] [OpField Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] {u v w : ℝ × ℝ} {ε : ℝ}

theorem area_of (p : 0 ≤ v) : area v = v.1 * v.2 := by rw [area, max_eq_left (b := (0 : ℝ)) p.1, max_eq_left (b := (0 : ℝ)) p.2]

theorem one_le_area (l : 1 ≤ v) : 1 ≤ area v := area_of (zero_le_one.trans l) ▸ one_le_mul_of_one_le_of_one_le l.1 l.2

theorem tendsto_ratio (u) : Tendsto (fun v => area (v - u) / area v) atTop (𝓝 1) := by
  have t (r : ℝ) := ((tendsto_const_nhds (x := r)).div_atTop tendsto_id).const_sub 1
  replace t := ((t u.1).comp tendsto_fst).mul ((t u.2).comp tendsto_snd)
  rw [sub_zero, _root_.mul_one, prod_atTop_atTop_eq] at t
  refine t.congr' (((eventually_ge_atTop u).and (eventually_ge_atTop 1)).mono fun v ⟨l, p⟩ => ?_)
  have := one_pos.trans_le p.1; have := one_pos.trans_le p.2
  dsimp; rw [area_of (sub_nonneg.2 l), area_of (zero_le_one.trans p)]; field_simp; rfl

structure Plane [Consts K F] (S : Exchange K F) (φ : F →ₒ Ω) (R : Set Site) where
  wide : ℝ × ℝ → AddSubgroup (Up Ω)
  mono : Monotone wide
  mul {u v : ℝ × ℝ} {y z : Up Ω} : y ∈ wide u → z ∈ wide v → y * z ∈ wide (u + v)
  poly {u : ℝ × ℝ} {z : Up F} : 0 ≤ u → S.IsPoly u z → up φ z ∈ wide u
  sample {u : ℝ × ℝ} {z : Up F} : 0 ≤ u → S.IsSample u z → up φ z ∈ wide u
  E : Type
  [field : OpField E]
  j : F →ₒ E
  ψ : E →ₒ Ω
  comp (x : F) : ψ (j x) = φ x
  Γ : ℝ × ℝ → Type
  [group : ∀ v, AddCommGroup (Γ v)]
  [module : ∀ v, Module (Up K)ᵐᵒᵖ (Γ v)]
  [finite : ∀ v, Module.Finite (Up K)ᵐᵒᵖ (Γ v)]
  act (v w : ℝ × ℝ) : Up Ω → Γ v →ₗ[(Up K)ᵐᵒᵖ] Γ w
  act_act {u v w : ℝ × ℝ} {y z : Up Ω} : y ∈ wide (v - u) → z ∈ wide (w - v) → ∀ x, act v w z (act u v y x) = act u w (z * y) x
  act_zero (v w : ℝ × ℝ) (x : Γ v) : act v w 0 x = 0
  even {α β : Type} [Fintype α] [Fintype β] {y : Matrix α β (Up Ω)} {v w : ℝ × ℝ} : 0 ≤ v → v ≤ w → (∀ a b, y a b ∈ wide (w - v)) →
    len (blocks (act v w <| y · ·)) ∈ Set.Icc (Mx.rk y * area v) (Mx.rk y * area w)
  κ (v : ℝ × ℝ) : Γ v →ₗ[(Up K)ᵐᵒᵖ] AmbientSpace K F
  injective {v : ℝ × ℝ} : 0 ≤ v → Function.Injective (κ v)
  range {v : ℝ × ℝ} : 0 ≤ v → (κ v).range = S.upTo v
  act_one {v w : ℝ × ℝ} : 0 ≤ v → v ≤ w → ∀ x, κ w (act v w 1 x) = κ v x
  dense {v : ℝ × ℝ} : 0 ≤ v → Rk ⊤ (span (Up K)ᵐᵒᵖ {y : Γ v | ∃ g x, S.IsPoly 1 g ∧ Lies R g ∧ x ∈ S.O v ∧
    ∀ ⦃w z⦄, v ≤ w → S.IsPoly (w - v) z → κ w (act v w (up φ z) y) = g • S.Θ (z • x)}) = 0

attribute [instance] Plane.field Plane.group Plane.module Plane.finite

namespace Plane
variable [Consts K F] {S : Exchange K F} {φ : F →ₒ Ω} {R : Set Site} (W : Plane S φ R) {y : Matrix α β (Up W.E)}

abbrev lift (x : Matrix α β (Up F)) : Matrix α β (Up W.E) := x.map (up W.j)

theorem up_comp : ∀ z, up W.ψ (up W.j z) = up φ z := mk₃_surjective.forall.2 fun _ => by simp only [up_mk, W.comp]

theorem one_mem (p : 0 ≤ u) : 1 ∈ W.wide u := map_one (up φ) ▸ W.poly p (Pads.IsPoly.one.mono p)

def ring : Subring (Up W.E) where
  carrier := {z | ∀ᶠ u in atTop, up W.ψ z ∈ W.wide u}
  zero_mem' := .of_forall (by simp)
  one_mem' := (eventually_ge_atTop 0).mono fun _ p => (map_one (up W.ψ)).symm ▸ W.one_mem p
  neg_mem' h := Eventually.mono h (by simp)
  add_mem' h k := (Eventually.and h k).mono fun _ m => map_add (up W.ψ) _ _ ▸ add_mem m.1 m.2
  mul_mem' h k := let ⟨_, a, b⟩ := (Eventually.and h k).exists; (eventually_ge_atTop _).mono fun _ l => map_mul (up W.ψ) _ _ ▸ W.mono l (W.mul a b)

def block (y : Matrix α β (Up W.E)) (u v : ℝ × ℝ) := blocks fun a b => W.act (v - u) v (up W.ψ (y a b))

omit [Fintype α] in
theorem block_apply (y : Matrix α β (Up W.E)) (x a) : W.block y u v x a = ∑ b, W.act (v - u) v (up W.ψ (y a b)) (x b) := blocks_apply _ x a

theorem Rk_top (p : 0 ≤ v) : (Rk (⊤ : Submodule (Up K)ᵐᵒᵖ (α → W.Γ v)) ⊥).toReal = card α * area v := by
  rw [Rk_power, ← Rk.map_eq (W.injective p), Submodule.map_top, W.range p, Submodule.map_bot, S.Rk_upTo]; simp [show 0 ≤ area v by unfold area; positivity]

theorem tendsto_block (p : 0 ≤ u) (h : ∀ a b, up W.ψ (y a b) ∈ W.wide u) : Tendsto (fun v => len (W.block y u v) / area v) atTop (𝓝 (Mx.rk y)) := by
  have k := ((eventually_ge_atTop u).and (eventually_ge_atTop 1)).mono fun v l => And.intro (one_pos.trans_le (one_le_area l.2))
    (W.even (y := y.map (up W.ψ)) (sub_nonneg.2 l.1) (sub_le_self v p) (by rwa [sub_sub_cancel]))
  rw [rk_hom] at k
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [_root_.mul_one, mul_div_assoc] using (tendsto_ratio u).const_mul (Mx.rk y)) tendsto_const_nhds
    (k.mono fun _ k => div_le_div_of_nonneg_right k.2.1 k.1.le) (k.mono fun _ k => (div_le_iff₀ k.1).2 k.2.2)

variable {N : ℝ × ℝ → Type} [∀ v, AddCommGroup (N v)] [∀ v, Module (Up K)ᵐᵒᵖ (N v)]

structure Presents (G : Matrix γ α (Up W.E)) (Ψ : ∀ v, (α → W.Γ v) →ₗ[(Up K)ᵐᵒᵖ] N v) : Prop where
  large {v : ℝ × ℝ} : 0 ≤ v → Mx.rk G * area v ≤ len (Ψ v)
  kills {ε : ℝ} : 0 < ε → ∃ z : Matrix α α (Up W.E), G * z = 0 ∧ card α ≤ Mx.rk G + ε + Mx.rk z ∧
    ∀ᶠ u in atTop, (∀ a b, up W.ψ (z a b) ∈ W.wide u) ∧ ∀ v ≥ u, ∀ x, Ψ v (W.block z u v x) = 0

variable {W} {G : Matrix γ α (Up W.E)} {Ψ : ∀ v, (α → W.Γ v) →ₗ[(Up K)ᵐᵒᵖ] N v}

theorem Presents.eventually (h : W.Presents G Ψ) (m : ∀ a b, y a b ∈ W.ring) (p : 0 < ε) :
    ∀ᶠ u in atTop, ∀ᶠ v in atTop, |len (Ψ v ∘ₗ W.block y u v) - Mx.rk (G * y) * area v| ≤ ε * area v := by
  obtain ⟨z, null, rank, k⟩ := h.kills (half_pos p)
  filter_upwards [k, eventually_all.2 fun a => eventually_all.2 (m a), eventually_ge_atTop 0] with u ⟨wide, kills⟩ m pos
  obtain ⟨a, b⟩ := rk_cols y null
  have s := W.tendsto_block (y := fromCols y z) pos fun a => Sum.rec (m a) (wide a)
  filter_upwards [eventually_ge_atTop u, eventually_ge_atTop 1, s.eventually_const_le (sub_lt_self _ (half_pos p)),
    (s.sub (W.tendsto_block pos wide)).eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with v big one lower upper
  replace one := one_pos.trans_le (one_le_area one)
  have val : (W.block (fromCols y z) u v).range = (W.block y u v).range ⊔ (W.block z u v).range := range_blocks _
  have ker : (W.block z u v).range ≤ (Ψ v).ker := by rintro _ ⟨x, rfl⟩; exact kills v big x
  have k := len_map (Ψ v) (le_sup_right.trans val.ge) ker
  rw [show (W.block (fromCols y z) u v).range.map (Ψ v) = (Ψ v ∘ₗ W.block y u v).range by
    rw [val, Submodule.map_sup, LinearMap.le_ker_iff_map.1 ker, sup_bot_eq, LinearMap.range_comp], ← len, ← len, ← len, W.Rk_top (pos.trans big)] at k
  rw [← sub_div, div_le_iff₀ one] at upper; rw [le_div_iff₀ one] at lower; rw [abs_le]
  constructor <;> linarith only [k.1, k.2, h.large (pos.trans big), lower, upper, mul_le_mul_of_nonneg_right a one.le, mul_le_mul_of_nonneg_right b one.le,
    mul_le_mul_of_nonneg_right rank one.le]

theorem Presents.pi [DecidableEq ι] {β : ι → Type} [∀ i, Fintype (β i)] {N : ι → ℝ × ℝ → Type} [∀ i v, AddCommGroup (N i v)] [∀ i v, Module (Up K)ᵐᵒᵖ (N i v)]
    {G : ∀ i, Matrix (β i) α (Up W.E)} {Ψ : ∀ i v, (α → W.Γ v) →ₗ[(Up K)ᵐᵒᵖ] N i v} (h : ∀ i, W.Presents (G i) (Ψ i)) :
    W.Presents (blockDiagonal' G) fun v => .piMap (Ψ · v) ∘ₗ (LinearEquiv.piCurry _ fun (_ : ι) (_ : α) => W.Γ v).toLinearMap := by
  refine ⟨fun p => ?_, fun {ε} p => ?_⟩
  · rw [len, LinearEquiv.range_comp, ← len, len_piMap, rk_blocks, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => (h i).large p
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt p (card ι)
  choose z null rank k using fun i => (h i).kills pos
  refine ⟨blockDiagonal' z, by rw [← blockDiagonal'_mul, funext null]; exact blockDiagonal'_zero, ?_, (eventually_all.2 k).mono fun u k => ⟨fun a b => ?_, fun v l x => funext fun i => ?_⟩⟩
  · have := Finset.sum_le_sum (s := .univ) fun i _ => rank i
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    simp only [rk_blocks, Fintype.card_sigma, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.cast_mul]; linarith
  · rw [blockDiagonal'_apply]; split; exacts [(k _).1 .., by simp]
  refine .trans (congrArg (Ψ i v) (funext fun a => (W.block_apply (blockDiagonal' z) x ⟨i, a⟩).trans (.trans ?_ (W.block_apply (z i) (x ⟨i, ·⟩) a).symm))) ((k i).2 v l (x ⟨i, ·⟩))
  rw [Fintype.sum_sigma, Fintype.sum_eq_single i fun j n => Finset.sum_eq_zero fun b _ => by rw [blockDiagonal'_apply_ne _ _ _ n.symm, map_zero, W.act_zero]]
  simp only [blockDiagonal'_apply_eq]

end Plane

variable {P : Type} [Divisors P] {d k : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M}

namespace NearSectionPair
open Free (act)

theorem IsEven.planar (h : T.IsEven L) {y : Matrix α β Y.flat.Fn} (p : 0 ≤ v) (l : v ≤ w) (k : ∀ a b, y a b ∈ Y.wideSec (T.deg (w - v))) :
    len (Yoneda.blocks (act L (T.deg v) (T.deg w) <| y · ·)) ∈ Set.Icc (Mx.rk y * area v) (Mx.rk y * area w) := by
  let _ := Classical.decEq (Option (α ⊕ β))
  obtain ⟨x, A, B, C, D, e, f⟩ := exists_single Y.flat.C y
  have const (a : Deg H) (c : Y.flat.C) : emb _ Y.flat.Fn c ∈ Y.wideSec ↑(a - a) := by simpa using T.emb_mem c
  obtain ⟨mem, le⟩ := len_const L C D (map_sub T.deg w v ▸ k) f const
  have zero (x) : act L (T.deg v) (T.deg w) 0 x = 0 := by simpa using act_sum L (α := Empty) (b := T.deg w) (s := 0) nofun x
  rw [← le.antisymm (len_const L A B mem e const).2, show Yoneda.blocks _ = .piMap fun _ => act L (T.deg v) (T.deg w) x from LinearMap.ext fun v => funext fun i => by
      rw [blocks_apply, Fintype.sum_eq_single i fun j n => by rw [diagonal_apply_ne' _ n, zero], diagonal_apply_eq]; rfl, len_piMap,
    le_antisymm ((congrArg Mx.rk e).ge.trans ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))) ((congrArg Mx.rk f).ge.trans ((Mx.rk_mul_le_left ..).trans (Mx.rk_mul_le_right ..))),
    Mx.rk_diagonal, Finset.sum_mul, Finset.sum_mul]
  specialize h p (sub_nonneg.2 l) ((map_sub T.deg w v).symm ▸ mem none none)
  rw [diagonal_apply_eq, add_sub_cancel] at h
  exact ⟨Finset.sum_le_sum fun _ _ => h.1, Finset.sum_le_sum fun _ _ => h.2⟩

def Trivial.plane [Serves Y.C F] (R : T.Trivial L) (h : T.IsEven L) : Plane S T.ι T.reserved where
  wide u := Y.wideSec (T.deg u)
  mono _ _ l := wideSec_mono (T.mono l)
  mul p q := by rw [map_add]; exact Y.wide.mul p q
  poly := T.poly_mem
  sample := T.sample_mem
  E := F
  j := .id F
  ψ := T.ι
  comp _ := rfl
  Γ v := PermutationTwist S.γ (L.mod.obj (T.deg v))
  act _ _ y := PermutationTwist.map (K := Up Y.C) _ (act L _ _ y)
  act_act p q := Free.act_act L (map_sub T.deg _ _ ▸ p) (map_sub T.deg _ _ ▸ q)
  act_zero v w x := by simpa using! act_sum L (α := Empty) (a := T.deg v) (b := T.deg w) (s := 0) nofun x
  even {α β} _ _ y v w p l k := Set.mem_of_eq_of_mem (congrArg ENNReal.toReal (Eq.trans (by
    refine Free.Rk_transport (.refl (Up Y.C)) (N := α → PermutationTwist S.γ (L.mod.obj (T.deg w))) (M := PermutationTwist S.γ (α → L.mod.obj (T.deg w))) (PermutationTwist.pi ..) (fun _ _ => rfl)
      (fun x => exists_congr fun v => Eq.congr_left ?_) fun _ => .rfl
    exact funext fun i => (blocks_apply ..).trans (blocks_apply (act L _ _ <| y · ·) v i).symm) (PermutationTwist.Rk_sub S.γ (Yoneda.blocks (act L _ _ <| y · ·)).range ⊥))) (h.planar p l k)
  κ := R.κ
  injective := R.injective
  range := R.range
  act_one p l x := ((R.jets_one (sub_nonneg.2 l)).2 p (add_sub_cancel ..) x).trans (one_smul ..)
  dense p := bot_unique <| le_trans (Rk.anti_right <| Submodule.span_mono <| by
    rintro _ ⟨s, x, k, rfl⟩
    exact ⟨R.g s, S.Θ x, (R.poly s).mono ⟨s.mem.2, s.mem.2⟩, R.lies s, S.Θ_mem (s.low k), fun w z l h =>
      R.act_val s (p.trans l) h (T.poly_mem (sub_nonneg.2 l) h) (by simp) k⟩) (R.dense p).le

end NearSectionPair

namespace Plane
open NearSectionPair
variable {φ : F →ₒ Ω} (W : Plane S φ T.reserved) (L)

theorem κ_mem (p : 0 ≤ v) (x) : W.κ v x ∈ S.O (v + 1) := S.mem_O.2 ⟨1, one_pos, by simpa [Prod.mk_one_one] using (W.range p).le ⟨x, rfl⟩⟩

theorem exists_Ψ (e : T.Letter M a) (v) : ∃ f : W.Γ v →ₗ[(Up Y.C)ᵐᵒᵖ] L.mod.obj (a + T.deg (v + 1)), 0 ≤ v → ∀ x, f x = e.π L _ (W.κ v x) := by
  by_cases p : 0 ≤ v
  swap; · exact ⟨0, (absurd · p)⟩
  have m := W.κ_mem p
  exact ⟨⟨⟨fun x => e.π L _ (W.κ v x), fun x y => (congrArg (e.π L _) (LinearMap.map_add ..)).trans ((congrArg _ (T.π_add L e.good (m x) (m y))).trans (LinearMap.map_add ..))⟩,
    fun c x => (congrArg (e.π L _) (LinearMap.map_smul ..)).trans ((congrArg _ (T.π_smul L e.good (m x) c.unop)).trans (LinearMap.map_smul ..))⟩, fun _ _ => rfl⟩

def Ψ (e : T.Letter M a) (v : ℝ × ℝ) := (W.exists_Ψ L e v).choose

theorem Ψ_apply (e : T.Letter M a) (p : 0 ≤ v) (x) : W.Ψ L e v x = e.π L _ (W.κ v x) := (W.exists_Ψ L e v).choose_spec p x

def sum (e : α → T.Letter M a) (v : ℝ × ℝ) : (α → W.Γ v) →ₗ[(Up Y.C)ᵐᵒᵖ] L.mod.obj (a + T.deg (v + 1)) := ∑ i, W.Ψ L (e i) v ∘ₗ .proj i

theorem sum_apply (e : α → T.Letter M a) (x) : W.sum L e v x = ∑ i, W.Ψ L (e i) v (x i) := LinearMap.sum_apply ..

variable {L} [Serves Y.C F]

theorem presents (c : T.Clears) {𝒪} (A : T.Frame L 𝒪 a k) (e : α → T.Letter M a) : W.Presents (W.lift (mx A.G e)) (W.sum L e) := by
  have le {v} : S.O v ≤ S.O (v + 1) := S.O_mono (by simp)
  refine ⟨fun {v} p => ?_, fun {ε} p => ?_⟩
  · refine (ENNReal.ofReal_le_iff_le_toReal (Rk_ne_top (Submodule.fg_range _) _)).1 ?_
    rw [← PermutationTwist.Rk_sub S.γ, rk_hom]
    refine (S.le_Rk_image ..).trans (le_trans (b := Rk ((S.cols α v).map ((T.letters L a).sum e (v + 1))) ⊥) ?_ (Rk.mono_left ?_))
    · rw [Rk.map_bot, Rk.map_bot, ← Rk.self_inf _ (Letters.sum ..).ker]
      exact Rk.anti_right fun x m => A.coords.obeys.eq_zero (T.isRow L a) (fun i _ => le (m.1 i trivial)) m.2
    rintro _ ⟨x, m, rfl⟩
    choose y k using fun i => (W.range p).ge (S.O_le _ (S.Θ_mem (m i trivial)))
    refine ⟨y, .symm (((T.letters L a).sum_apply e x).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (W.sum_apply L e y).symm))⟩
    rw [W.Ψ_apply L _ p, k]; exact (e i).val_ψ L (le (m i trivial))
  obtain ⟨N, large, pos⟩ := ((A.coords.large e (lt_add_of_pos_right _ p)).and (eventually_gt_atTop 0)).exists
  obtain ⟨z, -, kills, l⟩ := (T.isRow L a).relations e (N, N)
  obtain ⟨C, kill⟩ := (eventually_all.2 kills).exists
  rw [rk_hom]
  refine ⟨W.lift z, Matrix.map_mul.symm.trans ((congrArg W.lift (A.coords.obeys.mul kills)).trans (Matrix.map_zero _ (map_zero _))), (rk_hom (up W.j) z).symm ▸
    Letters.card_le l (by rw [area_diag pos.le]; positivity) (by linarith [Mx.rk_nonneg (mx A.G e)]) (by rwa [area_diag pos.le]), ?_⟩
  filter_upwards [eventually_ge_atTop ((C, C) + 1), eventually_ge_atTop 0] with u big u0
  have poly (i j) : S.IsPoly u (z i j) := ((kill j).1 i).mono (le_trans (by simp) big)
  refine ⟨fun _ _ => Set.mem_of_eq_of_mem (W.up_comp _) (W.poly u0 (poly _ _)), fun v l x => ?_⟩
  rw [sum_apply]; simp only [block, blocks_apply, map_sum, map_apply, up_comp]
  refine Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => (LinearMap.sum_apply _ (fun i => W.Ψ L (e i) v ∘ₗ W.act (v - u) v (up φ (z i j))) (x j)).symm.trans ?_)
  refine (QuaternionForms.saturated_bot (A := Y.flat.C) (M := L.mod.obj _)).comap _ (bot_unique ((Rk.anti_right (Submodule.span_le.2 ?_)).trans (W.dense (sub_nonneg.2 l)).le))
    (Submodule.mem_top (x := x j))
  rintro y ⟨g, x, unit, lies, m, k⟩
  have zero := (Letters.sum_apply ..).symm.trans ((kill j).2 ((C, C) + (v - u)) x (by rwa [add_sub_cancel_left]))
  refine (LinearMap.sum_apply ..).trans (.trans ?_ ((congrArg (Free.act L _ (a + T.deg (v + 1)) (up T.ι g)) zero).trans (LinearMap.map_zero _)))
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum ..).symm
  replace m := ((kill j).1 i).mem m
  rw [LinearMap.comp_apply, W.Ψ_apply L _ (u0.trans l), k (sub_le_self v u0) (by rw [sub_sub_cancel]; exact poly i j),
    c.π_act L (e i) zero_le_one unit lies (sub_nonneg.1 ((sub_nonneg.2 big).trans_eq (by abel))) (S.Θ_mem m)]
  exact congrArg _ ((e i).val_ψ L m).symm

end FormsAsCovers.Summit.Prime.Yoneda.Plane
