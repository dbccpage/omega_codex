import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ApproximateSections

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound Matrix
open Submodule (span)
open Fintype (card)

variable {K F Ω α β γ ι : Type} [OpField K] [OpField F] [OpField Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype ι] {D m n ε : ℝ}

section
variable {M N : Type} [AddCommGroup M] [Module Kᵐᵒᵖ M] [AddCommGroup N] [Module Kᵐᵒᵖ N]

def len (f : M →ₗ[Kᵐᵒᵖ] N) : ℝ := (Rk f.range ⊥).toReal

def blocks (f : α → β → M →ₗ[Kᵐᵒᵖ] N) : (β → M) →ₗ[Kᵐᵒᵖ] α → N := .pi fun a => ∑ b, f a b ∘ₗ .proj b

omit [Fintype α] in
theorem blocks_apply (f : α → β → M →ₗ[Kᵐᵒᵖ] N) (x a) : blocks f x a = ∑ b, f a b (x b) := LinearMap.sum_apply ..

theorem rk_cols {G : Matrix γ α K} (y : Matrix α β K) {z : Matrix α ι K} (null : G * z = 0) :
    Mx.rk G + Mx.rk (fromCols y z) ≤ card α + Mx.rk (G * y) ∧ Mx.rk (G * y) + Mx.rk z ≤ Mx.rk (fromCols y z) := by
  classical
  have a := Mx.rk_sylvester G (fromCols y z)
  have e : fromCols y z * fromBlocks (0 : Matrix β β K) 0 0 (1 : Matrix ι ι K) = fromCols (0 : Matrix α β K) z := by simp [fromCols_mul_fromBlocks]
  have b := rk_add_rk_le (y := G) (e ▸ by simp [null] : G * (fromCols y z * fromBlocks (0 : Matrix β β K) 0 0 (1 : Matrix ι ι K)) = 0)
  rw [show G * fromCols y z = G * y * fromCols (1 : Matrix β β K) (0 : Matrix β ι K) by simp [null]] at a
  rw [e, mul_fromCols] at b
  exact ⟨a.trans (add_le_add le_rfl (Mx.rk_mul_le_left ..)), (add_le_add (Mx.rk_submatrix_le (fromCols (G * y) (G * z)) id .inl) (Mx.rk_submatrix_le (fromCols (0 : Matrix α β K) z) id .inr)).trans b⟩

omit [Fintype α] in
theorem range_blocks (f : α → β ⊕ γ → M →ₗ[Kᵐᵒᵖ] N) : (blocks f).range = (blocks fun a b => f a (.inl b)).range ⊔ (blocks fun a b => f a (.inr b)).range :=
  le_antisymm (by rintro _ ⟨x, rfl⟩; exact Submodule.mem_sup.2 ⟨_, ⟨x ∘ .inl, rfl⟩, _, ⟨x ∘ .inr, rfl⟩, funext (by simp [blocks_apply])⟩)
    (sup_le (by rintro _ ⟨x, rfl⟩; exact ⟨Sum.elim x 0, funext (by simp [blocks_apply])⟩) (by rintro _ ⟨x, rfl⟩; exact ⟨Sum.elim 0 x, funext (by simp [blocks_apply])⟩))

theorem Rk_power : Rk (⊤ : Submodule Kᵐᵒᵖ (α → M)) ⊥ = card α * Rk (⊤ : Submodule Kᵐᵒᵖ M) ⊥ := by
  rw [← Submodule.pi_univ_bot, ← Submodule.pi_top .univ, Rk.pi]; simp

theorem len_map [Module.Finite Kᵐᵒᵖ M] (f : M →ₗ[Kᵐᵒᵖ] N) {X Z : Submodule Kᵐᵒᵖ M} (l : Z ≤ X) (k : Z ≤ f.ker) :
    (Rk (X.map f) ⊥).toReal + (Rk Z ⊥).toReal ≤ (Rk X ⊥).toReal ∧ len f + (Rk X ⊥).toReal ≤ (Rk (X.map f) ⊥).toReal + (Rk (⊤ : Submodule Kᵐᵒᵖ M) ⊥).toReal := by
  have fin (X : Submodule Kᵐᵒᵖ M) : Rk X ⊥ ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top ⊥) (Rk.mono_left le_top)
  have e (X) := (ENNReal.toReal_add (ne_top_of_le_ne_top (fin X) (le_self_add.trans (Rk.map_add_ker f X).le)) (fin _)).symm.trans (congrArg _ (Rk.map_add_ker f X))
  have mono {X Z : Submodule Kᵐᵒᵖ M} (l : Z ≤ X) := ENNReal.toReal_mono (fin X) (Rk.mono_left l)
  rw [len, ← Submodule.map_top]
  constructor <;> linarith [e X, e ⊤, mono (le_inf l k), mono (inf_le_inf_right f.ker (le_top (a := X)))]

theorem len_comp [Module.Finite Kᵐᵒᵖ M] {A : Type} [AddCommGroup A] [Module Kᵐᵒᵖ A] (f : M →ₗ[Kᵐᵒᵖ] N) (g : A →ₗ[Kᵐᵒᵖ] M) :
    len (f ∘ₗ g) ≤ len f ∧ len (f ∘ₗ g) ≤ len g ∧ len f + len g ≤ len (f ∘ₗ g) + (Rk (⊤ : Submodule Kᵐᵒᵖ M) ⊥).toReal := by
  refine ⟨ENNReal.toReal_mono (Rk_ne_top (Submodule.fg_range f) _) (Rk.mono_left (LinearMap.range_comp_le_range ..)), ?_⟩
  simpa [len, LinearMap.range_comp] using len_map f (X := g.range) bot_le bot_le

theorem len_piMap {M N : α → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module Kᵐᵒᵖ (M i)] [∀ i, Module.Finite Kᵐᵒᵖ (M i)] [∀ i, AddCommGroup (N i)] [∀ i, Module Kᵐᵒᵖ (N i)]
    (f : ∀ i, M i →ₗ[Kᵐᵒᵖ] N i) : len (.piMap f) = ∑ i, len (f i) := by
  rw [len, show (LinearMap.piMap f).range = .pi .univ (f · |>.range) from SetLike.ext' (Set.range_piMap (f ·)), ← Submodule.pi_univ_bot, Rk.pi]
  exact ENNReal.toReal_sum fun _ _ => Rk_ne_top (Submodule.fg_range _) _

end

structure Standard [Consts K F] (S : Exchange K F) (φ : F →ₒ Ω) (R : Set Site) where
  wide : ℝ → AddSubgroup (Up Ω)
  mono : Monotone wide
  poly {D : ℝ} {z : Up F} : 0 ≤ D → S.IsPoly (D, D) z → up φ z ∈ wide D
  Γ : ℝ → Type
  [group : ∀ n, AddCommGroup (Γ n)]
  [module : ∀ n, Module (Up K)ᵐᵒᵖ (Γ n)]
  [finite : ∀ n, Module.Finite (Up K)ᵐᵒᵖ (Γ n)]
  act (m n : ℝ) : Up Ω → Γ m →ₗ[(Up K)ᵐᵒᵖ] Γ n
  act_act {l m n : ℝ} {y z : Up Ω} : y ∈ wide (m - l) → z ∈ wide (n - m) → ∀ x, act m n z (act l m y x) = act l n (z * y) x
  act_add {m n : ℝ} {y z : Up Ω} : y ∈ wide (n - m) → z ∈ wide (n - m) → act m n (y + z) = act m n y + act m n z
  even {α β : Type} [Fintype α] [Fintype β] {y : Matrix α β (Up Ω)} {m n : ℝ} : 0 ≤ m → m ≤ n → (∀ a b, y a b ∈ wide (n - m)) →
    len (blocks (act m n <| y · ·)) ∈ Set.Icc (Mx.rk y * m ^ 2) (Mx.rk y * n ^ 2)
  κ (n : ℝ) : Γ n →ₗ[(Up K)ᵐᵒᵖ] AmbientSpace K F
  injective {n : ℝ} : 0 ≤ n → Function.Injective (κ n)
  range {n : ℝ} : 0 ≤ n → (κ n).range = S.upTo (n, n)
  act_one {m n : ℝ} : 0 ≤ m → m ≤ n → ∀ x, κ n (act m n 1 x) = κ m x
  dense {m : ℝ} : 0 ≤ m → Rk ⊤ (span (Up K)ᵐᵒᵖ {y : Γ m | ∃ g x, S.IsPoly 1 g ∧ Lies R g ∧ x ∈ S.O (m, m) ∧
    ∀ ⦃n z⦄, m ≤ n → S.IsPoly (n - m, n - m) z → κ n (act m n (up φ z) y) = g • S.Θ (z • x)}) = 0

attribute [instance] Standard.group Standard.module Standard.finite

theorem tendsto_shift (r D : ℝ) : Tendsto (fun n : ℝ => r * (n - D) ^ 2 / n ^ 2) atTop (𝓝 r) := by
  have t := ((((tendsto_const_nhds (x := D)).div_atTop tendsto_id).const_sub 1).pow 2).const_mul r
  rw [sub_zero, one_pow, _root_.mul_one] at t
  exact t.congr' ((eventually_gt_atTop 0).mono fun n p => by dsimp; field_simp)

namespace Standard
variable [Consts K F] {S : Exchange K F} {φ : F →ₒ Ω} {R : Set Site} (W : Standard S φ R) {y : Matrix α β (Up Ω)}

def block (y : Matrix α β (Up Ω)) (D n : ℝ) := blocks (W.act (n - D) n <| y · ·)

omit [Fintype α] in
theorem block_apply (y : Matrix α β (Up Ω)) (D n x a) : W.block y D n x a = ∑ b, W.act (n - D) n (y a b) (x b) := blocks_apply ..

theorem Rk_top (p : 0 ≤ n) : Rk (⊤ : Submodule (Up K)ᵐᵒᵖ (W.Γ n)) ⊥ = .ofReal (n ^ 2) := by
  rw [← Rk.map_eq (W.injective p), Submodule.map_top, W.range p, Submodule.map_bot, S.Rk_upTo, area_diag p]

theorem one_mem (p : 0 ≤ D) : 1 ∈ W.wide D := map_one (up φ) ▸ W.poly p (Pads.IsPoly.one.mono ⟨p, p⟩)

theorem tendsto_block (p : 0 ≤ D) (h : ∀ a b, y a b ∈ W.wide D) : Tendsto (fun n => len (W.block y D n) / n ^ 2) atTop (𝓝 (Mx.rk y)) := by
  have k := (eventually_gt_atTop D).mono fun n l => And.intro (pow_pos (p.trans_lt l) 2) (W.even (y := y) (sub_nonneg.2 l.le) (sub_le_self n p) (by rwa [sub_sub_cancel]))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_shift _ D) tendsto_const_nhds (k.mono fun _ k => div_le_div_of_nonneg_right k.2.1 k.1.le) (k.mono fun _ k => (div_le_iff₀ k.1).2 k.2.2)

variable {N : ℝ → Type} [∀ n, AddCommGroup (N n)] [∀ n, Module (Up K)ᵐᵒᵖ (N n)]

structure Presents (G : Matrix γ α (Up F)) (Ψ : ∀ n, (α → W.Γ n) →ₗ[(Up K)ᵐᵒᵖ] N n) : Prop where
  large {n : ℝ} : 0 ≤ n → Mx.rk G * n ^ 2 ≤ len (Ψ n)
  kills {ε : ℝ} : 0 < ε → ∃ z : Matrix α α (Up F), G * z = 0 ∧ card α ≤ Mx.rk G + ε + Mx.rk z ∧
    ∀ᶠ D : ℝ in atTop, (∀ a b, S.IsPoly (D, D) (z a b)) ∧ ∀ n ≥ D, ∀ x, Ψ n (W.block (z.map (up φ)) D n x) = 0

variable {W} {G : Matrix γ α (Up F)} {Ψ : ∀ n, (α → W.Γ n) →ₗ[(Up K)ᵐᵒᵖ] N n}

theorem Presents.eventually (h : W.Presents G Ψ) (m : ∀ a b, y a b ∈ W.wide D) (p : 0 < ε) :
    ∀ᶠ D in atTop, ∀ᶠ n in atTop, |len (Ψ n ∘ₗ W.block y D n) / n ^ 2 - Mx.rk (G.map (up φ) * y)| ≤ ε := by
  classical
  obtain ⟨z, null, rank, k⟩ := h.kills (half_pos p)
  filter_upwards [k, eventually_ge_atTop D, eventually_ge_atTop 0] with D ⟨poly, kills⟩ le pos
  have large := @h.large
  obtain ⟨a, b⟩ := rk_cols (G := G.map (up φ)) (z := z.map (up φ)) y (by rw [← Matrix.map_mul, null, Matrix.map_zero _ (map_zero (up φ))])
  rw [rk_hom] at a; rw [← rk_hom (up φ) z] at rank
  have wide (a b) : z.map (up φ) a b ∈ W.wide D := W.poly pos (poly a b)
  generalize z.map (up φ) = z at a b rank wide kills
  have s := W.tendsto_block (y := fromCols y z) pos fun a => Sum.rec (W.mono le <| m a ·) (wide a)
  filter_upwards [eventually_gt_atTop D, s.eventually_const_le (sub_lt_self _ (half_pos p)),
    (s.sub (W.tendsto_block pos wide)).eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with n big lower upper
  have z0 := pos.trans_lt big
  have val : (W.block (fromCols y z) D n).range = (W.block y D n).range ⊔ (W.block z D n).range := range_blocks _
  have ker : (W.block z D n).range ≤ (Ψ n).ker := by rintro _ ⟨x, rfl⟩; exact kills n big.le x
  have k := len_map (Ψ n) (le_sup_right.trans val.ge) ker
  rw [show (W.block (fromCols y z) D n).range.map (Ψ n) = (Ψ n ∘ₗ W.block y D n).range by
    rw [val, Submodule.map_sup, LinearMap.le_ker_iff_map.1 ker, sup_bot_eq, LinearMap.range_comp], ← len, ← len, ← len] at k
  have top : (Rk (⊤ : Submodule (Up K)ᵐᵒᵖ (α → W.Γ n)) ⊥).toReal = card α * n ^ 2 := by rw [Rk_power, W.Rk_top z0.le]; simp [sq_nonneg]
  rw [top] at k; rw [← sub_div, div_le_iff₀ (by positivity)] at upper; rw [le_div_iff₀ (by positivity)] at lower
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  specialize large z0.le
  constructor <;> linarith only [k.1, k.2, large, lower, upper, mul_le_mul_of_nonneg_right a (sq_nonneg n), mul_le_mul_of_nonneg_right b (sq_nonneg n), mul_le_mul_of_nonneg_right rank (sq_nonneg n)]

theorem Presents.tendsto (h : W.Presents G Ψ) (p : 0 ≤ D) (m : ∀ a b, y a b ∈ W.wide D) :
    Tendsto (fun n => len (Ψ n ∘ₗ W.block y D n) / n ^ 2) atTop (𝓝 (Mx.rk (G.map (up φ) * y))) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε z => by
  obtain ⟨C, k, le⟩ := ((h.eventually m (half_pos z)).and (eventually_ge_atTop D)).exists
  filter_upwards [k, eventually_gt_atTop C, ((tendsto_shift (card β) D).sub (tendsto_shift (card β) C)).eventually_le_const (u := ε / 2) (by simpa)] with n k big small
  have pos := sub_nonneg.2 big.le
  have one : 1 ∈ W.wide (n - D - (n - C)) := W.one_mem (by linarith)
  have l := len_comp (Ψ n ∘ₗ W.block y D n) (.piMap fun _ => W.act (n - C) (n - D) 1)
  rw [LinearMap.comp_assoc, show W.block y D n ∘ₗ _ = W.block y C n from LinearMap.ext fun x => funext fun a => (W.block_apply y D n _ a).trans
    (.trans (Finset.sum_congr rfl fun b _ => (W.act_act (n := n) (z := y a b) one (by simpa using m a b) (x b)).trans (by rw [_root_.mul_one])) (W.block_apply y C n x a).symm), len_piMap, Rk_power,
    W.Rk_top (by linarith), Finset.sum_const, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at l
  have e := (W.even (y := .of fun _ _ : Unit => 1) pos (sub_le_sub_left le n) fun _ _ => one).1.trans
    ((congrArg len (LinearMap.ext fun _ => funext fun _ => by simp [blocks_apply])).trans_le ((len_comp (.pi fun _ : Unit => .id) _).2.1.trans (len_comp (W.act _ _ 1) (.proj ())).1))
  rw [Mx.rk_unit, of_apply, rkOf_field, norm_one, one_mul] at e
  grw [← e] at l
  have a := div_le_div_of_nonneg_right l.1 (sq_nonneg n)
  have b := div_le_div_of_nonneg_right l.2.2 (sq_nonneg n)
  simp only [add_div, Finset.card_univ, nsmul_eq_mul, ENNReal.toReal_natCast] at b
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; rw [abs_le] at k
  constructor <;> linarith only [a, b, k.1, k.2, small, z]

end Standard

namespace NearSectionPair
variable {P : Type} [Divisors P] {d k : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {a : Deg H} {M : Y.Mod H}
  {S : Exchange Y.C F} {T : NearSectionPair H S} (L : Flat fun _ => M) {φ : F →ₒ Ω} (W : Standard S φ T.reserved) {v : ℝ × ℝ}

theorem Letter.exists_Ψ (e : T.Letter M a) (n : ℝ) : ∃ f : W.Γ n →ₗ[(Up Y.C)ᵐᵒᵖ] L.mod.obj (a + T.deg (n + 1, n + 1)), 0 ≤ n → ∀ x, W.κ n x ∈ S.O (n + 1, n + 1) ∧ f x = e.π L _ (W.κ n x) := by
  by_cases p : 0 ≤ n
  swap; · exact ⟨0, (absurd · p)⟩
  have m (x) : W.κ n x ∈ S.O (n + 1, n + 1) := S.mem_O.2 ⟨1, one_pos, by simpa using (W.range p).le ⟨x, rfl⟩⟩
  exact ⟨⟨⟨fun x => e.π L _ (W.κ n x), fun x y => by rw [LinearMap.map_add, π, T.π_add L e.good (m x) (m y), LinearMap.map_add]; rfl⟩,
    fun c x => (congrArg (e.π L _) (LinearMap.map_smul ..)).trans ((congrArg _ (T.π_smul L e.good (m x) c.unop)).trans (LinearMap.map_smul ..))⟩, fun _ x => ⟨m x, rfl⟩⟩

def Letter.Ψ (e : T.Letter M a) (n : ℝ) := (e.exists_Ψ L W n).choose

theorem Letter.Ψ_spec (e : T.Letter M a) (p : 0 ≤ n) (x) : W.κ n x ∈ S.O (n + 1, n + 1) ∧ e.Ψ L W n x = e.π L _ (W.κ n x) := (e.exists_Ψ L W n).choose_spec p x

def Ψ (e : α → T.Letter M a) (n : ℝ) : (α → W.Γ n) →ₗ[(Up Y.C)ᵐᵒᵖ] L.mod.obj (a + T.deg (n + 1, n + 1)) := ∑ i, (e i).Ψ L W n ∘ₗ .proj i

theorem Ψ_apply (e : α → T.Letter M a) (x) : Ψ L W e n x = ∑ i, (e i).Ψ L W n (x i) := LinearMap.sum_apply ..

variable {L} [Serves Y.C F]

theorem Clears.presents (c : T.Clears) {𝒪} (A : T.Frame L 𝒪 a k) (e : α → T.Letter M a) : W.Presents (mx A.G e) (Ψ L W e) := by
  refine ⟨fun {n} p => ?_, fun {ε} p => ?_⟩
  · refine (ENNReal.ofReal_le_iff_le_toReal (Rk_ne_top (Submodule.fg_range _) _)).1 ?_
    rw [← area_diag p, ← PermutationTwist.Rk_sub S.γ]
    have le : S.O (n, n) ≤ S.O (n + 1, n + 1) := S.O_mono (by simp)
    refine (S.le_Rk_image ..).trans (le_trans (b := Rk ((S.cols α (n, n)).map ((T.letters L a).sum e (n + 1, n + 1))) ⊥) ?_ (Rk.mono_left ?_))
    · rw [Rk.map_bot, Rk.map_bot, ← Rk.self_inf _ (Letters.sum ..).ker]
      exact Rk.anti_right fun x m => A.coords.obeys.eq_zero (T.isRow L a) (fun i _ => le (m.1 i trivial)) m.2
    rintro _ ⟨x, m, rfl⟩
    choose y k using fun i => (W.range p).ge (S.O_le _ (S.Θ_mem (m i trivial)))
    refine ⟨y, .symm (((T.letters L a).sum_apply e x).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (Ψ_apply L W e y).symm))⟩
    rw [((e i).Ψ_spec L W p _).2, k]; exact (e i).val_ψ L (le (m i trivial))
  obtain ⟨N, large, pos⟩ := ((A.coords.large e (lt_add_of_pos_right _ p)).and (eventually_gt_atTop 0)).exists
  obtain ⟨z, -, kills, l⟩ := (T.isRow L a).relations e (N, N)
  obtain ⟨C, kill⟩ := (eventually_all.2 kills).exists
  refine ⟨z, A.coords.obeys.mul kills, Letters.card_le l (by rw [area_diag pos.le]; positivity) (by linarith [Mx.rk_nonneg (mx A.G e)]) (by rwa [area_diag pos.le]), ?_⟩
  filter_upwards [eventually_ge_atTop (C + 1), eventually_ge_atTop 0] with D big D0
  have poly (i j) : S.IsPoly (D, D) (z i j) := ((kill j).1 i).mono (by constructor <;> dsimp <;> linarith)
  refine ⟨poly, fun n l x => ?_⟩
  rw [Ψ_apply]; simp only [Standard.block, blocks_apply, map_sum]
  refine Finset.sum_comm.trans (Finset.sum_eq_zero fun j _ => (LinearMap.sum_apply _ (fun i => (e i).Ψ L W n ∘ₗ W.act (n - D) n (up φ (z i j))) (x j)).symm.trans ?_)
  refine (QuaternionForms.saturated_bot (A := Y.flat.C) (M := L.mod.obj _)).comap _ (bot_unique ((Rk.anti_right (Submodule.span_le.2 ?_)).trans (W.dense (sub_nonneg.2 l)).le)) (Submodule.mem_top (x := x j))
  rintro y ⟨g, x, unit, lies, m, k⟩
  have zero := (Letters.sum_apply ..).symm.trans ((kill j).2 ((C, C) + (n - D, n - D)) x (by rwa [add_sub_cancel_left]))
  refine (LinearMap.sum_apply ..).trans (.trans ?_ ((congrArg (Free.act L _ (a + T.deg (n + 1, n + 1)) (up T.ι g)) zero).trans (LinearMap.map_zero _)))
  refine .trans (Finset.sum_congr rfl fun i _ => ?_) (map_sum ..).symm
  replace m := ((kill j).1 i).mem m
  rw [LinearMap.comp_apply, ((e i).Ψ_spec L W (D0.trans l) _).2, k (sub_le_self n D0) (by rw [sub_sub_cancel]; exact poly i j),
    c.π_act L (e i) zero_le_one unit lies (by constructor <;> dsimp <;> linarith) (S.Θ_mem m)]
  exact congrArg _ ((e i).val_ψ L m).symm

end FormsAsCovers.Summit.Prime.Yoneda.NearSectionPair
