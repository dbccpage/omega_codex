import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.Base.BijectiveLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.TwoQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.ConversionLimitApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Product.ScalarRelations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.RowRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix
open Grand.Limit (Divisors IsConvex)
open Weak (ample terms)
open Summit.Prime (diagOf label stack pair)
open Summit.Prime.StrongRankDescent (Stiff Termwise)
open Robustness.Link.Wide (Cone OnBase HasMatrices)
variable {P K L A ι κ : Type} [Divisors P] [OpField K] [OpField L] [Ring A] [Fintype ι] [DecidableEq ι] [Fintype κ] {d : ℕ} {X : Summit.Model P d} {Y : X.Over}
  {H : (convex P).Convex} {n : ι → Deg H → ℕ} {a b v Z : Deg H} {r : ℝ} {S : Submonoid Y.Fn} {𝓑 : ∀ n, Submodule ℚ (X.E n)}
local notation "𝐡" => FormsAsCovers.Tests.Space.polar H

theorem isBig_add {U V : P → ℝ} (h : X.IsBig U) (c : IsConvex V) (z : 0 ≤ V) : X.IsBig (U + V) :=
  ⟨h.1.add c, add_nonneg h.2 z, h.3.trans_le (Summit.Free.vol_mono X h.1 (h.1.add c) (le_add_of_nonneg_right z))⟩

abbrev sum (F : FormsAsCovers.Tests.Filtration (convex P) d A) (R : ∀ l, Weak.Rows K (ample H) (n l) F.sec) : Weak.Rows K (ample H) (fun a => Fintype.card (Σ l, Fin (n l a))) F.sec :=
  ⟨fun a b s => diagOf fun l => (R l).act a b s, fun m k => by simp only [Weak.Rows.add _ m k, Summit.Prime.diagOf_add],
    fun g m k => by simp only [Summit.Prime.diagOf_mul, Weak.Rows.mul _ g m k],
    fun s g => Matrix.ext (Summit.Prime.diagOf_entry (· = 0) rfl fun l => congrFun₂ ((R l).off s g)), F.one_mem_sub⟩

def stackedColumns {k : ι → ℕ} (U : ∀ l, Matrix (Fin (k l)) κ K) := (stack U).submatrix (label k) id

omit [DecidableEq ι] in
theorem rank_pile_eq_rank_stack {k : ι → ℕ} (U : ∀ l, Matrix (Fin (k l)) κ K) : Mx.rk (stackedColumns U) = Mx.rk (stack U) :=
  (Mx.rk_submatrix_le ..).antisymm (le_of_eq_of_le (by simp [stackedColumns]) (Mx.rk_submatrix_le (stackedColumns U) (label k).symm id))

omit [Fintype κ] in
theorem diagOf_mul_pile {k j : ι → ℕ} (T : ∀ l, Matrix (Fin (j l)) (Fin (k l)) K) (U : ∀ l, Matrix (Fin (k l)) κ K) : diagOf T * stackedColumns U = stackedColumns fun l => T l * U l :=
  Matrix.ext fun i c => congrFun (Summit.Prime.Strong.mul_flatten T fun l r => U l r c) i

theorem stiff_map {n} {R : Weak.Rows K (ample H) n Y.all.sec} (h : Stiff R) (φ : K →+* L) : Stiff (R.map φ) := by
  have eq (a b s) : Mx.rk ((R.map φ).act a b s) = Mx.rk (R.act a b s) := Weak.Action.rk_map φ _
  constructor <;> simp only [Weak.Rows.Kernels, Weak.Rows.dim, eq]
  exacts [h.const, h.upper, h.lower]

variable {R : ∀ l, Weak.Rows K (ample H) (n l) Y.all.sec} {W : ∀ l, Weak.Rows (Power K) (ample H) (n l) Y.wideSec}

theorem stiff_sum (h : ∀ l, Stiff (R l)) : Stiff (sum Y.all R) := by
  have share {ε : ℝ} (z : 0 < ε) : ∃ δ > 0, ∀ x y : ι → ℝ, (∀ l, x l ≤ y l + δ) → ∑ l, x l ≤ ∑ l, y l + ε := (exists_pos_mul_lt z (Fintype.card ι)).imp fun δ =>
    .imp_right fun l x y k => (Finset.sum_le_sum fun l _ => k l).trans (by simpa [Finset.sum_add_distrib] using l.le)
  refine ⟨fun a c => ?_, fun g z => ?_, fun g z => ?_⟩ <;> simp only [Weak.Rows.Kernels, Weak.Rows.dim, Summit.Prime.rk_diagOf]
  · exact (Finset.sum_le_sum fun l _ => (h l).const a c).trans (Finset.mul_sum ..).ge
  all_goals obtain ⟨δ, z, share⟩ := share z
  exacts [(eventually_all.2 fun l => (h l).upper g z).mono fun _ k => ⟨share _ _ (k · |>.1), fun s m u => share _ _ (k · |>.2 s m u)⟩,
    (eventually_all.2 fun l => (h l).lower g z).mono fun _ k => ⟨share _ _ (k · |>.1), fun s m u => share _ _ (k · |>.2 s m u)⟩]

theorem termwise_sum (h : ∀ l, Termwise (.id _) (R l) (W l)) : Termwise (.id _) (sum Y.all R) (sum Y.wide W) := fun a b t m => by
  refine (congrArg diagOf (funext fun l => h l m)).trans (Matrix.ext fun i j => ?_)
  change blockDiagonal' (fun l => limitMatrix fun q => (R l).act a b (t q)) (label _ i) (label _ j) = mk₃ fun q => blockDiagonal' (R · |>.act a b (t q)) (label _ i) (label _ j)
  simp only [blockDiagonal'_apply]
  split; exacts [rfl, (map_zero mk₃).symm]

theorem fn_smul (g : 𝔖) (s : Y.Ring) : Y.fn (g • s) = g • Y.fn s := (UltraPower.smul_mk ..).symm

omit [Fintype ι] [DecidableEq ι] in
theorem tendsto_move {l : Filter ι} {f : ι → Y.Fn} {D J} (h : Tendsto f l (Y.nearby D)) : Tendsto (QuaternionForms.move J <| f ·) l (Y.nearby D) := by
  refine (Y.hasBasis_nearby D).tendsto_right_iff.2 fun ε z => ((Y.hasBasis_nearby D).tendsto_right_iff.1 h ε z).mono fun q ⟨τ, a, β, b, large, near⟩ => ?_
  obtain ⟨g, e⟩ : ∃ g : 𝔖, QuaternionForms.move J (f q) = g • f q := ⟨_, rfl⟩
  have norm (x : Y.Fn) : ‖g • x‖ = ‖x‖ := Summit.Prime.rank_hom (MulSemiringAction.toRingHom 𝔖 Y.Fn g) x
  exact ⟨_, Y.hasSwaps.copy g a, _, Y.hasSwaps.copy g b, by rwa [fn_smul, norm], by rwa [e, fn_smul, fn_smul, ← smul_mul', ← smul_sub, norm]⟩

variable (big : X.IsBig H)
include big

theorem kernels_wide {n} {R : Weak.Rows K (ample H) n Y.all.sec} {W} (h : Stiff R) (seq : Termwise (.id _) R W) (g : ample H a) {θ : ℝ} (z : 0 < θ)
    (k : R.Kernels a ((θ + θ) • 𝐡) r) : ∀ s ∈ Y.wideSec ↑(θ • 𝐡), IsUnit s → R.dim a ≤ Mx.rk (W.act a (a + θ • 𝐡) s) + r := fun s m u => by
  replace m : s ∈ Y.wideSec ↑(a + θ • 𝐡 - a) := by rwa [add_sub_cancel_left]
  obtain ⟨σ, x, γ, y, unit, e⟩ := Weak.Rows.exists_left (c := a + (θ + θ) • 𝐡) big m z (by module)
  refine (h.le_lim k (big.smul (add_pos z z)).convex (t := γ) (by rwa [add_sub_cancel_left] at y) (e ▸ unit.mul u)).trans (add_le_add ?_ le_rfl)
  refine (congrArg Mx.rk (seq y)).ge.trans ?_
  rw [← e, ← W.mul ((ample H).up g z) m (Summit.Free.seq_mem x (by rw [show a + (θ + θ) • 𝐡 - (a + θ • 𝐡) = θ • 𝐡 by module]; exact (big.smul z).convex))]
  exact Mx.rk_mul_le_right ..

variable (stiff : ∀ l, Stiff (R l)) (seq : ∀ l, Termwise (.id _) (R l) (W l)) (am : ample H a)
include stiff seq am

set_option maxHeartbeats 800000 in
theorem isLinear_sum (cv : IsConvex (b - a).1) (le : a.1 ≤ b.1) {U : ∀ l, Matrix (Fin (n l a)) κ K} (one : ∀ l, (R l).act a a 1 * U l = U l)
    (old : ∀ c : Deg H, IsConvex (c - a).1 → ∀ ε > 0, ∃ η > 0, ∃ N ∈ Y.nearby ↑(b - a), ∀ x ∈ N ∩ S, ∀ y ∈ N ∩ S, ∀ τ ∈ Y.all.sec ↑(c - a), ∀ μ ∈ Y.all.sec ↑(c - a),
      ∀ ν ∈ Y.all.sec ↑(c - a), ‖Y.fn τ * x - Y.fn μ‖ ≤ η → ‖Y.fn τ * y - Y.fn ν‖ ≤ η → pair (R · |>.act a c μ) (R · |>.act a c ν) U ≤ Mx.rk (stack U) + ε) :
    IsLinear (a := a) S (sum Y.wide W) (Mx.img (stackedColumns U)) b := by
  classical
  have eq (b x) : image (a := a) (sum Y.wide W) (Mx.img (stackedColumns U)) b x = Mx.img (stackedColumns fun l => (W l).act a b x * limitMatrix fun _ => U l) := by
    rw [image, Values.grow_img, ← diagOf_mul_pile]; exact (Mx.img_mul ..).symm
  refine ⟨Mx.fg_img _, ?_, ?_⟩
  · refine le_trans (le_of_eq (.trans ?_ (eq a 1).symm)) LinearMap.map_le_range
    have fix (l) : (W l).act a a 1 * limitMatrix (fun _ => U l) = limitMatrix fun _ => U l := by
      rw [← _root_.map_one Y.seq, seq l (t := 1) fun _ => Y.all.one_mem_sub a]; exact (limitMatrix_mul₂ ..).symm.trans (congrArg limitMatrix (funext fun _ => one l))
    simp only [fix]; exact Values.grow_img ..
  rintro _ ⟨x, ⟨nx, mx⟩, rfl⟩ _ ⟨y, ⟨ny, my⟩, rfl⟩
  rw [eq, eq, ← Mx.img_fromCols, Mx.Rk_img, Mx.Rk_img, rank_pile_eq_rank_stack U]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le (.trans (congrArg Mx.rk (by ext _ (_ | _) <;> rfl))
    (rank_pile_eq_rank_stack fun l => fromCols ((W l).act a b (mk₃ x) * limitMatrix fun _ => U l) ((W l).act a b (mk₃ y) * limitMatrix fun _ => U l))) (le_of_forall_pos_le_add fun ε z => ?_))
  have gb : ample H b := add_sub_cancel a b ▸ (ample H).add am cv
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos z) (Fintype.card ι)
  obtain ⟨θ, thick, θ0 : 0 < θ⟩ := ((eventually_all.2 fun l => (stiff l).upper gb (half_pos δ0)).and self_mem_nhdsWithin).exists
  obtain ⟨η, η0, N, near, old⟩ := old (b + θ • 𝐡) (by rw [add_sub_right_comm]; exact cv.add (big.smul θ0).convex) _ (half_pos z)
  have close {τ μ : _ → Y.Ring} {f} (e : Y.seq τ * mk₃ f = Y.seq μ) : ∀ᶠ q in tripleUltrafilter, ‖Y.fn (τ q) * f q - Y.fn (μ q)‖ ≤ η :=
    (tendsto_mk₃ ((Y.fn <| τ ·) * f - (Y.fn <| μ ·))).eventually_le_const (by rw [_root_.map_sub, _root_.map_mul, sub_eq_zero.2 (by exact e), norm_zero]; exact η0)
  have := Summit.Prime.rk_wide_le big (R := R) (V := W) (ψ := .id K) (fun l _ _ _ m => seq l m) gb θ0 (r := δ) (fun l σ m u =>
      ((tendsto_limitMatrix _).add_const δ).eventually_const_le (((stiff l).le_lim (thick l).2 (big.smul θ0).convex m u).trans_lt (by linarith only [δ0]))) U (t := 1) (x := mk₃ x) (y := mk₃ y)
    (by simp only [Fin.forall_fin_succ, one_mul]; exact ⟨Y.wide.one (sub_nonneg.2 le), (mem_wideSec cv).2 ⟨_, rfl, nx⟩, (mem_wideSec cv).2 ⟨_, rfl, ny⟩, nofun⟩)
    fun τ i μ j ν k e e' => by
      filter_upwards [nx near, ny near, close e, close e'] with q u v using old _ ⟨u, mx q⟩ _ ⟨v, my q⟩ _ (i q) _ (j q) _ (k q)
  rw [one_mul, one_mul] at this
  exact this.trans (by linarith only [small])

omit big stiff seq am in
variable (𝓑) in
def IsFlat {n} (R : Weak.Rows K (ample H) n Y.all.sec) : Prop := ∃ (K₀ : Type) (_ : OpField K₀) (Y₁ : X.Over) (C : Cone K₀ Y₁.all n) (ψ : K₀ →+* K), C.IsFlat 𝓑 (.id Y₁.Ring) ∧
  ∀ {a b : Deg H} {k} (φ : X.E k), ample H a → ample H b → R.act a b (Products.Lat.unit Y φ) = (C.act a b (Products.Lat.unit Y₁ φ)).map ψ

set_option maxHeartbeats 800000 in
theorem hasInjective_sum (flat : ∀ l, IsFlat 𝓑 (R l)) {S₀} (has : HasMatrices (Y := Y) 𝓑 S₀) {taken : Set Site} (few : taken.Countable) (sub : ∀ f ∈ S₀, Lies takenᶜ f → f ∈ S)
    (cZ : IsConvex Z.1) (on : OnBase 𝓑 Z) : HasInjective S (sum Y.wide W) a (a + Z) := fun T count => by
  obtain ⟨J, off⟩ := Summit.Prime.Pairs.exists_avoid (few.union count)
  have mem ⦃D s⦄ (m : s ∈ Y.wide.sec D) : moveHom J s ∈ Y.wideSec D := by
    obtain rfl | ⟨V, c, l, k⟩ := m; · rw [map_zero]; exact zero_mem _
    exact wideSec_mono l (Summit.Prime.Yoneda.smul_mem_wideSec c _ ((mem_wideSec c).2 k))
  let V l := Summit.Prime.StrongRankDescent.pull (W l) Y.wide (moveHom J) mem
  have moved (l) {a b : Deg H} {t} (m : t ∈ terms Y ↑(b - a)) : (V l).act a b (Y.seq t) = limitMatrix fun q => (R l).act a b (QuaternionForms.move J (t q)) :=
    (congrArg ((W l).act a b) ((move_mk₃ ..).trans (congrArg mk₃ (funext fun q => (map_move J Y.fn fn_smul (t q)).symm)))).trans (seq l fun q => Y.hasSwaps.copy _ (m q))
  have dim (l a) : (W l).dim a = (R l).dim a := by
    rw [Weak.Rows.dim, ← _root_.map_one Y.seq, seq l (t := 1) fun _ => Y.all.one_mem_sub a]; exact tendsto_nhds_unique (tendsto_limitMatrix fun _ => (R l).act a a 1) tendsto_const_nhds
  have dim' (l a) : (V l).dim a = (R l).dim a := (congrArg (Mx.rk <| (W l).act a a ·) (_root_.map_one (moveHom J))).trans (dim l a)
  obtain ⟨g, near, full⟩ := Link.Wide.exists_bijective (W := V) (T := fun l a b s => (R l).act a b (QuaternionForms.move J s)) moved big has am cZ on (fun l => by
    obtain ⟨_, _, _, C, ψ, flat, eq⟩ := flat l
    refine flat.wide (ψ := diag.comp ψ) big am fun φ x y le => (moved l (t := fun _ => Products.Lat.unit Y φ) fun _ => Products.Lat.unit_mem Y le).trans ?_
    rw [show QuaternionForms.move J (Products.Lat.unit Y φ).1 = _ from Summit.Prime.Yoneda.smul_center _ _, eq φ x y]; rfl) fun l ε z => by
    have double : Tendsto (fun θ : ℝ => θ + θ) (𝓝[>] 0) (𝓝[>] 0) := by simpa [two_mul] using TendstoNhdsWithinIoi.const_mul two_pos (tendsto_id (x := 𝓝[>] (0 : ℝ)))
    have upper := (stiff l).upper ((ample H).add am cZ) z
    filter_upwards [upper, double.eventually upper, self_mem_nhdsWithin] with θ one two θ0
    rw [Weak.Rows.Kernels, dim', dim']
    exact ⟨one.1, fun s m u => kernels_wide big (stiff l) (seq l) ((ample H).add am cZ) θ0 two.2 _ (mem m) (u.map _)⟩
  have lies {α : Type} [MulAction 𝔖 α] [Nominal α] (x : α) : Lies (taken ∪ T)ᶜ (QuaternionForms.move J x) := (lies_move J (Nominal.lies x)).mono (Set.image_subset_iff.2 fun t _ => off t)
  refine ⟨QuaternionForms.move J (mk₃ (g · |>.1)), ⟨fun q => QuaternionForms.move J (g q).1, ⟨by rw [add_sub_cancel_left]; exact tendsto_move near,
    fun q => sub _ (has.copy _ (g q).2) ((lies _).mono fun _ m => m ∘ .inl)⟩, (move_mk₃ ..).symm⟩,
    (lies _).mono fun _ m => m ∘ .inr, ?_⟩
  simp only [Weak.Rows.dim, Summit.Prime.rk_diagOf]
  exact Finset.sum_le_sum fun l _ => ((dim l a).trans ((full l).2.trans (dim' l a)).symm).le

end FormsAsCovers.Summit.Robustness.Along
