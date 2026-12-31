import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.CoordinateForms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.JetPowerCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.ToeplitzMatrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.FunctorSequence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory GaussianFoundations.Laurent Grand.Limit RamanujanBound Finset Tests.Filtration Products.Lat
open Summit.Model (dim)
variable {d r w N : ℕ} {K : ℝ} {c : ℚ≥0}

namespace Lens
variable (L : Lens d w K c)
abbrev Box (d r N : ℕ) := Fin ((d + 1) * (r + 1)) → Fin (N + 1)
abbrev Index (r N : ℕ) := (Fin (d + 1) × L.μ) × Box d r N
def rel (r N : ℕ) (l : Fin (d + 1)) : Matrix (L.Index r N) (L.Index r N) (Pol r) := toeplitz r N (2 * (w * L.q)) (relation (w * L.q) L.mat l)
def Long (r N : ℕ) : Prop := #{α : Box d r N | ¬ Inner (2 * (w * L.q)) α} ≤ L.ε * (N + 1) ^ ((d + 1) * (r + 1))

variable {G B k : Type} [AddCommGroup G] [DecidableEq G] [Ring B] {𝒜 : G → AddSubgroup B} [GradedRing 𝒜] [OpField k] [Algebra ℚ kᵐᵒᵖ] {W M : GrMod 𝒜 (ModuleCat.{0} kᵐᵒᵖ)} {Γ : AddSubmonoid G}

def _root_.FormsAsCovers.Summit.Products.Spans.Descends {κ : Type} (f : W ⟶ power M κ) ⦃s⦄ (u : Shifted W s) : Prop :=
  ∃ v : Shifted M s, ∀ {a b}, a + s = b → ∀ x, f.app b (u.app a b x) = fun i => v.app a b (f.app a x i)

omit [Algebra ℚ kᵐᵒᵖ] in
theorem _root_.FormsAsCovers.Summit.Products.Spans.Jets.isNilpotent (J : Jets ((d + 1) * (r + 1)) N) (y : Coords 𝒜 Γ r) {T : _ → Subring.center B} (hT : ∀ j, (T j).1 ∈ 𝒜 0) (i) :
    IsNilpotent (J.cen (∑ j, y.x j * T (finProdFinEquiv (i, j))) - (J.axes y hT).x i) := by
  have {A : Type} [CommRing A] (a b t : Fin (r + 1) → A) (h : ∀ j, IsNilpotent (t j)) : IsNilpotent (∑ j, a j * b j - ∑ j, a j * (b j + t j)) := by
    simp only [mul_add, sum_add_distrib, sub_add_cancel_left]; exact (isNilpotent_sum fun j _ => (Commute.all ..).isNilpotent_mul_left (h j)).neg
  simp only [Jets.eval, MvPolynomial.eval₂Hom_X', map_sum, map_mul]
  exact this (fun j => J.cen (y.x j)) (fun j => J.cen (T (finProdFinEquiv (i, j)))) (fun j => J.const (J.t (finProdFinEquiv (i, j)))) fun j => (J.nil _).map (J.const (B := B))

omit [Algebra ℚ kᵐᵒᵖ] in
theorem _root_.FormsAsCovers.Summit.Products.Spans.Jets.from_mod {m b} (J : Jets m N) {z : Coords 𝒜 Γ r} (h : z.From M b) : (J.coords z).From (J.mod M) b :=
  fun a m => by
  have : (J.coords z).kos (J.mod M) a = z.kos (power M _) a := LinearMap.ext fun v => funext fun U => by
    rw [(J.coords z).kos_apply, z.kos_apply (M := power M _)]; refine sum_congr rfl fun i _ => congrArg _ (funext fun α => ?_)
    rw [show ((J.coords z).x i).1 = _ from J.coe_cen (z.x i), J.act_tmul]; rfl
  rw [Coords.ExactAt, this]; exact (h m).power

variable {κ : Type} [Fintype κ] {l : Line 𝒜 d} {x : Fin (d + 1) → κ → κ → B} {a b : G}

structure Setup (l : Line 𝒜 d) (Γ : AddSubmonoid G) (x : Fin (d + 1) → κ → κ → B) where
  (r N : ℕ)
  long : L.Long r N
  J : Jets ((d + 1) * (r + 1)) N
  pos : ∀ t ≥ 0, l.deg t ∈ Γ
  y : Fin (r + 1) → Subring.center B
  hy (j : Fin (r + 1)) : (y j).1 ∈ 𝒜 (l.deg (L.q : ℚ)⁻¹)
  T : Fin ((d + 1) * (r + 1)) → Subring.center B
  hT (j : Fin _) : (T j).1 ∈ 𝒜 0
  span : Spanning 𝒜 l.deg (L.q : ℚ)⁻¹ fun i : Fin (d + 1) => ∑ j, y j * T (finProdFinEquiv (i, j))
  i : L.Index r N ≃ κ
  eq (j : Fin (d + 1)) (p q : L.Index r N) : x j (i p) (i q) = (MvPolynomial.aeval y (L.rel r N j p q)).1

omit [DecidableEq G] [GradedRing 𝒜] in
theorem deg_eq (l : Line 𝒜 d) (n : ℕ) : (n * (w * L.q)) • l.deg (L.q : ℚ)⁻¹ = l.deg (n * w) := by rw [← map_nsmul]; simp [mul_assoc, L.q0.ne']

omit [Algebra ℚ kᵐᵒᵖ] in
theorem sum_eq {β : Type} [Fintype β] (i : (Fin (d + 1) × L.μ) × β ≃ κ) (g : l.Good M a 0) (fin : ∀ a, elen (M.obj a) ≠ ⊤) :
    L.φ.sum (fun n => (elen (ModuleCat.of kᵐᵒᵖ (β → M.obj (l.deg (0 + n • (L.q : ℚ)⁻¹) + (a + l.deg ((w * L.q) • (L.q : ℚ)⁻¹)))))).toReal) =
      Fintype.card κ * ∑ j, L.f j * (elen (M.obj (a + l.deg (c * j)))).toReal := by
  obtain ⟨p, le, eq⟩ := g.exists_poly fin
  have row (j : Fin (d + 1)) : (elen (M.obj (a + l.deg (c * j)))).toReal = p.eval (c * j : ℝ) := by rw [add_comm, eq _ (by positivity)]; simp
  rw [show (Fintype.card κ : ℝ) = Fintype.card β * ((d + 1) * Fintype.card L.μ) by simp [← Fintype.card_congr i, mul_comm], mul_assoc]
  simp only [row]; rw [← L.weights le, Weights.sum, Weights.sum, mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [elength_pi, add_comm a, ← add_assoc, ← map_add, ENNReal.toReal_mul, eq _ (by positivity)]; simp [div_eq_mul_inv, L.q0.ne', mul_left_comm]

namespace Setup
variable {L} (s : L.Setup l Γ x)

abbrev Y : Coords 𝒜 Γ s.r := ⟨_, s.y, s.pos _ (by simp), s.hy⟩
abbrev z := s.J.axes s.Y s.hT
omit [Fintype κ] in
theorem full : (s.J.line l).Full (L.q : ℚ)⁻¹ s.z.x := (s.span.full s.J).of_nilpotent s.z.mem (s.J.isNilpotent s.Y s.hT)

variable (M) in
def into (a : G) := s.J.spread _ M s.T a ∘ₗ (LinearEquiv.funCongrLeft kᵐᵒᵖ (M.obj a) s.i).1

omit [Algebra ℚ kᵐᵒᵖ] [Fintype κ] in
theorem into_onto (a) : Function.Surjective (s.into M a) := .comp (g := s.J.spread _ M s.T a) (fun v => by
  choose w _ e using fun i => s.J.taylor_onto (M := M) s.hT ⊤ (a := a) (x := v i) fun _ _ => trivial
  exact ⟨fun α => w α.1 α.2, funext e⟩) (LinearEquiv.surjective _)

abbrev cover (f : W ⟶ power M κ) (onto : ∀ a, Function.Surjective (f.app a)) : Cover (Descends f) (s.J.mod M) (Fin (d + 1) × L.μ) :=
  ⟨fun a => s.into M a ∘ₗ (f.app a).hom, fun a => (s.into_onto a).comp (onto a),
    fun a b x v => (congrArg (s.into M b) (hom_act f x v)).trans (funext₂ fun i α => (s.J.taylor_act s.T x (f.app a v <| s.i ⟨i, ·⟩) α).trans (s.J.act_tmul ..).symm),
    fun ⟨u, e⟩ => ⟨s.J.shifted u, fun h v => (congrArg (s.into M _) (e h v)).trans (funext₂ fun i => s.J.taylor_shifted s.T u h (f.app _ v <| s.i ⟨i, ·⟩))⟩⟩

omit [Algebra ℚ kᵐᵒᵖ] in
theorem block_eq (j) : (LinearEquiv.funCongrLeft kᵐᵒᵖ (M.obj b) s.i).1 ∘ₗ Model.block M (fun _ => a) (fun _ => b) (x j) =
    (s.Y.mat M (L.rel s.r s.N j) 0).app a b ∘ₗ (LinearEquiv.funCongrLeft kᵐᵒᵖ (M.obj a) s.i).1 := LinearMap.ext fun v => funext fun p =>
  (Model.block_apply M (fun _ => a) (fun _ => b) (x j) v _).trans ((s.Y.mat_apply (s := 0) _ (v ∘ s.i) p).trans (Fintype.sum_equiv s.i _ _ fun _ => by rw [s.eq]; rfl)).symm

omit [Algebra ℚ kᵐᵒᵖ] in
theorem le : ⨆ j, (Model.block M (fun _ => a) (fun _ => b) (x j)).range ≤ .comap (s.into M b) (⨆ j, ((s.z.mat (s.J.mod M) (relation (w * L.q) L.mat j) 0).app a b).range) :=
  iSup_le fun j => by
    rintro _ ⟨v, rfl⟩
    exact Submodule.mem_iSup_of_mem j ⟨_, (congr(s.J.spread _ M s.T b ($(s.block_eq (M := M) j) v)).trans (s.J.spread_mat (s := 0) s.Y s.hT (relation_forms L.forms j) _)).symm⟩

variable [∀ a, Module.Finite kᵐᵒᵖ (M.obj a)]

omit [Algebra ℚ kᵐᵒᵖ] in
theorem near (A : GradedSubmodules M) : xs (.comap (s.into M b) (⨆ j, .map ((s.z.mat (s.J.mod M) (relation (w * L.q) L.mat j) 0).app a b) (.pi .univ fun _ => .pi .univ fun _ => A.1 a)))
    (⨆ j, .map (Model.block M (fun _ => a) (fun _ => b) (x j)) (.pi .univ fun _ => A.1 a)) ≤ (d + 1) * L.ε * xs (⊤ : Submodule kᵐᵒᵖ (κ → M.obj a)) ⊥ := by
  have size := relLength_pi₂ (fun _ : κ => (⊤ : Submodule kᵐᵒᵖ (M.obj a))) fun _ => ⊥
  simp only [Submodule.pi_top, Submodule.pi_univ_bot] at size
  refine le_trans (relLength_mono₂ le_rfl ?_) ((relLength_comap_le₂ (LinearEquiv.funCongrLeft kᵐᵒᵖ (M.obj b) s.i).1 ..).trans
    ((s.J.spread_near (M := M) (a := a) (b := b) (s := 0) s.Y s.hT (relation_forms L.forms) A).trans ?_))
  · rw [Submodule.comap_equiv_eq_map_symm, Submodule.map_iSup]
    refine iSup_mono fun j => ?_
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    obtain ⟨v, rfl⟩ := (LinearEquiv.funCongrLeft kᵐᵒᵖ (M.obj a) s.i).surjective v
    exact ⟨v, s.i.surjective.forall.2 fun p _ => m p trivial, (LinearEquiv.eq_symm_apply _).2 congr($(s.block_eq (M := M) j) v)⟩
  have := relLength_nonneg (⊤ : Submodule kᵐᵒᵖ (M.obj a)) ⊥; have long := s.long
  unfold Long at long; grw [size, long]; simp [← Fintype.card_congr s.i]; linarith

omit [Algebra ℚ kᵐᵒᵖ] in
theorem base_near (f : W ⟶ power M κ) (onto) [∀ a, Module.Finite kᵐᵒᵖ (W.obj a)] {e} (h : a + e = b) :
    letI Z := ((s.cover f onto).comap (s.z.base (s.J.mod M) (relation (w * L.q) L.mat) e)).1 b
    letI R := Submodule.comap (f.app b).hom (⨆ j, (Model.block M (fun _ => a) (fun _ => b) (x j)).range); R ≤ Z ∧ xs Z R ≤ (d + 1) * L.ε * xs (⊤ : Submodule kᵐᵒᵖ (W.obj a)) ⊥ := by
  have near := s.near (M := M) (a := a) (b := b) ⊤; have le := relLength_map_le₂ (f.app a).hom ⊤ ⊥; have := L.pos.1
  simp only [GradedSubmodules.top_apply, Submodule.pi_top, Submodule.map_top, LinearMap.range_eq_top.2 (onto a), Submodule.map_bot] at near le
  simp only [Cover.comap, s.z.base_apply h, Submodule.comap_comp]
  exact ⟨Submodule.comap_mono s.le, (relLength_comap_le₂ ..).trans (near.trans (by gcongr))⟩

theorem exists_level [∀ a, Module.Finite kᵐᵒᵖ (W.obj a)] (s : L.Setup l Γ x) {own : Subring B} (ours : ∀ t > 0, ∀ i, (l.x t i).1 ∈ own) {𝔸 : Axes 𝒜 d} (mem : 𝔸.h ∈ Γ)
    (no : 𝔸.NoZero (.range fun i => (l.x 1 i).1)) (f : W ⟶ power M κ) (onto : ∀ a, Function.Surjective (f.app a)) (good : ∀ a, a - b ∈ Γ → 𝔸.Good M a) :
    letI Δ := {a | a - (b + l.deg (9 * (d + 1) * w)) ∈ Γ}; ∃ (S : Sight d k K (3 * L.ε) L.N) (Z : GradedSubmodules W), Nonempty (View S Z (Descends f) l.deg Δ own) ∧
      (∀ a ∈ Δ, 𝔸.Good (GradedSubmodules.quot Z) a ∧ (elen ((GradedSubmodules.quot Z).obj a)).toReal = Fintype.card κ * ∑ j, L.f j * (elen (M.obj (a + l.deg (c * j)))).toReal) ∧
      ∀ a b, a + l.deg (2 * w) = b → letI R := Submodule.comap (f.app b).hom (⨆ j, (Model.block M (fun _ => a) (fun _ => b) (x j)).range)
        R ≤ Z.1 b ∧ xs (Z.1 b) R ≤ (d + 1) * L.ε * xs (⊤ : Submodule kᵐᵒᵖ (W.obj a)) ⊥ := by
  have pos := s.pos; have full := s.full
  have reg {n} (z : Coords 𝒜 Γ n) (no : z.NoZero 𝔸) : z.From M b := fun _ =>
    Whole.exact_of_noZero (Δ := {a | a - b ∈ Γ}) z.mem no (fun _ m n => ⟨z.up m n, Coords.up ⟨_, 𝔸.cen, mem, 𝔸.mem⟩ m n⟩) good
  have reg' {n} (z : Coords 𝒜 Γ n) (no : z.NoZero 𝔸) : (s.J.coords z).From (s.J.mod M) b :=
    s.J.from_mod (reg z no)
  have fin (a) : elen (M.obj a) ≠ ⊤ := Rk_finite ⊤ ⊥
  have fin' (a) : elen ((s.J.mod M).obj a) ≠ ⊤ := Rk_finite ⊤ ⊥
  obtain ⟨F, _, ⟨loc⟩, counts, h⟩ := L.main ⟨full.coords, kᵐᵒᵖ⟩
  obtain ⟨_, τ, j, h₁, h₂, h₃⟩ := h (s.J.line l).levels rfl (full.noZero _) rfl
  have w0 := mul_pos L.w0 L.q0
  obtain ⟨view, len⟩ := (s.cover f onto).exists_view ours (L := l) (full := full) pos ⟨F, τ, j, h₁, h₂, h₃, L.pos⟩ loc w0 L.forms (reg' ((l.full one_pos).big pos) no) fin'
  rw [show l.deg (9 * (d + 1) * w) = (9 * (d + 1) * (w * L.q)) • l.deg (L.q : ℚ)⁻¹ by simp [L.deg_eq]]
  refine ⟨_, _, view, fun a m => ⟨?_, ?_⟩, fun a b e => ?_⟩
  · obtain ⟨_, _, ⟨loc⟩, -⟩ := L.main ⟨full.big (L := s.J.line l) pos, kᵐᵒᵖ⟩
    let z : Coords 𝒜 Γ d := ⟨_, 𝔸.cen, mem, 𝔸.mem⟩
    simpa using (Model.good_iff_exact (g := a)).2 (fun n => (s.cover f onto).from_comap (z := z) (loc.from_quot (full.from (L := s.J.line l) pos (reg' ((l.full one_pos).big pos) no)) w0
      (reg' z fun i => ⟨1, Ideal.subset_span ⟨i, (pow_one _).symm⟩⟩)) (z.up m n (add_sub_right_comm ..))) 0
  · rw [len a m, counts.eq (M := (s.J.line l).mod (s.J.mod M) _) (b := 0) (fun _ => fin' _)
      ((Line.good_of_from (L := s.J.line l) (a := a + l.deg ((w * L.q) • (L.q : ℚ)⁻¹)) (t := -((9 * (d + 1) * (w * L.q)) • (L.q : ℚ)⁻¹)) pos (reg' ((l.full one_pos).big pos) no)
      (s.Y.up m (w * L.q) (by simp only [map_neg, map_nsmul]; abel))).from full) (full.coords.up (zero_mem _) (6 * (d + 1) * (w * L.q)))]
    exact L.sum_eq s.i (Line.good_of_from (a := a) (t := 0) pos (reg _ no) (s.Y.up m (9 * (d + 1) * (w * L.q)) (by rw [map_zero]; abel))) fin
  exact s.base_near f onto (by rwa [L.deg_eq])

end Setup
end Lens
end FormsAsCovers.Summit.Products.Spans
