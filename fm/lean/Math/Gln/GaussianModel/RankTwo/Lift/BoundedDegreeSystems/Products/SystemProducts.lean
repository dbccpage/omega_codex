import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Products.ProductMembers
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.ExactFrames.Basic
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Transfer.Defs
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Heights.Frames.Degrees

noncomputable section
namespace RankTwoForms.Lift.Join
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

structure ProductParameters where
  (H η ℓ r : ℝ)
  (m n : ℕ)
  V : Bool → Multiset Member
  𝒰 : Set (Set Lattices.Lat)
  two_le : 2 ≤ H
  η_mem : η ∈ Ioc 0 1
  pos : 0 < ℓ
  small : 99 * H * ℓ ≤ (η / (99 * H ^ 4)) ^ 3
  large : 1 ≤ m * ℓ ^ 4

namespace ProductParameters
variable (p : ProductParameters) (O : ℕ → Sys (Fun E) × ℝ) (u : MainLog)

abbrev τ : ℝ := p.ℓ ^ 2 / p.m

abbrev A : ℝ := p.m * p.ℓ ^ 2

abbrev ξ : ℝ := ((p.m : ℝ) ^ 30)⁻¹

def Fine (κ : ℝ) (a : Bool → ℝ) (X : Sys (Fun E)) : Prop := ∀ N : Space 𝓛.K 𝓛.Q.P, N.Valid → 𝓛.Reduces u X N.toSample₂ →
  𝓛.Models p.𝒰 u (p.V true) κ ![a false, a true] p.A p.ξ⁻¹ p.ξ N.toSample₂ ∧ N.Spanned 𝓛.Q.w 𝓛.γ (κ / u.1.exp) (a true * (u.1.exp * a false)) p.ξ

def Cuts (i : Bool) (a : ℝ) (X : Sys (Fun E)) : Prop := ∀ N M : Space 𝓛.K 𝓛.Q.P, N.Valid → M.Valid → 𝓛.Reduces u X N.toSample₂ →
  𝓛.Reduces u (Heights.prod S j (p.V i)) M.toSample₂ → Disjoint N.sites M.sites → ∀ T : Set Site, T.Countable →
    ∃ (U : Set Site) (J : _) (g : ℕ → _) (n : ℕ), U.Countable ∧ Disjoint T U ∧ Spare (N.sites ∪ U) M.sites g ∧ (∀ k, Disjoint T (g k '' M.sites)) ∧
      J ≤ N.source ∧ On (N.sites ∪ U ∪ M.sites) J ∧ (∀ v ∈ 𝓛.means, v.share (N * M).kernel J ≤ p.ℓ ^ 7 * (N * M).rank) ∧
      n * M.rank * p.A ∈ Icc ((1 - p.ℓ ^ 7) * a) a ∧ (1 - p.ℓ ^ 7) * p.ℓ⁻¹ ≤ N.share 𝓛.Q.w (fun _ => p.ℓ⁻¹) (lat (cut g J (.range n) N.source))

structure Good : Prop where
  stretch_mem (i) : stretch u i ∈ Icc (9 * p.H * p.ℓ) p.ℓ⁻¹
  late {g} : g ≤ 9 → 0 < (O g).2 ∧ ∃ a, Degrees S j a (O g).1
  fine {g} (c : Fin g → ℕ) (a : Bool → ℕ) (o : Option Bool) : g ≤ 9 → (∀ h, c h < p.m ^ 2) → (∀ i, a i ∈ Ico 1 (p.m ^ 2)) →
    p.Fine 𝓛 u (O g).2 (fun i => a i * p.τ + if o = some i then p.A else 0)
      ((O g).1 * (∏ h : Fin g, (O h).1 ^ c h) * Heights.prod S j (grid p.τ p.r p.n a + o.elim 0 p.V))
  cuts (i) {k : ℕ} : 0 < k → 2 * k * p.ℓ ^ 3 ≤ 1 → p.Cuts 𝓛 u i (k * p.ℓ ^ 2 + p.τ) ((O 0).1 * Heights.prod S j (rod p.τ p.r p.n i (k * p.m + 1)))

structure Made (F : Amb 𝓛.K 𝓛.Q.P) (X : Space 𝓛.K 𝓛.Q.P) (D : Sys (Fun E)) (a : Bool → ℕ) : Prop where
  valid : X.Valid
  eq : F = { X.amb with deg := F.deg, gen := F.gen, count := F.count }
  reduces : 𝓛.Reduces u (D * Heights.prod S j (grid p.τ p.r p.n a)) X.toSample₂
  near (i) : stretch u i * (a i * p.τ) - F.deg i ∈ Icc 0 (F.count * (10 * p.ℓ))

theorem tiny : 99 * p.H * p.ℓ ≤ 1 ∧ 99 * p.ℓ ≤ 1 := by
  have o : 1 ≤ p.H := by linarith [p.two_le]
  have ⟨_, _⟩ := p.η_mem
  have := p.small.trans (pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by linarith [one_le_pow₀ (n := 4) o]) (by positivity)))
  exact ⟨this, by nlinarith [p.pos]⟩

theorem pow_le (a b : ℕ) (l : b < a := by norm_num) : 99 * p.ℓ ^ a ≤ p.ℓ ^ b := by
  have := pow_le_pow_of_le_one p.pos.le (by linarith [p.tiny.2]) (Nat.add_one_le_of_lt l)
  rw [pow_succ] at this
  linarith [mul_le_mul_of_nonneg_left p.tiny.2 (pow_pos p.pos b).le]

theorem le_mul (k : ℕ) (l : k < 4 := by norm_num) : 99 ≤ p.m * p.ℓ ^ k := by
  linarith [mul_le_mul_of_nonneg_left (p.pow_le 4 k l) p.m.cast_nonneg, p.large]

theorem m_pos : (0 : ℝ) < p.m := by linarith [p.le_mul 0]

theorem τ_mem : p.τ ∈ Ioc 0 (p.ℓ ^ 2) := ⟨div_pos (pow_pos p.pos 2) p.m_pos, div_le_self (sq_nonneg _) (by linarith [p.le_mul 0])⟩

theorem stretch_pos (i) : 0 < stretch u i := by cases i <;> simp [stretch, exp_pos]

variable {𝓛 p O u} {F G : Amb 𝓛.K 𝓛.Q.P} {X Y : Space 𝓛.K 𝓛.Q.P} {D D' : Sys (Fun E)} {a b : Bool → ℕ}

theorem Made.mul (f : p.Made 𝓛 u F X D a) (g : p.Made 𝓛 u G Y D' b) (d : Disjoint F.sites G.sites) : p.Made 𝓛 u (F * G) (X * Y) (D * D') (a + b) := by
  have d : Disjoint X.sites Y.sites := by rwa [f.eq, g.eq] at d
  refine ⟨f.valid.mul g.valid d, by rw [Space.ambient_mul_of_disjoint f.valid g.valid d, f.eq, g.eq]; rfl, ?_, fun i => ?_⟩
  · rw [grid_add, prod_add, mul_mul_mul_comm, Space.toSample_mul f.valid g.valid d]; exact f.reduces.mul g.reduces
  · have ⟨_, _⟩ := f.near i; have ⟨_, _⟩ := g.near i
    simp only [Pi.add_apply, Nat.cast_add, Amb.mul_deg, Amb.mul_count]; constructor <;> linarith

namespace Good
variable (h : p.Good 𝓛 O u)
include h

theorem step_mem (i) : stretch u i * p.ℓ ^ 2 ∈ Ioc 0 p.ℓ := by
  have := p.pos
  exact ⟨mul_pos (stretch_pos u i) (by positivity), (mul_le_mul_of_nonneg_right (h.stretch_mem i).2 (sq_nonneg _)).trans_eq (by field_simp)⟩

theorem across_mem (i) : stretch u i * p.τ ∈ Ioc 0 p.ℓ :=
  ⟨mul_pos (stretch_pos u i) p.τ_mem.1, (mul_le_mul_of_nonneg_left p.τ_mem.2 (stretch_pos u i).le).trans (h.step_mem i).2⟩

theorem exists_length (i) {a : ℝ} (l : 0 ≤ a) : ∃ k : ℕ, stretch u i * (k * p.ℓ ^ 2) - a ∈ Icc p.ℓ (9 * p.ℓ) := by
  have ⟨s, _⟩ := h.step_mem i; have := p.pos
  refine ⟨⌈(a + p.ℓ) / (stretch u i * p.ℓ ^ 2)⌉₊, ?_, ?_⟩
  · linarith [(div_le_iff₀ s).1 (Nat.le_ceil ((a + p.ℓ) / _))]
  · linarith [(lt_div_iff₀ s).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (div_nonneg (by positivity : 0 ≤ a + p.ℓ) s.le)))]

theorem made_basic (f : IsBasic 𝓛 p.ℓ p.r p.m p.n O u F) : F.gen ≤ 9 ∧ F.count = 1 ∧ ∃ X a, p.Made 𝓛 u F X (O F.gen).1 (a + 1) := by
  have := p.pos
  cases f with
  | base v r g =>
    rw [oneDirectional_eq true 0] at r
    exact ⟨g.2, rfl, _, _, v, rfl, r, fun i => by have ⟨_, _⟩ := h.across_mem i; simp; constructor <;> linarith⟩
  | @rod N i k a v r l e =>
    rw [oneDirectional_eq] at r
    refine ⟨by simp, rfl, _, _, v, rfl, r, fun x => ?_⟩
    have ⟨_, _⟩ := h.across_mem x; have ⟨_, _⟩ := e
    have m : (k * p.m + 1) * p.τ = k * p.ℓ ^ 2 + p.τ := by have := p.m_pos; rw [τ]; field_simp
    obtain rfl | n := eq_or_ne x i
    · simp [m, -tsub_le_iff_right]; constructor <;> linarith
    · simp [n]; constructor <;> linarith

theorem made_prod (f : Amb.Prod (IsBasic 𝓛 p.ℓ p.r p.m p.n O u) F) {g} (l : F.gen < g) :
    ∃ (X a : _) (c : Fin g → ℕ), p.Made 𝓛 u F X (∏ k : Fin g, (O k).1 ^ c k) a ∧ ∀ k, c k ≤ F.count := by
  induction f with
  | one => exact ⟨1, 0, 0, ⟨.one, by ext1 <;> simp [lat, funext_iff], by simpa using .one, by simp⟩, by simp⟩
  | of f =>
    obtain ⟨-, c, X, a, m⟩ := h.made_basic f
    exact ⟨X, _, Pi.single ⟨_, l⟩ 1, by simpa [Pi.single_apply] using m, fun k => by rw [c, Pi.single_apply]; split_ifs <;> simp⟩
  | mul _ _ d x y =>
    obtain ⟨X, a, c, m, i⟩ := x (max_lt_iff.1 l).1
    obtain ⟨Y, b, c', m', i'⟩ := y (max_lt_iff.1 l).2
    exact ⟨_, _, c + c', by simpa only [Pi.add_apply, pow_add, Finset.prod_mul_distrib] using m.mul m' d, fun k => add_le_add (i k) (i' k)⟩

theorem generic_le (i) {x : ℝ} (n : 0 ≤ x) (l : stretch u i * x ≤ p.H + 1) : 2 * x * p.ℓ ≤ 1 := by
  have := p.two_le
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right (h.stretch_mem i).1 n]) (by linarith : 0 < p.H)

theorem lt_sq (i) {k : ℕ} (l : stretch u i * (k * p.τ) ≤ p.H + 1) : k < p.m ^ 2 := by
  have m := p.m_pos
  have := h.generic_le i (mul_nonneg k.cast_nonneg p.τ_mem.1.le) l
  rw [τ] at this; field_simp at this; rify
  nlinarith [mul_le_mul_of_nonneg_left (p.le_mul 3) k.cast_nonneg]

theorem exists_fine {T} (t : IsBasic 𝓛 p.ℓ p.r p.m p.n O u T) (f : Amb.Prod (IsBasic 𝓛 p.ℓ p.r p.m p.n O u) F) (l : F.gen < T.gen)
    (d : Disjoint T.sites F.sites) (e : T * F = G) (s : ∀ i, G.deg i ≤ p.H) (n : G.count ≤ p.H) :
    G.gen ≤ 9 ∧ ∃ (X : Space 𝓛.K 𝓛.Q.P) (D : _) (a : Bool → ℝ), X.Valid ∧ G = { X.amb with deg := G.deg, gen := G.gen, count := G.count } ∧
      𝓛.Reduces u D X.toSample₂ ∧ (∀ i, stretch u i * a i - G.deg i ∈ Icc 0 (10 * p.H * p.ℓ)) ∧
      ∀ o : Option Bool, p.Fine 𝓛 u (O G.gen).2 (fun i => a i + if o = some i then p.A else 0) (D * Heights.prod S j (o.elim 0 p.V)) := by
  obtain ⟨g, -, X, a, x⟩ := h.made_basic t
  obtain ⟨Y, b, c, y, k⟩ := h.made_prod f l
  have m := e ▸ x.mul y d
  have near (i) := Icc_subset_Icc_right (by nlinarith [p.pos] : _ ≤ 10 * p.H * p.ℓ) (m.near i)
  have gen : G.gen = T.gen := e ▸ max_eq_left l.le
  refine ⟨gen ▸ g, _, _, _, m.valid, m.eq, m.reduces, near, fun o => ?_⟩
  rw [gen, mul_assoc _ (Heights.prod ..), ← prod_add]
  refine h.fine c _ o g (fun x => ?_) fun i => ⟨by simp; omega, h.lt_sq i (by linarith [(near i).2, s i, p.tiny.1])⟩
  have : c x ≤ G.count := e ▸ le_add_left (k x)
  rify at this ⊢
  nlinarith [p.le_mul 0, mul_le_mul_of_nonneg_left (p.le_mul 1) (by linarith [p.two_le] : 0 ≤ p.H), mul_le_mul_of_nonneg_left p.tiny.1 p.m_pos.le]

end Good
end ProductParameters
end RankTwoForms.Lift.Join
