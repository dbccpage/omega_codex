import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Charts
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.FiltrationSums
namespace FormsAsCovers.Blur.Equation
open Grand GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Filter Topology MeasureTheory Diagonal Skoda
open QuaternionForms hiding red ulim Profile
open Hodge (height)
open Grand.Variety (late Consts)

abbrev HasOrder {E : Type} [VField E] (s : ℝ) (a : E) : Prop := QuaternionForms.Within s s a

structure Size (n : ℕ) [HasField n] where
  exp : ℕ
  ne_zero : exp ≠ 0
  toFun : Chain n → ℝ
  nonneg (c : Chain n) : 0 ≤ toFun c
  lower {c : Chain n} : Hodge.IsGeneric c → height exp c ≤ 2 * toFun c
  upper : ∃ C ≥ 1, ∀ c, Hodge.IsGeneric c → toFun c ≤ C * height exp c

instance {n : ℕ} [HasField n] : CoeFun (Size n) fun _ => Chain n → ℝ := ⟨Size.toFun⟩

theorem Size.exists_le {n : ℕ} [HasField n] (a : Size n) : ∃ C ≥ 1, ∀ {c w} (g : Label n), Hodge.IsGeneric c → 0 ≤ w →
    height a.exp (g.1⁻¹ • c) ≤ w * height a.exp c → a (g.1⁻¹ • c) ≤ C * w * a c :=
  have ⟨C, p, l⟩ := a.upper
  ⟨2 * C, by linarith, fun g gen q k => by grw [l _ (gen.smul (inv_mem g.2.1)), k, a.lower gen]; linarith⟩

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n) (𝓖 : Setting L n) (a : Size n) (𝔾 : Subgroup (Label n))

structure IsTranslation (g g' : Label n) (φ : S.F →ₒ S.F) (m : ℝ → S.R) : Prop where
  lifts : S.Lifts φ (Sht.act _ g.1) (Sht.act _ g'.1)
  symmetry : IsSymmetry S φ
  scalar (γ : 𝔖) (t : ℝ) : γ • m t = m t
  unit (t : ℝ) : IsUnit (m t)
  deg {t : ℝ} {s : S.R} : 0 ≤ t → Deg S (t, t) s → Deg S (t, t) (m t * UltraPower.map late φ s)
  order {P : Places S 𝓖} {c c'} : IsChainAt P S.y c → IsChainAt P S.x c' → ∀ t ≥ 0, ∀ᵐ x ∂P.μ,
    HasOrder (t * (a (g.1⁻¹ • c x) + a (g'.1⁻¹ • c' x) - (a (c x) + a (c' x)))) (P.val x (m t))

def Halves : Prop := ∀ w > 0, ∃ T : Set (Label n), T.Finite ∧ T ⊆ 𝔾 ∧ ∀ c c' : Chain n, Hodge.IsGeneric c → Hodge.IsGeneric c' →
  ∃ g ∈ T, a (g.1⁻¹ • c) ≤ w * a c ∧ a (g.1⁻¹ • c') ≤ w * a c'

structure IsHodge : Prop where
  halves : Halves a 𝔾
  generic {P : Places S 𝓖} {j c} : j ∈ [S.y, S.x] → IsChainAt P j c → ∀ᵐ x ∂P.μ, Hodge.IsGeneric (c x)
  poles {P : Places S 𝓖} {c c'} : IsChainAt P S.y c → IsChainAt P S.x c' → ∀ t ≥ 0, ∀ s, Deg S (t, t) s →
    ∀ᵐ x ∂P.μ, (-(t * (a (c x) + a (c' x))) : ℝ) ≤ v (P.val x s)
  act {g g' : Label n} : g ∈ 𝔾 → g' ∈ 𝔾 → ∃ φ m, IsTranslation S 𝓖 a g g' φ m

variable {S 𝓖 a 𝔾} {t : ℝ} {P : Places S 𝓖} {c c' : P.Index → Chain n}

theorem IsTranslation.deg_self {g g' φ m} (h : IsTranslation S 𝓖 a g g' φ m) (p : 0 ≤ t) : Deg S (t, t) (m t) := by
  simpa using h.deg p ((Deg.of_sec S.one_mem).mono ⟨p, p⟩)

omit [NeZero n] in
theorem exists_halves (two : 2 ≤ frank n) : ∃ T : Set (RamanujanBound.Cusp.GA (frank n) (Fld n)), T.Countable ∧ (∀ g ∈ T, g.det = 1) ∧
    ∀ 𝔾 : Subgroup (GL (Fin n) 𝔸), (∀ g ∈ T, resGL n g ∈ 𝔾) → ∀ a, Halves a (𝔾.subgroupOf (Label n)) := by
  choose q T _ _ special halves using fun k : ℕ => Hodge.exists_halving n two (Nat.one_div_pos_of_nat (n := k)) ∅
  refine ⟨⋃ k, T k, Set.countable_iUnion fun k => (T k).countable_toSet, fun g m => (Set.mem_iUnion.1 m).elim fun k m => (special k g m).1, fun 𝔾 mem a w p => ?_⟩
  obtain ⟨C, pC, le⟩ := a.exists_le
  obtain ⟨k, l⟩ := exists_nat_one_div_lt (show 0 < w / C by positivity)
  rw [lt_div_iff₀' (by positivity)] at l
  let label (g : T k) : Label n := ⟨resGL n g, restrictScalarsGL_mem n _, by simp [(special k g g.2).1]⟩
  refine ⟨_, Set.finite_range fun g => (label g)⁻¹,
    Set.range_subset_iff.2 fun g => (𝔾.subgroupOf (Label n)).inv_mem (Subgroup.mem_subgroupOf.2 (mem g.1 (Set.mem_iUnion.2 ⟨k, g.2⟩))), fun c c' x y => ?_⟩
  obtain ⟨g, m, x', y'⟩ := halves k _ a.ne_zero c c' x y
  refine ⟨(label ⟨g, m⟩)⁻¹, ⟨_, rfl⟩, ?_⟩
  have le' {c} (x) := le (c := c) (label ⟨g, m⟩)⁻¹ x (Nat.one_div_pos_of_nat (n := k)).le
  rw [Subgroup.coe_inv, inv_inv] at le' ⊢
  exact ⟨(le' x x').trans (mul_le_mul_of_nonneg_right l.le (a.nonneg _)), (le' y y').trans (mul_le_mul_of_nonneg_right l.le (a.nonneg _))⟩

theorem IsHodge.exists_scalars (h : IsHodge S 𝓖 a 𝔾) (k : IsChainAt P S.y c) (k' : IsChainAt P S.x c') (p : 0 ≤ t) : ∃ M : Set S.R, M.Finite ∧
    (∀ m ∈ M, Deg S (t, t) m ∧ ∀ γ : 𝔖, γ • m = m) ∧ ∀ᵐ x ∂P.μ, ∃ m ∈ M, ∃ s, HasOrder (-s) (P.val x m) ∧
      t * (a (c x) + a (c' x)) ∈ Set.Icc s (2 * s) := by
  obtain ⟨T, fin, sub, halves⟩ := h.halves _ one_half_pos
  have := fin.to_subtype
  choose φ m tr using fun g : T => h.act (sub g.2) (sub g.2)
  refine ⟨_, Set.finite_range (m · t), Set.forall_mem_range.2 fun g => ⟨(tr g).deg_self p, ((tr g).scalar · t)⟩, ?_⟩
  filter_upwards [h.generic (by simp) k, h.generic (by simp) k', ae_all_iff.2 fun g => (tr g).order k k' t p] with x gen gen' order
  obtain ⟨g, mem, l, l'⟩ := halves _ _ gen gen'
  have e := order ⟨g, mem⟩
  refine ⟨_, Set.mem_range_self ⟨g, mem⟩, -_, by rwa [neg_neg], ?_, ?_⟩
  · linear_combination t * (a.nonneg (g.1⁻¹ • c x) + a.nonneg (g.1⁻¹ • c' x))
  linear_combination 2 * t * (l + l')

end FormsAsCovers.Blur.Equation
