import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.Defs
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorAlongGraph
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal

variable [SteinbergRankThree.Datum] {σ : Scale} {P Q X : Type} [Leaf P] [Leaf Q] [Leaf X] {𝕜 : Coef}

variable (P Q) in
structure Slot where
  get : P → Q
  set : P → Q → P
  isFn_get : IsFn ⊥ get
  isFn_set : IsFn ⊥ fun p : P × Q => set p.1 p.2
  get_set (z y) : get (set z y) = y
  set_get (z) : set z (get z) = z
  get_mem {R z} : z ∈ region P R → get z ∈ region Q R
  set_mem {R z y} : z ∈ region P R → y ∈ region Q R → set z y ∈ region P R

namespace Slot

@[simps] def pi {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι) : Slot (ι → Q) Q where
  get z := z a
  set z y := update z a y
  isFn_get := isFn_apply a
  isFn_set := isFn_update isFn_fst isFn_snd
  get_set := by simp
  set_get := by simp
  get_mem h := mem_region_pi.1 h a
  set_mem h k := update_mem_region h k

@[simps] def comp (S : Slot P Q) (T : Slot Q X) : Slot P X where
  get z := T.get (S.get z)
  set z y := S.set z (T.set (S.get z) y)
  isFn_get := T.isFn_get.comp S.isFn_get
  isFn_set := S.isFn_set.comp (f := fun p : P × X => (p.1, T.set (S.get p.1) p.2))
    (isFn_fst.prodMk (T.isFn_set.comp (f := fun p : P × X => (S.get p.1, p.2)) ((S.isFn_get.comp isFn_fst).prodMk isFn_snd)))
  get_set := by simp [get_set]
  set_get := by simp [set_get]
  get_mem h := T.get_mem (S.get_mem h)
  set_mem h k := S.set_mem h (T.set_mem (S.get_mem h) k)

variable (S : Slot P Q) {φ : P → Q} {θ : P → ℝ≥0} {f : P → Cl}

def poly (n : ℕ) (φ : P → Q) (f : P → Cl) (z : P) : Cl := taylorPoly n (φ z) (fun y => f (S.set z y)) (S.get z)

theorem eventually_slice (h : IsFn 𝕜 f) (z) : ∀ᶠ 𝕜 : Coef in atTop, IsFn 𝕜 fun y => f (S.set z y) := by
  filter_upwards [eventually_ge_atTop 𝕜, Coef.eventually_has z] with _ l k
  exact (h.mono l).comp ((S.isFn_set.mono bot_le).comp (f := fun y => (z, y)) ((isFn_point k).prodMk isFn_id))

theorem isLinear (h : IsFn 𝕜 φ) (n) : IsLinear 𝕜 (S.poly n φ) where
  isFn {f} k := .sum fun d _ => (isFn_coeff_taylor (F := fun z y => f (S.set z y)) (k.comp (S.isFn_set.mono bot_le)) h d.1).mul
    (.prod fun v _ => (((isFn_coord v).comp (S.isFn_get.mono bot_le)).sub ((isFn_coord v).comp h)).pow _)
  add u v := funext fun z =>
    let ⟨_, l, u, v⟩ := ((Coef.eventually_has (φ z)).and ((S.eventually_slice u z).and (S.eventually_slice v z))).exists
    congrFun ((isLinear_taylorPoly l n).add u v) _
  smul {c _} _ u := funext fun z =>
    let ⟨_, l, m, u⟩ := ((Coef.eventually_has (φ z)).and ((Coef.eventually_mem c).and (S.eventually_slice u z))).exists
    congrFun ((isLinear_taylorPoly l n).smul m u) _

theorem isOper {n : σ → ℕ} (c : IsCount n) (h : IsFn 𝕜 φ) : IsOper fun i => S.poly (n i) φ := by
  refine ⟨⟨𝕜, .of_forall fun _ _ l => S.isLinear (h.mono l) _⟩, fun R => ?_⟩
  obtain ⟨R', l⟩ := h.exists_mapsTo R
  refine ⟨R ⊔ R', (c.pow_le_size (ℓ ^ (2 * (R ⊔ R') + 1))).imp fun t h => h.mono fun i h 𝕜 f k z m => ?_⟩
  obtain ⟨F, u⟩ := (S.eventually_slice k.1 z).exists
  have q := region_mono (le_sup_left (b := R')) m
  exact (taylorPoly_le (B := 1) ⟨u, fun y l => k.2 _ (S.set_mem q l)⟩ (region_mono le_sup_right (l m)) (S.get_mem q) _).trans (by simpa)

structure IsAxis (φ : P → Q) (θ : P → ℝ≥0) : Prop where
  isFn : ∃ 𝕜, IsFn 𝕜 φ
  indep (z y) : φ (S.set z y) = φ z
  le_one (z) : θ z ≤ 1
  compare (R) : ∃ C : ℝ≥0, ∀ z ∈ region P R, θ z ≤ C * ‖coord (S.get z) - coord (φ z)‖₊ ∧ ‖coord (S.get z) - coord (φ z)‖₊ ≤ C * θ z

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {H : Type} [TopologicalSpace H] [MeasureSpace H]

def along (L : Cuts K P H) (φ : P → Q) (t : ℝ) : L.End := L.app fun i => S.poly (expo t i) φ

theorem _root_.SteinbergForms.Lam.isWeight_of_le_one {ρ : σ → P → ℝ≥0} (h : ∀ i z, ρ i z ≤ 1) : IsWeight fun i (_ : H) => ρ i :=
  ⟨fun _ => .const _, fun _ _ => ⟨0, .of_forall fun i z _ => by simpa using h i z⟩⟩

namespace IsAxis
variable {S} [OpensMeasurableSpace H] {L : Cuts K P H} {s : L.Fun} {ρ : σ → H → P → ℝ≥0} {t u : ℝ} (h : S.IsAxis φ θ)
include h

theorem isOper (t) : IsOper fun i : σ => S.poly (expo t i) φ := S.isOper (.expo t) h.isFn.choose_spec

omit [OpensMeasurableSpace H] in
theorem only_along (Z t s) : L.only Z (S.along L φ t s) = S.along L φ t (L.only Z s) := only_app Z (h.isOper t) s

theorem sub_along (l : s ∈ L.vanish ρ) (b : IsWeight ρ) (e : ∀ i g z y, ρ i g (S.set z y) = ρ i g z) (t) :
    s - S.along L φ t s ∈ L.vanish fun i g z => θ z ^ expo t i * ρ i g z := by
  obtain ⟨τ, a, l⟩ := l
  have this (R : ℕ) : ∃ R' c, ∀ᶠ i in σ.𝒰, ∀ g ∈ L.window, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region _ R') fun z => τ i g z * ρ i g z, ∀ z ∈ region _ R,
      ‖f z - S.poly (expo t i) φ f z‖₊ ≤ size c i * (θ z ^ expo t i * ρ i g z) := by
    obtain ⟨R₁, r₁⟩ := h.isFn.choose_spec.exists_mapsTo R
    obtain ⟨C, k⟩ := h.compare R
    obtain ⟨c, a⟩ := (a.eventually_le (R ⊔ R₁) L.bounded).exists
    obtain ⟨d, b⟩ := (IsCount.expo (σ := σ) t).pow_le_size (ℓ ^ (R ⊔ R₁ + 1) * C)
    refine ⟨R ⊔ R₁, c + d, ?_⟩
    filter_upwards [a, b] with i a b g w 𝕜 f m z r
    have q : z ∈ region _ (R ⊔ R₁) := region_mono le_sup_left r
    obtain ⟨F, u⟩ := (S.eventually_slice m.1 z).exists
    have := sub_taylorPoly_le (B := size c i * ρ i g z) ⟨u, fun y l => (m.2 _ (S.set_mem q l)).trans
      (mul_le_mul' (a g (subset_closure w) _ (S.set_mem q l)) (e ..).le)⟩ (region_mono le_sup_right (r₁ r)) (S.get_mem q) (expo t i)
    simp only [set_get] at this
    grw [poly, this, (k z r).2, size_add, ← b]; exact le_of_eq (by ring)
  choose R' c k using this
  have o := h.isOper (σ := σ) t
  refine ⟨stair c, (isMetric_stair c).1, ?_⟩
  rw [show s - S.along L φ t s = L.app (fun i f => f - S.poly (expo t i) φ f) s by simp [Jets.app_sub .id o, along]]
  refine l.app (a.mul b) (IsOper.id.sub o) (.of_forall fun 𝕜 R ε p => ⟨(Finset.Iic R).sup R', ?_⟩)
  filter_upwards [(Finset.Iic R).eventually_all.2 fun R _ => k R] with i k g w f m z r
  have r := Finset.mem_Iic.2 (level_le.2 r)
  exact le_mul_of_one_le_of_le (by simp [p.le]) (k _ r g w 𝕜 f (Sec_mono (region_mono (Finset.le_sup r)) (fun _ _ => le_rfl) m) z (level_le.1 le_rfl))

theorem sub_along_mem (e : L.only .univ s = s) (t) : s - S.along L φ t s ∈ L.vanishTo θ t := by
  simpa [vanishTo] using h.sub_along (mem_vanish_one.2 e) (.const 1) (by simp) t

theorem along_mem (l : s ∈ L.vanish ρ) (b : IsWeight ρ) (e : ∀ i g z y, ρ i g (S.set z y) = ρ i g z) (t) : S.along L φ t s ∈ L.vanish ρ :=
  sub_sub_cancel s (S.along L φ t s) ▸ sub_mem l
    (vanish_mono (.of_forall fun _ _ z => mul_le_of_le_one_left' (pow_le_one' (h.le_one z) _)) (h.sub_along l b e t))

theorem along_mem_vanishTo {η : P → ℝ≥0} (l : s ∈ L.vanishTo η u) (b : ∀ z, η z ≤ 1) (e : ∀ z y, η (S.set z y) = η z) (t) : S.along L φ t s ∈ L.vanishTo η u :=
  h.along_mem l (isWeight_of_le_one fun _ z => pow_le_one' (b z) _) (by simp [e]) t

theorem along_eq_zero (l : s ∈ L.vanishTo θ u) (le : t ≤ u) : S.along L φ t s = 0 := by
  obtain ⟨τ, w, l⟩ := vanishTo_anti h.le_one le l
  refine Le.eq_zero (l.app (w.mul (isWeight_of_le_one fun _ z => pow_le_one' (h.le_one z) _)) (h.isOper t) (.of_forall fun 𝕜 R ε _ => ?_))
  obtain ⟨R₁, a⟩ := h.isFn.choose_spec.exists_mapsTo R
  obtain ⟨C, k⟩ := h.compare (R ⊔ R₁)
  obtain ⟨c, l⟩ := (w.eventually_le (R ⊔ R₁) L.bounded).exists
  refine ⟨R ⊔ R₁, l.mono fun i l g w f s z m => ?_⟩
  obtain ⟨_, e⟩ := (S.eventually_slice s.1 z).exists
  obtain ⟨r, p, b⟩ := exists_radius (φ z)
  rw [poly, taylorPoly_eq_zero_of_le (B := size c i * C ^ expo t i) e p fun y q => ?_]; simp
  have y := S.set_mem (region_mono le_sup_left m) (disc_subset_region (region_mono (le_sup_right (a := R)) (a m)) b q)
  grw [s.2 _ y]; dsimp only
  grw [l g (subset_closure w) _ y, (k _ y).1, h.indep, get_set, mul_pow, mul_assoc]

theorem mem_iff (e : L.only .univ s = s) : s ∈ L.vanishTo θ t ↔ S.along L φ t s = 0 :=
  ⟨(h.along_eq_zero · le_rfl), fun k => by simpa [k] using h.sub_along_mem e t⟩

theorem mem_sup_iff {M : L.Sub} (k : ∀ s ∈ M, S.along L φ t s ∈ M) (e : L.only .univ s = s) : s ∈ L.vanishTo θ t ⊔ M ↔ S.along L φ t s ∈ M := by
  refine ⟨fun m => ?_, fun m => Submodule.mem_sup.2 ⟨_, h.sub_along_mem e t, _, m, sub_add_cancel ..⟩⟩
  obtain ⟨x, a, y, b, rfl⟩ := Submodule.mem_sup.1 m
  simpa [h.along_eq_zero a le_rfl] using k y b

end IsAxis
end Slot
end SteinbergForms.Lam
