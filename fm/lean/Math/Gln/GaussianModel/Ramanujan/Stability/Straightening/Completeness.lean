import Gln.GaussianModel.Ramanujan.Stability.Straightening.Telescope
import Gln.GaussianModel.Ramanujan.Module.Large.Defs

noncomputable section
namespace RamanujanBound.Straightening
open CategoryTheory Limits Pretriangulated Axes Axes.Large Filter Topology
open scoped ENNReal

theorem exists_dependent_chain {α : ℕ → Type*} {P : ∀ n, α n → α (n + 1) → Prop} (x : α 0) (h : ∀ n x, ∃ y, P n x y) : ∃ s : ∀ n, α n, ∀ n, P n (s n) (s (n + 1)) := by
  choose f h using h
  exact ⟨fun n => Nat.rec x f n, fun _ => h ..⟩

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y X' Y' C L : 𝔸.Large R} {A : ℕ → 𝔸.Large R}

local instance : HasBinaryBiproducts (GradedComplex 𝒜 R) := .of_hasBinaryProducts

def coneHomologyLength (f : X ⟶ Y) (a : G) (j : ℤ) : ℝ≥0∞ := hl (IsTri.cone f).choose a j

theorem coneHomologyLength_eq {f : X ⟶ Y} {g : Y ⟶ C} (t : IsTri f g) (a j) : coneHomologyLength f a j = C.hl a j :=
  cohomologyLength_congr₂ ((IsTri.cone f).choose_spec.choose_spec.cone_unique t).choose a j

theorem coneHomologyLength_congr {f : X ⟶ Y} {f' : X' ⟶ Y'} {e : X ≅ X'} {e' : Y ≅ Y'} (h : f ≫ e'.hom = e.hom ≫ f') (a j) : coneHomologyLength f' a j = coneHomologyLength f a j := by
  obtain ⟨C, g, t⟩ := IsTri.cone f
  rw [coneHomologyLength_eq t, coneHomologyLength_eq (t.of_iso (g' := e'.inv ≫ g) e e' (.refl _) h)]

theorem coneHomologyLength_Qh {K K' : GradedHomotopyCategory 𝒜 R} (φ : K ⟶ K') (a j) :
    coneHomologyLength ((𝔸.LargeLocalisation R).map φ) a j = cokerLen ((𝔸.H R a j).map φ) + kerLen ((𝔸.H R a (j + 1)).map φ) := by
  obtain ⟨W, e, g, t⟩ := distinguished_cocone_triangle₁ φ
  have t₁ := rot_of_distTriang _ t
  have u : IsTri φ g := isTri_of_mem t₁
  have v : IsTri g (-e⟦1⟧') := isTri_of_mem (rot_of_distTriang _ t₁)
  have x : ((𝔸.H R a (j + 1)).map e).hom.range = ((𝔸.H R a (j + 1)).map φ).hom.ker := ((𝔸.H R a _).map_distinguished_exact _ t).moduleCat_range_eq_ker
  have y : ((𝔸.H R a j).map φ).hom.range = ((𝔸.H R a j).map g).hom.ker := ((𝔸.H R a _).map_distinguished_exact _ t₁).moduleCat_range_eq_ker
  rw [coneHomologyLength_eq (u.map _), cohomologyLength_eq_hrank_add (v.map _), Functor.map_neg, hrank_neg,
    hrank_congr (f := (𝔸.LargeLocalisation R).map (e⟦1⟧')) (g := ((𝔸.LargeLocalisation R).map e)⟦1⟧') (((𝔸.LargeLocalisation R).commShiftIso (1 : ℤ)).app _) (((𝔸.LargeLocalisation R).commShiftIso (1 : ℤ)).app _)
      (Functor.commShiftIso_hom_naturality ..), hrank_shift, hrank_largeLocalisation_map, hrank_largeLocalisation_map, kerLen, cokerLen, ← x, y, moduleLength_congr (LinearMap.quotKerEquivRange _)]
  rfl

theorem coneHomologyLength_Q {K K' : GradedComplex 𝒜 R} (φ : K ⟶ K') (a j) :
    coneHomologyLength ((𝔸.Q R).map φ) a j = cokerLen ((𝔸.ComplexHypercohomology R a j).map φ) + kerLen ((𝔸.ComplexHypercohomology R a (j + 1)).map φ) := coneHomologyLength_Qh ..

theorem coneHomologyLength_colimit {f : ∀ n, A n ⟶ A (n + 1)} {i : ∀ n, A n ⟶ L} (h : IsHocolim f i) (n a j) :
    coneHomologyLength (i n) a j ≤ ∑' k, coneHomologyLength (f (n + k)) a j := by
  obtain ⟨s, c⟩ := exists_dependent_chain (α := fun n => (K : GradedComplex 𝒜 R) × ((𝔸.Q R).obj K ≅ A n))
    (P := fun n x y => ∃ φ, (𝔸.Q R).map φ ≫ y.2.hom = x.2.hom ≫ f n) ⟨_, eqToIso (exists_Q _).choose_spec⟩ fun n x => by
      have e := eqToIso (exists_Q (A (n + 1))).choose_spec
      obtain ⟨P, u, s, _, c, -⟩ := exists_left_fraction (x.2.hom ≫ f n ≫ e.inv)
      exact ⟨⟨P, (asIso ((𝔸.Q R).map s)).symm ≪≫ e⟩, u, by rw [← c]; simp⟩
  choose φ c using c
  obtain ⟨_, _, _, t, t'⟩ := cone_sumMap (K := fun n => (s n).1) (𝔸.Q R) (fun n => (s n).2) c h n
  rw [coneHomologyLength_eq t, ← coneHomologyLength_eq t', coneHomologyLength_Q]
  simp only [fun k => coneHomologyLength_congr (c k), coneHomologyLength_Q, ENNReal.tsum_add]
  exact add_le_add (cokerLen_sumMap ..) (kerLen_sumMap ..)

theorem coneHomologyLength_limit {f : ∀ n, A (n + 1) ⟶ A n} {p : ∀ n, L ⟶ A n} (h : IsHomotopyLimit f p) (n a j) :
    coneHomologyLength (p n) a j ≤ 2 * ∑' k, coneHomologyLength (f (n + k)) a j := by
  obtain ⟨s, c⟩ := exists_dependent_chain (α := fun n => (K : GradedComplex 𝒜 R) × ((𝔸.Q R).obj K ≅ A n))
    (P := fun n x y => ∃ φ, (𝔸.Q R).map φ ≫ x.2.hom = y.2.hom ≫ f n) ⟨_, eqToIso (exists_Q _).choose_spec⟩ fun n x => by
      have e := eqToIso (exists_Q (A (n + 1))).choose_spec
      obtain ⟨P, u, s, _, c⟩ := exists_right_fraction (e.hom ≫ f n ≫ x.2.inv)
      exact ⟨⟨P, asIso ((𝔸.Q R).map s) ≪≫ e⟩, u, by rw [← c]; simp⟩
  choose φ c using c
  obtain ⟨K, e, φ, c, k⟩ : ∃ (K : ℕ → GradedComplex 𝒜 R) (e : ∀ n, (𝔸.Q R).obj (K n) ≅ A n) (φ : ∀ n, K (n + 1) ⟶ K n),
      (∀ n, (𝔸.Q R).map (φ n) ≫ (e n).hom = (e (n + 1)).hom ≫ f n) ∧ ∀ n a, 𝔸.Saturated (K n) a :=
    let E : 𝔸.Q R ≅ 𝔸.cech R ⋙ 𝔸.Q R := NatIso.ofComponents (fun K => asIso ((𝔸.Q R).map ((𝔸.toCech R).app K)))
      fun f => (Functor.whiskerRight (𝔸.toCech R) (𝔸.Q R)).naturality f
    ⟨fun n => (𝔸.cech R).obj (s n).1, fun n => E.symm.app _ ≪≫ (s n).2, fun n => (𝔸.cech R).map (φ n),
      fun n => (E.inv.naturality_assoc (φ n) _).trans ((_ ≫= c n).trans (Category.assoc ..).symm), fun _ => 𝔸.saturated_cech _⟩
  have := preservesLimit_Q _ _ K k
  have := 𝔸.preservesLimit_HC R K k a
  obtain ⟨_, _, _, t, t'⟩ := cone_prodMap (𝔸.Q R) e c h n
  rw [coneHomologyLength_eq t, ← coneHomologyLength_eq t', coneHomologyLength_Q]
  simp only [fun k => coneHomologyLength_congr (c k), coneHomologyLength_Q, ENNReal.tsum_add, mul_add]
  exact add_le_add (len_prodMap ..).2 ((len_prodMap ..).1.trans (le_mul_of_one_le_left' one_le_two))

def Within (N : ℕ) (X : 𝔸.Large R) : Prop := ∀ j : ℤ, N < |j| → ∀ n ≤ r, X.hl (n • 𝔸.h) j = 0

theorem tendsto_coneSize {A' S T : ℕ → 𝔸.Large R} {f : ∀ n, A n ⟶ A' n} {g : ∀ n, S n ⟶ T n} {N : ℕ} (b : ∀ n, Within N (A n)) (b' : ∀ n, Within N (A' n))
    (s : ∑' n, coneSize (f n) ≠ ∞) (h : ∀ n a j, coneHomologyLength (g n) a j ≤ 2 * ∑' k, coneHomologyLength (f (n + k)) a j) : Tendsto (fun n => coneSize (g n)) atTop (𝓝 0) := by
  have z (k) (j : ℤ) (l : (N + 1 : ℕ) < |j|) (m) (o : m ≤ r) : coneHomologyLength (f k) (m • 𝔸.h) j = 0 := by
    obtain ⟨_, _, t⟩ := IsTri.cone (f k)
    simpa [coneHomologyLength_eq t, b k (j + 1) (by grind) m o, b' k j (by grind) m o] using cohomologyLength_le_add t.isExt.rot (m • 𝔸.h) j
  have t := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.tendsto_sum_nat_add _ s) (by simp)
  rw [mul_zero] at t
  refine tendsto_nhds_bot_mono' t fun n => ?_
  have e (k) : coneSize (f k) = ∑ m ∈ .range (r + 1), ∑' j, coneHomologyLength (f k) (m • 𝔸.h) j := esize_eq _ (z k)
  refine (esize_eq (N + 1) fun j l m o => show coneHomologyLength (g n) _ _ = 0 by simpa [z _ j l m o] using h n (m • 𝔸.h) j).trans_le ?_
  rw [tsum_congr fun k => (congrArg (fun k => coneSize (f k)) (add_comm k n)).trans (e _), Summable.tsum_finsetSum fun _ _ => ENNReal.summable, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (h n _)

theorem _root_.RamanujanBound.Axes.milnor (ρ : Slicing (𝔸.Mod R))
    (h : ∀ a b, ∃ N : ℕ, ∀ E, ρ.Between a b E → ∀ j : ℤ, N < |j| → ∀ n ≤ r, E.obj.hl (n • 𝔸.h) j = 0) : ρ.Milnor := by
  constructor <;> rintro A f L i ⟨a, b, k⟩ s t <;> obtain ⟨N, h⟩ := h a b <;> have h (n) := h _ ⟨(k n).1, (k n).2⟩
  · exact tendsto_coneSize h (fun _ => h _) s fun n a j => (coneHomologyLength_colimit t n a j).trans (le_mul_of_one_le_left' one_le_two)
  · exact tendsto_coneSize (fun _ => h _) h s (coneHomologyLength_limit t)

end RamanujanBound.Straightening
