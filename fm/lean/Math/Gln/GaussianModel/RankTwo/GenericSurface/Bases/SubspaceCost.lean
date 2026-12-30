import Gln.GaussianModel.MaassForms.Variety.Hull.Basic
import Gln.GaussianModel.MaassForms.RichFields.Complement
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section
namespace RankTwoForms.Bases
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {S : Set Site} {U U' Y Y' : Ω.Sub ι} {Λ : ℝ}

theorem rawHull_map_le (l : 0 ≤ Λ) (f : Mat ι κ) : rawHull k Λ (U.map f) (Y.map f) ≤ rawHull k Λ U Y :=
  le_rawHull fun K c => by grw [rawHull_le l (k.map (f := f) c), excess_map_le₃, excess_map_le₃]

theorem rawHull_comap_le (l : 0 ≤ Λ) (f : Mat κ ι) : rawHull k Λ (U.comap f) (Y.comap f) ≤ rawHull k Λ U Y :=
  le_rawHull fun K c => by grw [rawHull_le l (k.comap (f := f) c), excess_comap_le₄, excess_comap_le₄]

structure Probe (k : SubField Ω) (S : Set Site) where
  (N A : Ω.Sub Unit)
  Λ : ℝ
  rich : k.Rich
  nonneg : 0 ≤ Λ
  mem : k N
  onN : On Sᶜ N
  onA : On Sᶜ A

namespace Probe
variable (P : Probe k S)

def cost (U Y : Ω.Sub ι) : ℝ := rawHull k P.Λ (U ⊓ P.N.pow ι) (Y ⊔ P.A.pow ι) - exc U Y * rawHull k P.Λ P.N P.A

theorem cost_functional_add_le (c : k U) (l : U ≤ U') {W} (w : W ≤ U') (e : exc W (Y ⊔ U) = exc U' (Y ⊔ U)) : P.cost U Y + P.cost W (Y ⊔ U) ≤ P.cost U' Y := by
  have a := unnormalisedHull_add_quot (k.inf c (k.pow (κ := ι) P.mem)) P.nonneg (inf_le_inf_right _ l) (Y ⊔ P.A.pow ι)
  have b : rawHull k P.Λ (W ⊓ P.N.pow ι) (Y ⊔ U ⊔ P.A.pow ι) ≤ rawHull k P.Λ (U' ⊓ P.N.pow ι) (Y ⊔ P.A.pow ι ⊔ U ⊓ P.N.pow ι) :=
    unnormalisedHull_mono P.nonneg le_rfl (by gcongr) (by order)
  simp only [cost, e, Hulls.exc_sup_eq_sub_of_le l]; linarith

theorem cost_functional_comap_le (y : On S Y) (f : Mat κ ι) : P.cost ⊤ (Y.comap f) ≤ P.cost (.map f ⊤) Y := by
  refine sub_le_sub (le_trans (unnormalisedHull_mono P.nonneg le_rfl ?_ (comap_sup_pow (On.indep_compl y P.onA) f).le) (rawHull_comap_le P.nonneg f)) ?_
  · exact fun x m => ⟨⟨x, trivial, rfl⟩, pow_le_comap _ f m.2⟩
  · simp [exc, rk_comap]

variable [Complete Ω]

theorem cost_functional_nonneg (y : On S Y) : 0 ≤ P.cost ⊤ Y := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨f, e⟩ : ∃ f : ι → Mat Unit ι, (Finset.univ.sup fun i => .map (f i) ⊤) = (⊤ : Ω.Sub ι) := by
    refine ⟨fun i => .push fun _ => i, top_unique fun x _ => ?_⟩
    rw [← Finset.univ_sum_single x]
    exact sum_mem fun i m => Finset.le_sup (f := fun i => Lin.Sub.map (.push fun _ : Unit => i) (⊤ : Ω.Sub Unit)) m
      ⟨fun _ => x i, trivial, by ext j; by_cases e : i = j <;> simp [e]⟩
  rw [← e]
  induction (Finset.univ : Finset ι) using Finset.cons_induction generalizing Y with
  | empty => simpa [cost, exc] using unnormalisedHull_nonneg P.nonneg
  | cons i s _ ih =>
    grw [Finset.sup_cons, ← P.cost_functional_add_le (k.map k.top) le_sup_left le_sup_right (by simp [exc, sup_assoc, sup_comm, sup_left_comm]),
      ← ih (Class.sup _ y (Class.map _ (Class.top _))), ← P.cost_functional_comap_le y]
    simpa [cost, sup_comm, mul_comm] using le_unnormalisedHull_inf_sup P.rich P.nonneg P.mem k.top P.onN P.onA (Class.top _) (B := Y.comap (f i))
      (by simpa using Class.comap _ y)

theorem cost_defect_comparison (c : k U) (u : On S U) (y : On S Y) : P.cost U Y ≤ P.cost ⊤ Y := by
  linarith [P.cost_functional_add_le (Y := Y) c le_top le_top rfl, P.cost_functional_nonneg (Class.sup _ y u)]

theorem cost_functional_const_nonpos (c : k Y) (y : On S Y) : P.cost ⊤ Y ≤ 0 := by
  have m := isMinimiser P.mem P.nonneg P.A
  have o := on_minimiser (k := k) P.nonneg P.onN P.onA
  generalize minimiser k P.Λ P.N P.A = K at m o
  have e {N A : Ω.Sub Unit} (n : On Sᶜ N) (a : On Sᶜ A) : exc (N.pow ι) (Y ⊔ A.pow ι) ≤ exc ⊤ Y * exc N A := by
    have s := Class.sup _ n a
    exact le_of_le_of_eq (excess_mono₃ (le_sup_of_le_right (le_inf le_top (by gcongr; simp))) (by order)) (exc_pow_sup_inf_pow (X := ⊤)
      (On.indep_compl (Class.top _) s) (On.indep_compl (Class.top _) a) (On.indep_compl y s) (On.indep_compl y a) le_sup_right)
  have := P.nonneg
  grw [cost, rawHull_le P.nonneg (Class.sup _ c (k.pow m.mem)), top_inf_eq, e P.onN o, m.eq,
    show exc (Y ⊔ K.pow ι) (Y ⊔ P.A.pow ι) = exc (K.pow ι) (Y ⊔ P.A.pow ι) by simp [exc, sup_assoc, sup_left_comm], e o P.onA]
  linarith

omit [Complete Ω] in
theorem cost_subspaceFunctional_submodular (y : On S Y) (y' : On S Y') : P.cost ⊤ (Y ⊔ Y') + P.cost ⊤ (Y ⊓ Y') ≤ P.cost ⊤ Y + P.cost ⊤ Y' := by
  have := unnormalisedHull_submodular (k := k) P.nonneg (P.N.pow ι) (Y ⊔ P.A.pow ι) (P.N.pow ι) (Y' ⊔ P.A.pow ι)
  rw [← inf_sup_pow (On.indep_compl y P.onA) (On.indep_compl y' P.onA), ← sup_sup_distrib_right Y, sup_idem, inf_idem] at this
  simp only [cost, top_inf_eq, exc, top_sup_eq]
  linear_combination this + rawHull k P.Λ P.N P.A * rk_sup_add_inf Y Y'

theorem cost_functional_map_le {W : Ω.Sub κ} (y : On S Y) (f : Mat ι κ) (c : k W) (w : On S W) (i : IsCompl (.map f ⊤) W) : P.cost ⊤ (Y.map f) ≤ P.cost ⊤ Y := by
  have o : On S (ker f : Ω.Sub ι) := Class.comap _ (Class.bot _)
  have a := rawHull_map_le (k := k) (U := ⊤ ⊓ P.N.pow ι) (Y := Y ⊔ ker f ⊔ P.A.pow ι) P.nonneg f
  have b := unnormalisedHull_sup_le (k := k) P.nonneg (.map f ⊤ ⊓ P.N.pow κ) (W ⊓ P.N.pow κ) (Y.map f ⊔ P.A.pow κ)
  have e : (Y.map f).comap f = Y ⊔ ker f := comap_map ..
  have l := P.nonneg
  rw [map_inf_pow (On.indep_compl (Class.top _) P.onN)] at a
  rw [← sup_inf_pow (On.indep_compl (Class.map _ (Class.top _)) P.onN) (On.indep_compl w P.onN), i.sup_eq_top] at b
  replace a := (unnormalisedHull_mono (A := Y.map f ⊔ P.A.pow κ) l le_rfl le_rfl
    (map_le_iff.2 (by rw [comap_sup_pow (On.indep_compl (Class.map _ y) P.onA), e]))).trans a
  have d : exc ⊤ (Y.map f) = exc ⊤ (Y ⊔ ker f) + exc W ⊥ := by
    have := rk_sup_add_inf (.map f ⊤) W
    simp [← e, exc, rk_comap, i.sup_eq_top, i.inf_eq_bot, sup_of_le_left (show Y.map f ≤ .map f ⊤ by gcongr; simp)] at this ⊢; linarith
  have : P.cost ⊤ (Y.map f) ≤ P.cost ⊤ (Y ⊔ ker f) + P.cost W ⊥ := by
    simp only [cost, d]
    linarith [unnormalisedHull_mono (k := k) l le_rfl (le_refl (W ⊓ P.N.pow κ)) (sup_le_sup_right (bot_le (a := Y.map f)) (P.A.pow κ))]
  linarith [P.cost_defect_comparison c w (Class.bot _), P.cost_functional_const_nonpos (ι := κ) (Class.bot _) (Class.bot _), P.cost_subspaceFunctional_submodular y o, P.cost_functional_nonneg (Class.inf _ y o),
    P.cost_functional_const_nonpos (Y := ker f) (k.comap (Class.bot _)) o]

theorem cost_subspaceFunctional_eq_hull_sub_hull {U Y : Ω.Sub Unit} (c : k U) (u : On S U) (y : On S Y) :
    P.cost U Y = exc U Y * exc P.N P.A * ((sys P.N P.A * sys U Y).hull k P.Λ - (sys P.N P.A).hull k P.Λ) := by
  have a := Sys.rank_mul_hull (X := sys (U ⊓ P.N) (Y ⊔ P.A)) (Sys.source_mem_sys.2 (k.inf c P.mem)) P.nonneg
  have b := Sys.rank_mul_hull (X := sys P.N P.A) (Sys.source_mem_sys.2 P.mem) P.nonneg
  simp only [Sys.rank_sys, Sys.raw_sys_eq_unnormalisedHull, excess_inf_sup_of_on_compl₂ u y P.onN P.onA] at a b
  rw [mul_comm (sys ..), sys_mul u y P.onN P.onA, cost, pow_unit, pow_unit, ← a, ← b]; ring

def restrict {T} (l : T ⊆ S) : Probe k T := { P with onN := On.mono P.onN (by simpa), onA := On.mono P.onA (by simpa) }

end Probe

variable [Complete Ω] {α : Type*} {E : α → Ω.Sub Unit}

theorem exists_leaves {U Y : Ω.Sub Unit} (r : k.Rich) (c : k U) (f : k.toClass.adjoin (allCopies E) Y) (p : 0 < exc U Y) :
    ∃ (s : Multiset α) (C : ℝ), 0 ≤ C ∧ ∀ M : Sys Ω, M.Over k ⊤ → ∀ Λ ≥ 0, ∀ δ ≥ 0, (∀ a ∈ s, (M * sys ⊤ (E a)).hull k Λ - M.hull k Λ ≤ δ) →
      (M * sys U Y).hull k Λ - M.hull k Λ ≤ C * δ := by
  obtain ⟨s, S, n, y, h⟩ := Class.adjoin_induction (p := fun Y => ∃ (s : Multiset α) (S : Set Site), S.Countable ∧ On S Y ∧ ∀ P : Probe k S, ∀ δ ≥ 0,
      (∀ a ∈ s, (sys P.N P.A * sys ⊤ (E a)).hull k P.Λ - (sys P.N P.A).hull k P.Λ ≤ δ) → P.cost ⊤ Y ≤ s.card * (exc P.N P.A * δ)) f
    (fun Y c => have ⟨S, n, y⟩ := Site.exists_large (eventually_on Y); ⟨0, S, n, y, fun P _ _ _ => by simpa using P.cost_functional_const_nonpos c y⟩)
    (fun a => have ⟨S, n, y⟩ := Site.exists_large (eventually_on (allCopies E a)); ⟨{a.2}, S, n, y, fun P δ z h => by
      have := exc_nonneg P.N P.A; have := exc_nonneg ⊤ (allCopies E a)
      grw [P.cost_subspaceFunctional_eq_hull_sub_hull k.top (Class.top _) y, show sys ⊤ (allCopies E a) = sys ⊤ (E a.2) by simpa using sys_perm a.1 ⊤ (E a.2), h _ (by simp),
        excess_le_rk₂ ⊤]
      simp⟩)
    (fun Y Y' _ _ ⟨s, S, n, y, h⟩ ⟨s', S', n', y', h'⟩ => ⟨s + s', _, n.union n', Class.inf _ (On.inl y) (On.inr y'), fun P δ z l => by
      have a : P.cost ⊤ Y ≤ s.card * (exc P.N P.A * δ) := h (P.restrict Set.subset_union_left) δ z fun a m => l a (by simp [m])
      have b : P.cost ⊤ Y' ≤ s'.card * (exc P.N P.A * δ) := h' (P.restrict Set.subset_union_right) δ z fun a m => l a (by simp [m])
      rw [Multiset.card_add, Nat.cast_add]
      linarith [P.cost_subspaceFunctional_submodular (On.inl y) (On.inr y'), P.cost_functional_nonneg (Class.sup _ (On.inl y) (On.inr y'))]⟩)
    (fun f Y _ ⟨s, S, n, y, h⟩ => by
      obtain ⟨W, c, i⟩ := r.exists_isCompl (Class.map _ (f := f) (Class.top _))
      obtain ⟨S', n', w⟩ := Site.exists_large (eventually_on W)
      exact ⟨s, _, n.union n', Class.map _ (On.inl y), fun P δ z l =>
        (P.cost_functional_map_le (On.inl y) f c (On.inr w) i).trans (h (P.restrict Set.subset_union_left) δ z l)⟩)
    fun f Y _ ⟨s, S, n, y, h⟩ => ⟨s, S, n, Class.comap _ y, fun P δ z l =>
      (P.cost_functional_comap_le y f).trans ((P.cost_defect_comparison (k.map k.top) (Class.map _ (Class.top _)) y).trans (h P δ z l))⟩
  obtain ⟨S', n', u⟩ := Site.exists_large (eventually_on U)
  refine ⟨s, s.card / exc U Y, by positivity, fun M m Λ l δ z H => ?_⟩
  obtain ⟨N, A, T, -, d, a, b, rfl⟩ := M.exists_off (n.union n')
  obtain ⟨m, -, q⟩ := Sys.over_sys.1 m
  let P : Probe k (S ∪ S') := ⟨N, A, Λ, r, l, m, On.compl a d, On.compl b d⟩
  have := (P.cost_defect_comparison c (On.inr u) (On.inl y)).trans (h (P.restrict Set.subset_union_left) δ z H)
  rw [P.cost_subspaceFunctional_eq_hull_sub_hull c (On.inr u) (On.inl y)] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by dsimp [P, Probe.restrict]; field)) (mul_pos p q)

end RankTwoForms.Bases
