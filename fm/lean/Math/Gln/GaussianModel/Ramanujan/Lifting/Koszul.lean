import Gln.GaussianModel.Ramanujan.Lifting.NineLemma
import Gln.GaussianModel.Ramanujan.Sheaf.LinearFormulas
import Gln.GaussianModel.Ramanujan.Variety.Koszul.GradedComplex

noncomputable section

namespace RamanujanBound.Lift
open CategoryTheory Limits Variety Finset

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type} [SmallCategory C] [Abelian C] {R : Type} [Ring R] (U : C ⥤ ModuleCat.{0} R) [U.Additive]

theorem exact_iff_function {A B D : ModuleCat.{0} R} {f : A ⟶ B} {g : B ⟶ D} : Exact f g ↔ Function.Exact f g :=
  ⟨fun h => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 h.2, fun h =>
    ⟨by ext x; exact h.apply_apply_eq_zero x, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h⟩⟩

theorem map_desc {ι : Type} [Fintype ι] {A : ι → C} {B : C} (f : ∀ i, A i ⟶ B) (w) :
    U.map (biproduct.desc f) w = ∑ i, U.map (f i) (sumEquiv U A w i) := by
  rw [biproduct.desc_eq]; simp; rfl

variable {k : Type} [CommRing k] {P : Variety k} (E : P.Sheaf C) {σ : Type} [Fintype σ] [LinearOrder σ] (s : σ → P.Form) (g : P.G)

structure Realises (M : P.Mod) (δ : P.G) where
  φ (a) : U.obj (E.obj a) →+ M
  injective (a) : Function.Injective (φ a)
  mem_iff {a m} : m ∈ M.deg (δ + a) ↔ ∃ n, φ a n = m
  act {a b x} : x ∈ P.deg (b - a) → ∀ n, φ b (U.map (E.act a b x) n) = x • φ a n

def realises : Realises U E (E.mod U) 0 := ⟨E.of U, E.of_injective U, by simp only [zero_add, E.mem_deg, implies_true], E.of_act U⟩

def Tail (M : P.Mod) (p m : ℕ) : Prop :=
  (∀ c, M.Cochain s p g c → Koszul.d (fun j => (s j).val) c = 0 → c = 0) ∧ ∀ j < m, M.KoszulExact s (p + j + 1) g

abbrev koszul (p : ℕ) : C := ⨁ fun T : {T : Finset σ // #T = p} => E.obj (g + ∑ i ∈ T.1, (s i).deg)

def koszulD (p : ℕ) : koszul E s g p ⟶ koszul E s g (p + 1) := biproduct.matrix fun T V => E.act _ _ (Koszul.coef (fun j => (s j).val) V T)

omit [Fintype σ] in
theorem coef_mem (V T : Finset σ) : Koszul.coef (fun j => (s j).val) V T ∈ P.deg (g + ∑ i ∈ V, (s i).deg - (g + ∑ i ∈ T, (s i).deg)) :=
  sum_mem fun i m => by
    split_ifs with h
    · exact zsmul_mem (by simpa [← h, m] using (s i).mem) _
    · exact zero_mem _

namespace Realises
variable {U E} {M : P.Mod} {δ : P.G} (r : Realises U E M δ)

def cochain (p : ℕ) : U.obj (koszul E s g p) →+ Finset σ → M :=
  (M.pad s p).toAddMonoidHom.comp (.mk' (fun w T => r.φ _ (sumEquiv U _ w T)) fun _ _ => by ext; simp)

variable {s g} {p : ℕ}

omit [LinearOrder σ] in
theorem cochain_val (w) (T : {T : Finset σ // #T = p}) : r.cochain s g p w T = r.φ _ (sumEquiv U _ w T) := M.pad_val ..

omit [LinearOrder σ] in
theorem cochain_injective : Function.Injective (r.cochain s g p) := fun _ _ h =>
  (sumEquiv U _).injective (funext fun T => r.injective _ (by rw [← cochain_val, h, cochain_val]))

omit [LinearOrder σ] in
theorem cochain_iff {c} : M.Cochain s p (δ + g) c ↔ ∃ w, r.cochain s g p w = c := by
  refine ⟨fun h => ?_, fun ⟨w, h⟩ => h ▸ Mod.mem_koszul.1 (Mod.mem_pi.2 fun T => M.mem_of_eq (r.mem_iff.2 ⟨_, rfl⟩) (add_assoc ..).symm)⟩
  choose n e using fun T : {T : Finset σ // #T = p} => r.mem_iff.1 (M.mem_of_eq (h.mem T) (add_assoc ..))
  exact ⟨(sumEquiv U _).symm n, by simpa [cochain, e] using Mod.pad_restrict (s := s) h.zero⟩

theorem cochain_d (w) : r.cochain s g (p + 1) (U.map (koszulD E s g p) w) = Koszul.d (fun j => (s j).val) (r.cochain s g p w) := by
  have h := r.cochain_iff.2 ⟨w, rfl⟩
  ext V
  by_cases e : #V = p + 1
  · rw [r.cochain_val _ ⟨V, e⟩, koszulD, sumEquiv_matrix, map_sum, Koszul.d_eq_sum]
    refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun T n => by rw [h.zero T (by simpa using n), smul_zero]) fun T => ?_
    rw [r.act (coef_mem ..), cochain_val]
  · rw [h.d.zero V e, (r.cochain_iff.2 ⟨_, rfl⟩).zero V e]

include r

theorem koszulD_koszulD (w) : U.map (koszulD E s g (p + 1)) (U.map (koszulD E s g p) w) = 0 :=
  r.cochain_injective (by rw [cochain_d, cochain_d, Koszul.d_d, map_zero])

theorem resolves_iff {m : ℕ} :
    Resolves m (X := fun j => U.obj (koszul E s g (p + j))) (fun j => U.map (koszulD E s g (p + j))) ↔ Tail s (δ + g) M p m := by
  have z {p} (w) : r.cochain s g p w = 0 ↔ w = 0 := map_eq_zero_iff _ r.cochain_injective
  refine and_congr ((ModuleCat.mono_iff_injective (U.map (koszulD E s g p))).trans ?_) (forall₂_congr fun j _ =>
    (exact_iff_function (f := U.map (koszulD E s g (p + j))) (g := U.map (koszulD E s g (p + j + 1)))).trans ⟨fun h c hc e => ?_, fun h w => ?_⟩)
  · simp only [injective_iff_map_eq_zero, r.cochain_iff, forall_exists_index, forall_apply_eq_imp_iff, ← cochain_d, z]
  · obtain ⟨w, rfl⟩ := r.cochain_iff.1 hc
    obtain ⟨v, rfl⟩ := (h w).1 (by rwa [← cochain_d, z] at e)
    exact ⟨_, (r.cochain_d v).symm⟩
  · refine ⟨fun e => ?_, fun ⟨v, e⟩ => e ▸ r.koszulD_koszulD v⟩
    obtain e | ⟨q, b, hq, hb, e⟩ := h.cases (r.cochain_iff.2 ⟨w, rfl⟩) (by rwa [← cochain_d, z])
    · exact ⟨0, by rw [(z w).1 e, map_zero]⟩
    obtain rfl : q = p + j := by omega
    obtain ⟨v, rfl⟩ := r.cochain_iff.1 hb
    exact ⟨v, r.cochain_injective ((r.cochain_d v).trans e)⟩

end Realises

theorem koszulD_comp (p : ℕ) : koszulD E s g p ≫ koszulD E s g (p + 1) = 0 :=
  (FreydMitchellEmbedding C).map_injective (by ext w; simpa using (realises (FreydMitchellEmbedding C) E).koszulD_koszulD w)

end RamanujanBound.Lift
