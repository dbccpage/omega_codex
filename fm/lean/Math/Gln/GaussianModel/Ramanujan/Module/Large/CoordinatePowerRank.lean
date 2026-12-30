import Gln.GaussianModel.Ramanujan.Module.Large.Koszul

noncomputable section
namespace RamanujanBound.Axes
open CategoryTheory Limits Large
open scoped ENNReal

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r}

section
variable {R : Type} [Ring R] [BigLength R] {E F : 𝔸.Large R} {f : E ⟶ F} {ρ : ℕ → RankFn (𝔸.Large R)} {k l : ℕ} {c : ℝ≥0∞} {ε : ℤ}

variable (ρ) in
def spread (l : ℕ) : RankFn (𝔸.Large R) where
  rk f := ⨆ p : {p : ℕ × ℤ // p.1 ≤ l ∧ |p.2| ≤ l}, (ρ p.1.1).rk ((𝔸.twist R (p.1.2 • 𝔸.h)).map f)
  zero := by simp
  mono h := iSup_mono fun _ => RankFn.mono _ (h.map _)
  ghost t u v := iSup_le fun p => (((ρ _).comap (𝔸.twist R _) (·.map _)).ghost t u v).trans (add_le_add (le_iSup_of_le p le_rfl) (le_iSup_of_le p le_rfl))

theorem spread_le : (spread ρ l).rk f ≤ c ↔ ∀ k (m : ℤ), k ≤ l → |m| ≤ l → (ρ k).rk ((𝔸.twist R (m • 𝔸.h)).map f) ≤ c := by simp [spread]

theorem spread_mono (h : k ≤ l) : (spread ρ k).rk f ≤ (spread ρ l).rk f := spread_le.2 fun _ _ _ _ => spread_le.1 le_rfl _ _ (by omega) (by omega)

theorem spread_twist (n : ℤ) {g} (e : n • 𝔸.h = g) (h : |n| + k ≤ l) : (spread ρ k).rk ((𝔸.twist R g).map f) ≤ (spread ρ l).rk f :=
  spread_le.2 fun i m _ _ => (RankFn.congr _ (Arrow.isoOfNatIso (𝔸.twistAdd R g _ _ (e ▸ (add_smul n m _).symm)) (.mk f))).trans_le
    (spread_le.1 le_rfl i (n + m) (by grind) (by grind))

def Steps (ρ : ℕ → RankFn (𝔸.Large R)) (ε : ℤ) : Prop := ∀ k ⦃E F⦄ (f : E ⟶ F), (ρ k).rk (f⟦ε⟧') ≤ (ρ (k + 1)).rk f

theorem Steps.wide (h : Steps ρ ε) : Steps (spread ρ) ε := fun _ _ _ f => spread_le.2 fun i m _ _ =>
  (RankFn.congr _ (Arrow.isoOfNatIso ((𝔸.twist R _).commShiftIso ε) (.mk f))).trans_le ((h i _).trans (spread_le.1 le_rfl _ m (by omega) (by omega)))

theorem Steps.exists_cone {ε : ℤˣ} (h : Steps ρ ε) (E : 𝔸.Large R) (i) (n : ℕ) : ∃ K, Nil (𝔸.form i) K ∧ (∀ y, Nil y E → Nil y K) ∧
    (spread ρ k).rk (𝟙 E) ≤ (spread ρ (k + n)).rk (E.times (𝔸.cen i ^ n) (n • 𝔸.h)) + (spread ρ (k + n)).rk (𝟙 K) ∧
    ∀ j l, (spread ρ l).rk (K.times (𝔸.cen j ^ (n + n)) ((n + n) • 𝔸.h)) ≤ 2 * (spread ρ (l + n + n + 1)).rk (E.times (𝔸.cen j ^ n) (n • 𝔸.h)) := by
  have tw {k l} {E F : 𝔸.Large R} {f : E ⟶ F} (h : k + n ≤ l) := spread_twist (ρ := ρ) (f := f) (k := k) (l := l) n (natCast_zsmul ..) (by grind)
  have ext {A K A'} (t : IsExt A K A') (a : ∀ x g l, (spread ρ l).rk (times A x g) ≤ (spread ρ (l + n + 1)).rk (E.times x g))
      (a' : ∀ x g l, (spread ρ l).rk (times A' x g) ≤ (spread ρ (l + n + 1)).rk (E.times x g)) j l :
      (spread ρ l).rk (K.times (𝔸.cen j ^ (n + n)) ((n + n) • 𝔸.h)) ≤ 2 * (spread ρ (l + n + n + 1)).rk (E.times (𝔸.cen j ^ n) (n • 𝔸.h)) := by
    obtain ⟨f, p, t⟩ := t
    refine (rk_times_sq _ (𝔸.form j) n t).trans ?_
    rw [two_mul, comp_times f]
    exact add_le_add ((RankFn.le_right ..).trans ((a' ..).trans (spread_mono (by omega)))) ((tw le_rfl).trans ((RankFn.le_left ..).trans (a ..)))
  obtain ⟨K, p, t⟩ := IsTri.cone (E.times (𝔸.cen i ^ n) (n • 𝔸.h))
  have z : Nil (𝔸.form i) K := .cone t rfl rfl
  obtain rfl | rfl := Int.units_eq_one_or ε
  · refine ⟨K, z, fun _ e => .ext t.isExt.rot e.twist e.shift, ?_, ext t.isExt.rot (fun _ _ _ => (rk_times_twist _).trans_le (tw (by omega)))
      fun _ _ _ => (rk_times_shift ..).trans_le ((h.wide _ _).trans (spread_mono (by omega)))⟩
    have := spread_twist (ρ := ρ) (f := 𝟙 ((𝔸.twist R (n • 𝔸.h)).obj E)) (k := k) (l := k + n) (-n) rfl (by grind)
    rw [CategoryTheory.Functor.map_id] at this
    refine (RankFn.congr_id _ ((𝔸.twistAdd R _ _ 0 (by simp) ≪≫ 𝔸.twistZero R).app E)).ge.trans (this.trans ?_)
    grw [RankFn.le_comp_add _ t (𝟙 _), add_comm, Category.id_comp, ← Category.comp_id p, RankFn.le_mid _ p]
  · obtain ⟨q, t'⟩ := t.inv
    refine ⟨_, z.shift, fun _ e => .ext t'.isExt.inv e.twist.shift e, (spread_mono (k.le_add_right n)).trans ?_, ext t'.isExt.inv
      (fun _ _ _ => (rk_times_shift ..).trans_le ((h.wide _ _).trans ((rk_times_twist _).trans_le (tw (by omega))))) fun _ _ _ => spread_mono (by omega)⟩
    grw [RankFn.le_comp_add _ t' (𝟙 _), Category.id_comp, ← Category.id_comp q, RankFn.le_mid _ _ q]
end

variable (𝔸)

theorem exists_rk_le (n : ℕ) : ∃ C M : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (ρ : ℕ → RankFn (𝔸.Large R)) (ε : ℤˣ), Steps ρ ε → ∀ E c,
    (∀ i, (spread ρ M).rk (times E (𝔸.cen i ^ n) (n • 𝔸.h)) ≤ c) → (ρ 0).rk (𝟙 E) ≤ C * c := by
  have key (s : Finset (Fin (r + 1))) (n k : ℕ) : ∃ C M : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (ρ : ℕ → RankFn (𝔸.Large R)) (ε : ℤˣ), Steps ρ ε →
      ∀ E c, (∀ i ∉ s, Nil (𝔸.form i) E) → (∀ i, (spread ρ M).rk (times E (𝔸.cen i ^ n) (n • 𝔸.h)) ≤ c) → (spread ρ k).rk (𝟙 E) ≤ C * c := by
    induction s using Finset.induction_on generalizing n k with
    | empty =>
      refine ⟨0, 0, fun R _ _ ρ ε _ E c z _ => ?_⟩
      simp [(isZero_of_nil (s := .range 𝔸.x) (fun i => ⟨1, Ideal.subset_span (by simp)⟩)
        (Set.forall_mem_range.2 fun i => ⟨𝔸.form i, rfl, z i (by simp)⟩)).eq_of_src (𝟙 E) 0]
    | insert i s _ ih =>
      obtain ⟨C, M, ih⟩ := ih (n + n) (k + n)
      refine ⟨1 + C * 2, M + n + n + 1 + k, fun R _ _ ρ ε h E c z l => ?_⟩
      obtain ⟨K, a, b, e, w⟩ := h.exists_cone (k := k) E i n
      refine e.trans ((add_le_add ((spread_mono (by omega)).trans (l i)) (ih R ρ ε h K (2 * c) (by grind) fun j => ?_)).trans_eq (by push_cast; ring))
      grw [w, spread_mono (Nat.le_add_right _ k), l]
  obtain ⟨C, M, h⟩ := key .univ n 0
  refine ⟨C, M, fun R _ _ ρ ε s E c l => ?_⟩
  have := spread_le.1 (h R ρ ε s E c (by simp) l) 0 0 le_rfl le_rfl
  rw [zero_smul, CategoryTheory.Functor.map_id] at this
  exact (RankFn.congr_id _ ((𝔸.twistZero R).app E)).ge.trans this

theorem exists_cohomologyLength_le_hrank (n : ℕ) : ∃ (C : ℕ) (s : Finset (Fin (r + 1) × ℕ × ℤ)), ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R) (a j),
    E.hl a j ≤ C * ∑ p ∈ s, hrank (E.times (𝔸.cen p.1 ^ n) (n • 𝔸.h)) (a + p.2.2 • 𝔸.h) (j + p.2.1) := by
  obtain ⟨C, M, h⟩ := 𝔸.exists_rk_le n
  refine ⟨C, .univ ×ˢ .Iic M ×ˢ .Icc (-M : ℤ) M, fun R _ _ E a j => le_trans (by simp [hl, hrank]) <|
    h R (fun k => 𝔸.rankFn R a (j + k)) 1 (fun k _ _ f => (hrank_shift f ..).le.trans (by simp [hrank, add_assoc])) E _ fun i => spread_le.2 fun k m l l' => ?_⟩
  rw [← Finset.add_sum_erase _ _ (a := (i, k, m)) (by simpa [l, abs_le] using l')]
  exact (hrank_twist ..).trans_le le_self_add

end RamanujanBound.Axes
