import Gln.GaussianModel.Ramanujan.Descent.ProductOfLines
import Gln.GaussianModel.Ramanujan.Descent.RoofCube
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Real Set Slicing Axes Descent.Cube

abbrev Steps (n : ℕ) := {q : Fin n × (Fin n → Option Bool) × (Fin n → Option Bool) // Step q.1 ⟨q.2.1⟩ ⟨q.2.2⟩}

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] in
theorem exists_tight {σ : Stability D} {n : ℕ} (X : Cube n ⥤ D) {η : Fin n → ℝ} (p : ∀ i, 0 < η i)
    (h : ∀ i u v (f : u ⟶ v), Step i u v → σ.mass (σ.lo (3 / 4) (cone (X.map f))) ≤ η i / (30 * Nat.card (Steps n) + 1)) :
    ∃ t ∈ Icc (2 / 5 : ℝ) (3 / 5), Tight σ (X ⋙ σ.loFunctor t) η := by
  have := Fintype.ofFinite (Steps n)
  obtain ⟨t, m, l⟩ := exists_low_cut σ (fun q : Steps n => X.map (homOfLE q.2.le)) (fun q => div_pos (p _) (by positivity)) fun q => h _ _ _ _ q.2
  exact ⟨t, m, fun i u v f k => (l ⟨(i, u.side, v.side), k⟩).trans_eq (by rw [Nat.card_eq_fintype_card, mul_div_cancel₀ _ (by positivity)])⟩

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {n : ℕ}

def Descends (F : Fin n → G) (δ C : ℝ) (A : 𝔸.Mod R) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ζ : 𝔸.Mod R → V} {a l : ℝ}, TriAdditive ζ → 0 ≤ a → 0 ≤ l → (∀ E, ‖ζ E‖ ≤ a * ‖E‖) →
    (∀ E, ‖∑ I : Finset (Fin n), (-1 : ℤ) ^ I.card • ζ ((FinPart.map (𝔸.twist R (∑ i ∈ I, F i))).obj E)‖ ≤ l * ‖E‖) → ‖ζ A‖ ≤ δ * a + C * l

theorem descends_of_real {F : Fin n → G} {δ C : ℝ} {A : 𝔸.Mod R}
    (H : ∀ (ζ : ℕ → 𝔸.Mod R → ℝ) (a l : ℝ), TriAdditive (ζ 0) →
      (∀ (i : Fin n) E, ζ (i + 1) E = ζ i E - ζ i ((FinPart.map (𝔸.twist R (F i))).obj E)) → 0 ≤ a → 0 ≤ l →
      (∀ E, |ζ 0 E| ≤ a * ‖E‖) → (∀ E, ζ n E ≤ l * ‖E‖) → ζ 0 A ≤ δ * a + C * l) : Descends F δ C A := by
  intro V _ _ ζ a l add ha hl first last
  obtain ⟨f, nf, ef⟩ := exists_dual_vector'' ℝ (ζ A)
  have le v : |f v| ≤ ‖v‖ := (f.le_of_opNorm_le nf v).trans_eq (one_mul _)
  let z (T : Finset (Fin n)) (E : 𝔸.Mod R) := ∑ I ∈ T.powerset, (-1 : ℤ) ^ I.card • ζ ((FinPart.map (𝔸.twist R (∑ i ∈ I, F i))).obj E)
  have z0 : z {i | i.1 < 0} = ζ := funext fun E => by
    rw [Finset.filter_false_of_mem (by simp)]
    simp only [z, Finset.powerset_empty, Finset.sum_singleton]
    exact (one_smul ..).trans (add.iso (ObjectProperty.isoMk _ ((𝔸.twistZero R).app E.obj)))
  have := H (fun k E => f (z {i | i.1 < k} E)) a l (z0 ▸ add.map f.toAddMonoidHom) (fun i E => ?_) ha hl
    (fun E => z0 ▸ (le _).trans (first E)) fun E => (le_of_abs_le (le _)).trans (by
      rw [Finset.filter_true_of_mem fun i _ => i.2]; simpa only [z, Finset.powerset_univ] using last E)
  · rwa [z0, ef] at this
  rw [← map_sub, show ({j | j.1 < i + 1} : Finset (Fin n)) = insert i ({j | j.1 < i} : Finset (Fin n)) by grind]
  simp only [z]
  rw [Finset.sum_powerset_insert (by simp), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (fun v => f (_ + v)) (Finset.sum_congr rfl fun I m => ?_)
  have ni : i ∉ I := by grind
  rw [Finset.card_insert_of_notMem ni, pow_succ, mul_neg_one, neg_smul]
  exact congrArg (fun v => -(_ • v)) (add.iso (ObjectProperty.isoMk _ ((𝔸.twistAdd R _ _ _ (Finset.sum_insert ni).symm).app E.obj).symm))

variable [NeZero r] {s : Scale r} {σ : Stability (𝔸.Mod R)} {X : 𝔸.Large R}

structure Cutoff (s : Scale r) (σ : Stability (𝔸.Mod R)) (X : 𝔸.Large R) where
  A : 𝔸.Mod R
  j : A.obj ⟶ X
  t : ℝ
  mem : t ∈ Icc (2 / 5 : ℝ) (3 / 5)
  below : σ.below t A
  upper : σ.Upper t (cone j)
  lines : (s.lines R).Upper (t - s.ε / 8) ((𝔸.U R).obj (cone j))

abbrev Low.cutoff (a : Low s σ X) (h : Standard s σ) {t : ℝ} (m : t ∈ Icc (2 / 5 : ℝ) (3 / 5)) : Cutoff s σ X :=
  haveI e := (ext_comp (f := (σ.loι t a.A).hom) (g := a.i) rfl).iso₁ (FinPart.isTri_iff.1 (σ.isTri t a.A)).coneIso
  ⟨σ.lo t a.A, _, t, m, σ.below_lo .., e.upper₂ (σ.above_hi ..).upper (a.upper.mono (by linarith [m.2])),
    (e.map (𝔸.U R)).upper₂ (h.turns_U.above (σ.above_hi t a.A)).upper (a.lines.mono (by linarith [m.2]))⟩

theorem descends_of_tight (h : Standard s σ) {K : Type} [Field K] [Algebra K R] {L : Fin n → 𝔸.Line} {c d δ : ℝ} (hc : 0 ≤ c) (hd : d ∈ Ioc 0 1)
    (gentle : ∀ i, Gentle σ c (L i)) (X : Cube n ⥤ 𝔸.Mod R) {T : Fin n → Bool → Finset K} {ρ : ℕ → ℕ} (dis : ∀ i, Disjoint (T i true) (T i false))
    (deg : ∀ (j : Fin n) (i : ℕ), j < i → (T j true).card + (T j false).card ≤ ρ i)
    (root : ∀ v i b, v.side i = some b → Rooted (L i) (∏ t ∈ T i b, (.X - .C t)) (X.obj v).obj)
    (tight : Tight σ X fun i => d / weight c n d (ρ i)) (size : d * (s.C * (σ.mass (X.obj corner) + n)) ≤ δ) :
    Descends (fun i => (L i).deg) δ (δ * weight c n d (ρ n)) (X.obj corner) := descends_of_real fun ζ a l add next ha hl first last => by
  have C1 := s.one_le_C
  have w := weight_pos c n hd.1
  have wn := w (ρ n)
  have pos : 0 ≤ a + weight c n d (ρ n) * l := by positivity
  have bound E := mul_le_mul_of_nonneg_left (h.norm_le E) pos
  let Y i b (E : 𝔸.Mod R) := Rooted (L i) (∏ t ∈ T i b, (.X - .C t)) E.obj
  have up i b j E (k : Y i b E) : Y i b ((gentle j).line.up.obj E) := Rooted.twist k (L j).deg
  have sep i A B (k : Y i true A) (k' : Y i false B) := (gentle i).apart (dis i) le_rfl k k'
  have her i b := (gentle i).hereditary (K := K) (∏ t ∈ T i b, (.X - .C t))
  obtain ⟨cost, -, small, H⟩ := descent hc hd (mul_nonneg pos (zero_le_one.trans C1)) (fun i => (gentle i).line) _ ρ deg Y her up sep ζ add next
    (fun E => by linarith [first E, bound E, mul_nonneg (mul_nonneg wn.le hl) (FinPart.norm_nonneg E)])
    fun E => by linarith [mul_le_mul_of_nonneg_left (last E) wn.le, bound E, mul_nonneg ha (FinPart.norm_nonneg E)]
  replace small := small X _ (fun i => (div_pos hd.1 (w (ρ i))).le) tight
  simp only [mul_div_cancel₀ d (w _).ne', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at small
  linarith [H X root, mul_le_mul_of_nonneg_left size pos]

theorem exists_cutoff (s : Scale r) (L : Fin n → 𝔸.Line) {c M δ : ℝ} (hc : 0 ≤ c) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ η C : ℕ → ℝ, (∀ k, 0 < η k) ∧ ∀ {K R : Type} [Field K] [Ring R] [Algebra K R] [BigLength R] {σ : Stability (𝔸.Mod R)},
      Standard s σ → (∀ i, Gentle σ c (L i)) → ∀ (X : Cube n ⥤ 𝔸.Large R) (T : Fin n → Bool → Finset K) (ρ : ℕ → ℕ),
      (∀ v, Tame s (X.obj v)) → ((X.obj corner).hsum s {0}).toReal ≤ M → (∀ i, Disjoint (T i true) (T i false)) →
      (∀ (j : Fin n) (i : ℕ), j < i → (T j true).card + (T j false).card ≤ ρ i) →
      (∀ v i b, v.side i = some b → Rooted (L i) (∏ t ∈ T i b, (.X - .C t)) (X.obj v)) →
      (∀ (i : Fin n) u v (f : u ⟶ v), Step i u v → Near s (X.map f) (η (ρ i))) →
      ∃ a : Cutoff s σ (X.obj corner), Descends (fun i => (L i).deg) δ (C (ρ n)) a.A := by
  have C1 := s.one_le_C
  obtain ⟨d, ⟨d0, d1⟩, hd⟩ : ∃ d ∈ Ioc (0 : ℝ) 1, d * (s.C * (s.C * (s.C * M) + n)) ≤ δ := by
    obtain ⟨d, p, l⟩ := exists_pos_mul_lt hδ (s.C * (s.C * (s.C * M) + n))
    exact ⟨min d 1, ⟨by positivity, min_le_right ..⟩, by grw [min_le_left]; linarith⟩
  have w := weight_pos c n d0
  obtain ⟨η, pos, e⟩ : ∃ η : ℕ → ℝ, (∀ k, 0 < η k) ∧ ∀ k, 16 * s.C ^ 5 * η k = d / weight c n d k / (30 * Nat.card (Steps n) + 1) :=
    ⟨_, fun k => by have := w k; positivity, fun k => mul_div_cancel₀ _ (by positivity)⟩
  refine ⟨η, fun k => δ * weight c n d k, pos, fun {K R} _ _ _ _ σ h gentle X T ρ tame size dis deg root near => ?_⟩
  have low v := ((tame v).nonempty_low h).some
  obtain ⟨t, m, tight⟩ := exists_tight (σ := σ) (lowDiagram X low) (fun i => div_pos d0 (w (ρ i))) fun i u v f k =>
    (Low.mass_lo_le h (low u) (low v) (pos _).le (near i u v f k)).trans_eq (e _)
  have mass : σ.mass (σ.lo t (low corner).A) ≤ s.C * (s.C * M) := by grw [σ.mass_lo_le, h.mass_le, (low corner).size, size]
  grw [← mass] at hd
  exact ⟨(low corner).cutoff h m, descends_of_tight h hc ⟨d0, d1⟩ gentle (lowDiagram X low ⋙ σ.loFunctor t) dis deg
    (fun v i b e => ((gentle i).hereditary _).lo t ((gentle i).rooted_cut (low v).below (low v).upper (root v i b e))) tight hd⟩

end RamanujanBound.Descent
