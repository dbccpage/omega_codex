import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Defs
import Gln.GaussianModel.MaassForms.Variety.Hull.Basic

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset Hulls

variable {F : Lin} [Tensor F] {k : SubField F} {P : Sys F} {T T' : Set Site} {N A R : F.Sub Unit} {B : Fibre k} {I J : B.κ.Sub Unit} {Λ c : ℝ}

namespace Layout

theorem nonempty (P : Sys F) (t : T.Countable) : Nonempty (Layout P T) :=
  let ⟨N, A, S, s, d, n, a, e⟩ := P.exists_off t
  let ⟨g, c, _⟩ := exists_copies ℕ s t Set.countable_empty d.symm
  ⟨N, A, S, g, e, s, t, n, a, c⟩

variable (l : Layout P T)

theorem sys_source (n : On T N) (a : On T A) (m) : sys (l.source m N) (l.kernel m A) = P * sys N A ^ m := by
  have := l.on_N; have := l.on_A; have := l.copies
  induction m with
  | zero => simp [source, kernel, l.sys_eq]
  | succ m h =>
    rw [pow_succ, ← mul_assoc, ← h, ← sys_perm (l.g m) N A, mul_comm, sys_mul (On.image n _) (On.image a _)] <;> simp only [source, kernel]
    · simp [range_add_one, inf_left_comm, sup_left_comm]
    all_goals have := notMem_range_self (n := m); sites

theorem source_mem (p : k l.N) (n : k N) (m) : k (l.source m N) := k.inf p (k.finsetInf fun _ _ => k.perm_mem _ n)

theorem c_source (p : k l.N) (n : k N) (o : On T N) (m) : B.c (l.source m N) = B.c l.N ⊓ (range m).inf fun i => perm (l.g i) (B.c N) := by
  have := l.on_N; have := l.copies
  rw [source, B.c.map_inf_of_indep p (k.finsetInf fun _ _ => k.perm_mem _ n) (by sites), B.c.map_finsetInf (fun _ => k.perm_mem _ n) (l.copies.indep o o)]
  simp only [B.c.map_perm _ n]

theorem exists_perm (l' : Layout P T') : ∃ u, perm u l.N = l'.N ∧ perm u l.A = l'.A ∧
    ∀ {L : Lin} [Sited L] {X : L.Sub Unit}, On T X → On T' X → ∀ i, perm u (perm (l.g i) X) = perm (l'.g i) X := by
  obtain ⟨h, n, a⟩ := sys_eq_iff.1 (l.sys_eq.trans l'.sys_eq.symm)
  have key {S T : Set Site} {g : ℕ → Equiv.Perm Site} (c : Copies S T g) {U : Option ℕ → Set Site} (s : U none ⊆ S) (t : ∀ i, U (some i) ⊆ g i '' T) :
      Pairwise fun a b => Disjoint (U a) (U b) := by
    rintro (_ | i) (_ | j) e
    exacts [(e rfl).elim, (c.shared j).mono s (t j), (c.shared i).symm.mono (t i) s, (c.pairwise (by simpa using e)).mono (t i) (t j)]
  obtain ⟨u, e⟩ := Site.exists_glue (T := fun i : Option ℕ => i.elim (l.S ∩ h ⁻¹' l'.S) (l.g · '' (T ∩ T')))
    (by rintro (_ | i); exacts [l.countable.mono Set.inter_subset_left, (l.countable'.mono Set.inter_subset_left).image _])
    (·.elim h fun i => l'.g i * (l.g i)⁻¹) (key l.copies Set.inter_subset_left fun _ => Set.image_mono Set.inter_subset_left)
    (key l'.copies (Set.image_subset_iff.2 Set.inter_subset_right) (by rintro i _ ⟨_, ⟨s, m, rfl⟩, rfl⟩; exact ⟨s, m.2, by simp⟩))
  refine ⟨u, (On.congr (On.inter l.on_N (on_perm.1 (n ▸ l'.on_N))) (e none)).trans n,
    (On.congr (On.inter l.on_A (on_perm.1 (a ▸ l'.on_A))) (e none)).trans a, fun x y i => ?_⟩
  rw [← perm_mul]
  exact On.congr (On.inter x y) fun s m => by simpa using e (some i) _ ⟨s, m, rfl⟩

end Layout

namespace Fibre
attribute [local bound] exc_nonneg

theorem cost_infExcessRatio_nonneg (l : 0 ≤ Λ) : 0 ≤ B.cost Λ N A I := div_nonneg (Real.iInf_nonneg fun _ => by bound) (exc_nonneg ..)

theorem cost_colength_le_div (l : 0 ≤ Λ) (r : k R) (n : R ≤ N) : B.cost Λ N A I ≤ (exc (B.c N) (I ⊔ B.c R) + Λ * exc R A) / exc N A :=
  div_le_div_of_nonneg_right (ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun _ => by bound⟩ ⟨R, r, n⟩ le_rfl) (exc_nonneg ..)

theorem le_infExcessRatio_for_cost (p : 0 < exc N A) (h : ∀ R, k R → R ≤ N → c * exc N A ≤ exc (B.c N) (I ⊔ B.c R) + Λ * exc R A) : c ≤ B.cost Λ N A I :=
  have : Nonempty {R : F.Sub Unit // k R ∧ R ≤ N} := ⟨⟨⊥, k.bot, bot_le⟩⟩
  (le_div_iff₀ p).2 (le_ciInf fun R => h R R.2.1 R.2.2)

theorem excess_c_le_excess (x : k N) (y : k R) : exc (B.c N) (B.c R) ≤ exc N R := by
  rw [exc, exc, B.c.rk_eq y, ← B.c.rk_eq (k.sup x y)]
  gcongr; exact sup_le (B.c.mono x (k.sup x y) le_sup_left) (B.c.mono y (k.sup x y) le_sup_right)

theorem cost_excess_div_excess_le_of_isMinimiser {Λ'} (h : IsMinimiser k Λ N A R) (l : Λ ≤ Λ') (p : 0 < exc N A) :
    exc (B.c N) (I ⊔ B.c R) / exc N A ≤ B.cost Λ' N A I := le_infExcessRatio_for_cost p fun R' r n => by
  have := h.nonneg
  grw [div_mul_cancel₀ _ p.ne', excess_triangle₄ _ (I ⊔ B.c R'), excess_sup_sup, excess_self₃, zero_add, excess_c_le_excess r h.mem, h.exc_le_mul_exc_sup r n, ← le_sup_left (a := A), l]
  bound

theorem cost_infExcessRatio_perm (n : k N) (g) : B.cost Λ (perm g N) (perm g A) (perm g I) = B.cost Λ N A I := by
  simp only [cost, Emb.excess_hom_eq]; congr 1
  refine (Function.Surjective.iInf_congr (fun R : {R // k R ∧ R ≤ N} => (⟨perm g R.1, k.perm_mem _ R.2.1, (perm g).mono R.2.2⟩ : {R // k R ∧ R ≤ perm g N}))
    (fun R => ⟨⟨perm g⁻¹ R.1, k.perm_mem _ R.2.1, by simpa using (perm g⁻¹).mono R.2.2⟩, Subtype.ext (perm_perm_inv g R.1)⟩) fun R => ?_).symm
  simp only [B.c.map_perm g n, B.c.map_perm g R.2.1, ← Hom.map_sup, Emb.excess_hom_eq]

theorem cost_value_at_stage_eq_words_div_unit {s : Stage F} (l : Layout (s.pad.1 * s.extra) T) (h : k (l.source s.m N)) (n : On T N) (a : On T A)
    {L : Finset (B.κ.Sub Unit × ℝ)} (i : ∀ p ∈ L, On T p.1) (Λ) :
    B.colengthAtCost N A L Λ s = B.cost (s.unit * Λ) (l.source s.m N) (l.kernel s.m A) (L.sup fun p => l.words s.m B N p.1 ⌈(1 - p.2) * s.m⌉₊) / s.unit := by
  have : Nonempty (Σ T : {T // On T N ∧ On T A ∧ ∀ p ∈ L, On T p.1}, Layout (s.pad.1 * s.extra) T) := ⟨⟨T, n, a, i⟩, l⟩
  refine congrArg (· / _) ((iInf_congr fun ⟨⟨T', n', a', i'⟩, l'⟩ => ?_).trans ciInf_const)
  obtain ⟨u, p, q, e⟩ := l.exists_perm l'
  have : perm u (l.source s.m N) = l'.source s.m N := by simp [Layout.source, p, e n n']
  rw [← cost_infExcessRatio_perm h u, this, Hom.map_finsetSup]
  refine congrArg₂ _ (by simp [Layout.kernel, q, e a a']) (sup_congr rfl fun p m => ?_)
  simp [Layout.words, ← B.c.map_perm u h, this, e (i p m) (i' p m)]

end Fibre
end SteinbergRankThree.Gauss
