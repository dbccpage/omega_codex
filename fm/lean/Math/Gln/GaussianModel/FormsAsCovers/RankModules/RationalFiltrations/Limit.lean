import Gln.GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.Semistable
import Gln.GaussianModel.FormsAsCovers.RankModules.GradingPerturbation

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter Topology
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

open Steps
open Maass (FieldUltraproduct ulim tendsto_rk_ultralimit tendsto_dist_ultralimit)
local notation "𝒰" => hyperfilter ℕ

section
variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {ι : Type} [Fintype ι] {M M' : Kron k ι} {j : SitedFieldEmbedding k L}
  {P : L.Sub Unit} {η γ : ℝ} {g : Laurent.Sym}

def Kron.HasSteps (M : Kron k ι) (j : SitedFieldEmbedding k L) (Q : k.Sub Unit → Prop) (η γ ζ : ℝ) (P : L.Sub Unit) : Prop :=
  ∃ (T : Set Site) (Y : k.Sub Unit) (n : ℕ) (D D' : ℕ → k.Sub Unit) (Z Z' : L.Sub Unit),
    T.Countable ∧ Disjoint (M.sites ∪ M.spare) T ∧ Q Y ∧ On (M.sites ∪ T) Y ∧ (∀ a ∈ off M.ring T, Keeps a Y) ∧
    M.tilt j (j Y) ≤ M.tilt j P + ζ ∧ M.IsChain T n D ∧ M.IsChain T n D' ∧ On T Z ∧ On T Z' ∧ (∃ S, On S Y ∧ On Sᶜ Z') ∧ 0 < rk Z ∧ rk Z' = rk Z ∧
    (n + 1) * γ ≤ η ∧ (∀ l, (n + 1) * M.tilt j (P ⊓ Z ⊓ j (D l)) ≤ η * rk Z) ∧ (∀ l, (n + 1) * M.tilt j (j Y ⊓ Z' ⊓ j (D' l)) ≤ η * rk Z) ∧
    SameGraded (fun i => up j (M.letter i)) (η * rk Z) n (fun l => P ⊓ Z ⊓ j (D l)) fun l => j Y ⊓ Z' ⊓ j (D' l)

theorem Steps.sameGraded_copy {a : ι → Op L} {n X X'} (h : SameGraded a η n X X') (g : Laurent.Sym) :
    SameGraded (fun i => g • a i) η n (fun l => perm g (X l)) fun l => perm g (X' l) := by
  obtain ⟨G, G', u, u', s, s', θ, e, l⟩ := h
  refine ⟨G.moved g rfl (by simp), G'.moved g rfl (by simp), u, u', funext fun _ => by rw [G.step_moved, s], funext fun _ => by rw [G'.step_moved, s'], g • θ, ?_⟩
  simp only [← Grading.gr_one] at e l ⊢
  rw [← smul_one g]
  simpa only [Grading.gr_moved, ← smul_mul', ← smul_sub, rank_smul, e, true_and] using l

theorem Kron.IsCopy.hasSteps (h : IsCopy g M M') {Q Q' : k.Sub Unit → Prop} {ζ} (s : M.HasSteps j Q η γ ζ P) (q : ∀ Y, Q Y → Q' (perm g Y)) :
    M'.HasSteps j Q' η γ ζ (perm g P) := by
  obtain ⟨T, Y, n, D, D', Z, Z', c, d, r, o, y, e, a, a', z, z', ⟨S, u, v⟩, rest⟩ := s
  have lies {X : k.Sub Unit} (o : On (M.sites ∪ T) X) : On (M'.sites ∪ g '' T) (perm g X) := by rw [h.sites, ← Set.image_union]; exact On.image o g
  have keeps {X : k.Sub Unit} (x : ∀ a ∈ off M.ring T, Keeps a X) : ∀ a ∈ off M'.ring (g '' T), Keeps a (perm g X) := fun a m => by
    simpa using (x (g⁻¹ • a) ⟨h.symm.ring.2 m.1, (m.2.image g⁻¹).mono (by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩)⟩).smul g
  have chain {D} (a : M.IsChain T n D) : M'.IsChain (g '' T) n fun l => perm g (D l) :=
    ⟨fun _ _ l => (perm g).mono (a.mono l), by simp [a.zero], fun l => by simp [a.last l], fun l => lies (a.lies l), fun l => keeps (a.keeps l)⟩
  refine ⟨g '' T, perm g Y, n, fun l => perm g (D l), fun l => perm g (D' l), perm g Z, perm g Z', c.image g, by rw [h.sites, h.spare, ← Set.image_union]; exact Set.disjoint_image_of_injective g.injective d,
    q _ r, lies o, keeps y, by rwa [j.map_perm, h.tilt, h.tilt], chain a, chain a', On.image z g, On.image z' g,
    ⟨_, On.image u g, Equiv.image_compl g S ▸ On.image v g⟩, ?_⟩
  simp only [j.map_perm, ← Hom.map_inf, h.tilt, Emb.rk_eq, h.letter, map_smul]
  exact rest.imp_right <| And.imp_right <| And.imp_right <| And.imp_right <| And.imp_right (sameGraded_copy · g)

end

variable {k L : ℕ → Lin} [∀ n, Tensor (k n)] [∀ n, Complete (k n)] [∀ n, Products (k n)]
  [∀ n, Tensor (L n)] [∀ n, Complete (L n)] [∀ n, Products (L n)] {ι : Type} {M : KroneckerSequence k ι} {j : ∀ n, SitedFieldEmbedding (k n) (L n)}
  {P : ∀ n, (L n).Sub Unit} {X X' : ℕ → ∀ n, (L n).Sub Unit} {T : Set Site} {γ : ℕ → ℝ} {η η' : ℝ} {m : ℕ}

namespace Steps

theorem exists_chain_terms {D} (c : T.Countable) (h : M.lim.IsChain T m D) :
    ∃ E : ℕ → ∀ n, (k n).Sub Unit, (∀ n, (M.term n).IsChain T m (E · n)) ∧ (fun l => ulim 𝒰 (E l)) = D := by
  choose X keeps e using fun l => exists_invariant_terms c (h.keeps l)
  let E l n := if m ≤ l then ⊤ else (Finset.range l).sup fun i => X (i + 1) n
  have ne : m ≠ 0 := fun z => by simpa using congrArg rk (h.zero.symm.trans (h.last z.le))
  have k n l a (x : a ∈ off (M.term n).ring T) : Keeps a (E l n) := by
    simp only [E]; split; exacts [.top, Finset.sup_induction .bot (fun _ x _ => x.sup) fun i _ => keeps _ n a x]
  refine ⟨E, fun n => ⟨fun a b l => ?_, by simp [E, ne], fun l => by simp [E, l], fun l => on_of_keeps c (k n l), k n⟩, funext fun l => ?_⟩
  · simp only [E]; split_ifs; exacts [le_rfl, by omega, le_top, Finset.sup_mono (Finset.range_mono l)]
  by_cases b : m ≤ l
  · simp [E, b, h.last b]
  simp only [E, b, ite_false, Maass.ultralimit_finsetSup, e]
  clear b
  induction l with
  | zero => exact h.zero.symm
  | succ l k => rw [Finset.range_add_one, Finset.sup_insert, k, sup_eq_left.2 (h.mono l.le_succ)]

theorem eventually_steps {p : ℕ → ℕ → Prop} (h : ∀ l, ∀ᶠ n in 𝒰, p l n) (last : ∀ l n, m ≤ l → p m n → p l n) : ∀ᶠ n in 𝒰, ∀ l, p l n :=
  ((Finset.Iic m).eventually_all.2 fun l _ => h l).mono fun n h l => (le_total l m).elim (fun b => h l (by simpa)) fun b => last l n b (h m (by simp))

structure Chains (m : ℕ) (X : ℕ → ∀ n, (L n).Sub Unit) : Prop where
  mono (n) : Monotone (X · n)
  zero (n) : X 0 n = ⊥
  last (n l) : m ≤ l → X l n = X m n

theorem eventually_sameGraded [Fintype ι] {a : ι → ∀ n, Op (L n)} (x : Chains m X) (x' : Chains m X')
    (h : SameGraded (fun i => ultralimitOperator (a i)) η m (fun l => ulim 𝒰 (X l)) fun l => ulim 𝒰 (X' l)) (lt : η < η') :
    ∀ᶠ n in 𝒰, SameGraded (a · n) η' m (X · n) (X' · n) := by
  obtain ⟨c, lo, hi⟩ := exists_between lt
  obtain ⟨ρ, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 hi) (6 * (1 + Fintype.card ι) * (4 * m ^ 2))
  have near {Q} {G : Grading ∅ Q} (F : GradingLim (K := L) G) {X} (x : Chains m X) (e : G.n = m) (s : G.step = fun l => ulim 𝒰 (X l)) :
      ∀ᶠ n in 𝒰, ∀ l, dist ((F.term n).step l) (X l n) ≤ ρ :=
    eventually_steps (m := m) (fun l => (tendsto_dist_ultralimit 𝒰 _ _).eventually_le_const (by simpa [F.step_eq, s])) fun l n b h => by
      rw [x.last n l b]; rwa [(F.term n).step_of_le (by simp [F.n_eq, e, b])] at h ⊢
  obtain ⟨G, G', e, e', s, s', iso⟩ := h
  obtain ⟨F⟩ : Nonempty (GradingLim G) := inferInstance
  obtain ⟨F'⟩ : Nonempty (GradingLim G') := inferInstance
  filter_upwards [near F x e s, near F' x' e' s', F.nearIso F' iso lo] with n u v w
  exact (sameGraded_of_near ((F.n_eq n).trans e).le ((F'.n_eq n).trans e').le w (x.mono n) (x'.mono n) (x.zero n) (x'.zero n) (x.last n) (x'.last n) u v).mono
    (by linarith)

end Steps

theorem KroneckerSequence.eventually_hasSteps [Fintype ι] [RamanujanBound.IsHard (FieldUltraproduct 𝒰 k)] (closed : ∀ n, SeparablyClosed (k n)) (t : Tendsto γ 𝒰 (𝓝 0)) (p : ∀ n, 0 < γ n)
    (semi : ∀ n X, (M.term n).Rational X → -γ n ≤ (M.term n).tilt (j n) (j n X)) (top : ∀ n, (M.term n).tilt (j n) ⊤ ≤ γ n)
    (h : ∀ n, (M.term n).IsSub (j n) (P n)) (tight : ∀ n, (M.term n).tilt (j n) (P n) ≤ γ n) (pos : 0 < η) {W} {Y : ∀ n, (k n).Sub Unit}
    {Q : ∀ n, (k n).Sub Unit → Prop} {ζ : ℕ → ℝ} (s : M.lim.Shadows (.uprod 𝒰 j) W (ulim 𝒰 P) (ulim 𝒰 Y))
    (keeps : ∀ n, ∀ a ∈ off (M.term n).ring W, Keeps a (Y n)) (twin : ∀ n, Q n (Y n))
    (low : ∀ n, (M.term n).tilt (j n) (j n (Y n)) ≤ (M.term n).tilt (j n) (P n) + ζ n) :
    ∀ᶠ n in 𝒰, (M.term n).HasSteps (j n) (Q n) η (γ n) (ζ n) (P n) := by
  have cW := s.countable
  have d : Disjoint (M.sites ∪ M.spare) W := s.apart
  have sub n := Set.union_subset_union (M.sites_le n) (M.spare_le n)
  have lies n := on_of_keeps cW (keeps n)
  obtain ⟨T, m, D, D', Z, Z', c, dT, a, a', o, o', z, e, b, b', same⟩ := s.steps (closed_uprod closed) (isSub j h)
    (matched t fun n => Kron.matched (p n) (semi n) (top n)) (le_of_tendsto_of_tendsto' (M.tendsto_tilt j P) t tight) (η := η / 4) (by positivity)
  obtain ⟨D, f, rfl⟩ := exists_chain_terms c a
  obtain ⟨D', f', rfl⟩ := exists_chain_terms c a'
  obtain ⟨Z, Z', spec, rfl, rfl⟩ := exists_spectator_terms ((M.countable.union M.spare_countable).union cW) o o' e
  simp only [SitedFieldEmbedding.uprod_ultralimit, ← Maass.ultralimit_inf, lim_letter, up_ultralimitOperator] at b b' same
  have chains (Q : ∀ n, (L n).Sub Unit) {D : ℕ → ∀ n, (k n).Sub Unit} (f : ∀ n, (M.term n).IsChain T m (D · n)) : Chains m fun l n => Q n ⊓ j n (D l n) :=
    ⟨fun n _ _ l => inf_le_inf_left _ ((j n).mono ((f n).mono l)), fun n => by simp [(f n).zero], fun n l b => by simp [(f n).last b, (f n).last le_rfl]⟩
  have small {X} (x : Chains m X) (b : ∀ l, M.lim.tilt (.uprod 𝒰 j) (ulim 𝒰 (X l)) ≤ 0) :
      ∀ᶠ n in 𝒰, ∀ l, (m + 1) * (M.term n).tilt (j n) (X l n) ≤ η * rk (Z n) :=
    eventually_steps (m := m) (fun l => (((M.tendsto_tilt j (X l)).const_mul (m + 1 : ℝ)).eventually_lt ((tendsto_rk_ultralimit 𝒰 Z).const_mul η)
      ((mul_nonpos_of_nonneg_of_nonpos (by positivity) (b l)).trans_lt (mul_pos pos z))).mono fun _ => le_of_lt) fun l n b h => by rwa [x.last n l b]
  have q := mul_pos pos z
  filter_upwards [small (chains _ f) b, small (chains _ f') b', (t.const_mul (m + 1 : ℝ)).eventually_le_const (u := η) (by simpa),
    eventually_sameGraded (η' := η / 2 * rk (ulim 𝒰 Z)) (chains _ f) (chains _ f') same (by linarith),
    ((tendsto_rk_ultralimit 𝒰 Z).const_mul η).eventually_const_le (u := η / 2 * rk (ulim 𝒰 Z)) (by linarith)] with n x x' g iso big
  obtain ⟨⟨U, u, cU, fU⟩, oz, r⟩ := spec n
  obtain ⟨V, v, cV, fV⟩ := id oz
  have := sub n
  simp only [lim_sites, lim_spare] at dT
  exact ⟨T ∪ W ∪ U ∪ V, Y n, m, _, _, Z n, Z' n, ((c.union cW).union cU).union cV, by grind, twin n, On.mono (lies n) (by grind),
    fun a m => keeps n a ⟨m.1, m.2.mono (by grind)⟩, low n, (f n).wider (by grind), (f' n).wider (by grind), ⟨U, by grind, cU, fU⟩,
    ⟨V, by grind, cV, fV⟩, ⟨_, lies n, On.mono oz (by grind)⟩, pos_of_mul_pos_right (by linarith) pos.le, r, g, x, x', iso.mono big⟩

end FormsAsCovers.Labels
