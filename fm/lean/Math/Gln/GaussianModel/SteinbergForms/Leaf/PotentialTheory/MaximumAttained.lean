import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.Plurisubharmonic
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Shilov
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.FreeFunctions

noncomputable section
namespace SteinbergForms.Leaf.Potential
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set
open MvPolynomial (aeval eval)
open scoped NNReal MatrixGroups Topology Pointwise

section
variable {E : Type} [NormedField E] [IsUltrametricDist E] {a b c : E} {ε q : ℝ≥0}

def Akin (ε : ℝ≥0) (a b : E) : Prop := ‖a - b‖₊ < max ε ‖a‖₊

namespace Akin

theorem cases (h : Akin ε a b) : ‖a‖₊ = ‖b‖₊ ∨ ‖a‖₊ < ε ∧ ‖b‖₊ < ε := (le_or_gt ε ‖a‖₊).imp
  (fun l => (NormedField.valuation.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap]; exact h.trans_eq (max_eq_right l))).symm)
  fun l => ⟨l, by simpa using nn_sub_lt l (h.trans_eq (max_eq_left l.le))⟩

theorem max_eq (h : Akin ε a b) : max ε ‖a‖₊ = max ε ‖b‖₊ := by have := h.cases; grind
theorem le_iff (h : Akin ε a b) : ‖a‖₊ ≤ ε ↔ ‖b‖₊ ≤ ε := by have := h.cases; grind
theorem ge_iff (h : Akin ε a b) : ε ≤ ‖a‖₊ ↔ ε ≤ ‖b‖₊ := by have := h.cases; grind
theorem symm (h : Akin ε a b) : Akin ε b a := by rwa [Akin, ← h.max_eq, ← nnnorm_neg, neg_sub]
theorem trans (h : Akin ε a b) (k : Akin ε b c) : Akin ε a c := by simpa only [Akin, sub_add_sub_cancel] using nn_add_lt h (k.trans_eq h.max_eq.symm)

omit [IsUltrametricDist E]
theorem lt (h : Akin ε a b) (l : ‖a‖₊ ≤ ε) : ‖a - b‖₊ < ε := h.trans_eq (max_eq_left l)
theorem of_lt (h : ‖a - b‖₊ < ε) : Akin ε a b := lt_max_of_lt_left h
theorem refl (p : 0 < ε) : Akin ε a a := of_lt (by simpa)
theorem of_le (p : 0 < ε) (l : q < 1) (h : ‖a - b‖₊ ≤ q * max ε ‖a‖₊) : Akin ε a b := h.trans_lt (mul_lt_of_lt_one_left (lt_max_of_lt_left p) l)

end Akin

theorem eval_le {R ι : Type} [CommRing R] {ψ : R →+* E} {F : MvPolynomial ι R} {C} (h : ∀ d, ‖ψ (F.coeff d)‖₊ ≤ C) {s t : ι → E} (a : ∀ i, ‖s i‖₊ ≤ 1) (b : ∀ i, ‖t i‖₊ ≤ 1)
    (l : ∀ i, ‖s i - t i‖₊ ≤ q) : ‖F.eval₂ ψ s‖₊ ≤ C ∧ ‖F.eval₂ ψ s - F.eval₂ ψ t‖₊ ≤ C * q := by
  let M : Submonoid (E × E) :=
    { carrier := {p | ‖p.1‖₊ ≤ 1 ∧ ‖p.2‖₊ ≤ 1 ∧ ‖p.1 - p.2‖₊ ≤ q}
      one_mem' := by simp
      mul_mem' {x y} a b := ⟨by simpa using mul_le_one' a.1 b.1, by simpa using mul_le_one' a.2.1 b.2.1, by
        convert nn_add_le ((nnnorm_mul_le_of_le a.1 b.2.2).trans_eq (one_mul q)) ((nnnorm_mul_le_of_le b.2.1 a.2.2).trans_eq (one_mul q)) using 2; simp; ring⟩ }
  have k (d : ι →₀ ℕ) : ∏ i ∈ d.support, (s i, t i) ^ d i ∈ M := prod_mem fun i _ => pow_mem (by exact ⟨a i, b i, l i⟩) _
  simp only [MvPolynomial.eval₂_eq, ← Finset.sum_sub_distrib, ← mul_sub]
  constructor <;> refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
  · simpa [Prod.fst_prod] using nnnorm_mul_le_of_le (h d) (k d).1
  · simpa [Prod.fst_prod, Prod.snd_prod] using nnnorm_mul_le_of_le (h d) (k d).2.2

theorem aeval_le {ι : Type} (F : MvPolynomial ι ℤ) {s : ι → E} (a : ∀ i, ‖s i‖₊ ≤ 1) : ‖aeval s F‖₊ ≤ 1 :=
  (eval_le (q := 0) (fun _ => by simpa using IsUltrametricDist.nnnorm_intCast_le_one E _) a a (by simp)).1

theorem aeval_lt {ι : Type} [Finite ι] (F : MvPolynomial ι ℤ) {s t : ι → E} (a : ∀ i, ‖s i‖₊ ≤ 1) (l : ∀ i, ‖s i - t i‖₊ < 1) : ‖aeval s F - aeval t F‖₊ < 1 := by
  have := Fintype.ofFinite ι
  exact (eval_le (C := 1) (fun _ => by simpa using IsUltrametricDist.nnnorm_intCast_le_one E _) a (fun i => (nn_le_iff (l i).le).1 (a i))
    (nnnorm_le_pi_nnnorm (s - t))).2.trans_lt ((one_mul _).trans_lt ((pi_nnnorm_lt_iff one_pos).2 l))

end

variable [SteinbergRankThree.Datum]

abbrev Prim {ι : Type} (F : MvPolynomial ι ℤ) : Prop := F.map (Int.castRingHom (ZMod ℓ)) ≠ 0

section
variable {S ι κ E : Type} [NormedField E] {l : Filter S} {t : ι → S → E} {F G : MvPolynomial ι ℤ}

theorem Prim.mul (h : Prim F) (k : Prim G) : Prim (F * G) := by simp [h, k]

theorem Prim.rename (h : Prim F) {e : ι → κ} (i : e.Injective) : Prim (F.rename e) := by
  rwa [Prim, MvPolynomial.map_rename, map_ne_zero_iff _ (MvPolynomial.rename_injective e i)]

theorem free_comp (h : Free l t) {e : κ → ι} (i : e.Injective) : Free l fun k => t (e k) := fun F p => by
  simpa only [MvPolynomial.aeval_rename] using! h _ (Prim.rename p i)

abbrev Moves (l : Filter S) (e : S → E) : Prop := Free l fun _ : Unit => e

theorem free_moves (h : Free l t) (i) : Moves l (t i) := free_comp h (e := fun _ => i) (Function.injective_of_subsingleton _)

theorem free_injective [l.NeBot] (h : Free l t) : t.Injective := fun i j e => by_contra fun o => by
  simpa [e] using (h (.X i - .X j) (by simpa [sub_eq_zero])).exists

theorem free_of_range [l.NeBot] [Finite κ] (h : Free l t) {s : κ → S → E} (m : ∀ i, t i ∈ range s) (c : Nat.card κ ≤ Nat.card ι) : Free l s := by
  choose e k using m
  obtain rfl := funext k
  have b := (Function.Injective.of_comp (f := s) (free_injective h)).bijective_of_nat_card_le c
  simpa only [Equiv.ofBijective_apply_symm_apply] using free_comp h (Equiv.ofBijective e b).symm.injective

variable [IsUltrametricDist E]

theorem le_of_dvd (h : F ∣ G) {s : ι → E} (a : ∀ i, ‖s i‖₊ ≤ 1) : ‖aeval s G‖₊ ≤ ‖aeval s F‖₊ := by
  obtain ⟨G, rfl⟩ := h; simpa using mul_le_of_le_one_right' (aeval_le G a)

theorem exists_free {P : Set S} (b : ∀ z ∈ P, ∀ i, ‖t i z‖₊ ≤ 1) (h : ∀ F, Prim F → ∃ z ∈ P, 1 ≤ ‖aeval (t · z) F‖₊) : ∃ 𝒰 : Ultrafilter S, P ∈ 𝒰 ∧ Free 𝒰.1 t := by
  choose z m k using fun s : Finset {F : MvPolynomial ι ℤ // Prim F} => h (∏ F ∈ s, F.1) (by rw [Prim, map_prod]; exact Finset.prod_ne_zero_iff.2 fun F _ => F.2)
  exact ⟨.of (atTop.map z), Ultrafilter.of_le _ (mem_map.2 (univ_mem' m)), fun F p => Ultrafilter.of_le _ <| eventually_map.2 <| (eventually_ge_atTop {⟨F, p⟩}).mono fun s l =>
    (aeval_le F (b _ (m s))).antisymm ((k s).trans (le_of_dvd (Finset.dvd_prod_of_mem Subtype.val (l (Finset.mem_singleton_self _))) (b _ (m s))))⟩

end

variable {n : ℕ} {S V W : Set (Pt n)} {T U : Set (Pt n → Cl)} {e f g : Pt n → Cl} {σ : Pt n → ℝ} {E : ℝ}

def HasAnalyticLeadingTerm (V : Set (Pt n)) (e : Pt n → Cl) : Prop := ∃ g, Analytic V g ∧ ∀ z ∈ V, Akin 1 (e z) (g z)

theorem HasAnalyticLeadingTerm.of_analytic (h : Analytic V g) : HasAnalyticLeadingTerm V g := ⟨g, h, fun _ _ => .refl one_pos⟩
theorem HasAnalyticLeadingTerm.subset (h : HasAnalyticLeadingTerm V e) (l : W ⊆ V) : HasAnalyticLeadingTerm W e := h.imp fun _ h => ⟨analytic_mono₂ h.1 l, fun z m => h.2 z (l m)⟩

theorem HasAnalyticLeadingTerm.aeval {ι : Type} [Finite ι] {t : ι → Pt n → Cl} (h : ∀ i, HasAnalyticLeadingTerm V (t i)) (l : ∀ i, ∀ z ∈ V, ‖t i z‖₊ ≤ 1) (F : MvPolynomial ι ℤ) :
    HasAnalyticLeadingTerm V fun z => aeval (t · z) F := by
  choose g a k using h
  exact ⟨_, analytic_mvPolynomial_eval a (F.map (algebraMap ..)), fun z m => MvPolynomial.eval_map _ (g · z) F ▸ .of_lt (aeval_lt F (l · z m) fun i => (k i z m).lt (l i z m))⟩

variable [NeZero n]

structure Edge (S W : Set (Pt n)) (T : Set (Pt n → Cl)) : Prop where
  affinoid : Affinoid W
  proper : Proper W ({t | ∀ z ∈ W, z ∈ S → ‖t z‖₊ < 1} ∪ T)
  finite : T.Finite
  hasAnalyticLeadingTerm₂ : ∀ t ∈ T, HasAnalyticLeadingTerm W t ∧ ∀ z ∈ W, ‖t z‖₊ ≤ 1

theorem proper_trans (h : Proper W T) (k : ∀ t ∈ T, (∀ z ∈ W, ‖t z‖₊ ≤ 1) → Over W U t) : Proper W U := by
  refine Proper.trans (T := {t ∈ T | ∀ z ∈ W, ‖t z‖₊ ≤ 1}) (fun f a l => ⟨l, ?_⟩) fun t m => k t m.1 m.2
  rw [show {t ∈ {t ∈ T | ∀ z ∈ W, ‖t z‖₊ ≤ 1} | ∀ z ∈ W, ‖t z‖₊ ≤ 1} = {t ∈ T | ∀ z ∈ W, ‖t z‖₊ ≤ 1} from sep_eq_self_iff_mem_true.2 fun _ => And.right]
  exact (h f a l).out

namespace Edge

theorem subset (h : Edge S W T) (l : W ∩ V ⊆ S) : Edge V W T :=
  { h with proper := proper_trans h.proper fun _ m => .of_mem (m.imp_left fun k z a b => k z a (l ⟨a, b⟩)) }

theorem drop (h : Edge S W (insert e T)) (l : ∀ z ∈ W, z ∈ S → ‖e z‖₊ < 1) : Edge S W T :=
  ⟨h.affinoid, proper_trans h.proper fun _ m => .of_mem (by obtain m | rfl | m := m; exacts [.inl m, .inl l, .inr m]), finite_insert.1 h.finite, fun t m => h.hasAnalyticLeadingTerm₂ t (.inr m)⟩

theorem sep (h : Edge S W T) (a : Analytic W g) (b : Analytic W f) (l : ∀ z ∈ W, ‖g z‖₊ ≤ ‖f z‖₊ → 1 ≤ ‖f z‖₊ ∧ ‖g z / f z - e z‖₊ < 1) :
    Edge S {z ∈ W | ‖g z‖₊ ≤ ‖f z‖₊} (insert e T) := by
  have p := h.proper.sep h.affinoid b (fun _ : Unit => a) one_pos fun z m k => (l z m (k ())).1
  simp only [forall_const] at p
  have o (z) (m : z ∈ {z ∈ W | ‖g z‖₊ ≤ ‖f z‖₊}) : ‖e z‖₊ ≤ 1 := (nn_le_iff (l z m.1 m.2).2.le).1 (by simpa using div_le_one_of_le₀ m.2 zero_le)
  refine ⟨affinoid_sep h.affinoid a b 0 fun z m k => by simp [l z m k], proper_trans p ?_, h.finite.insert e, forall_mem_insert.2 ⟨⟨?_, o⟩, fun t m => ?_⟩⟩
  · rintro t ((m | m) | ⟨-, rfl⟩)
    exacts [.of_mem (.inl fun z k => m z k.1), .of_mem (.inr (.inr m)), fun _ => (Over.of_mem (.inr (.inl rfl)) o).congr fun z m => (l z m.1 m.2).2]
  · exact ⟨_, analytic_mul₂ (analytic_mono₂ a (sep_subset ..)) (analytic_inv₂ (analytic_mono₂ b (sep_subset ..)) ⟨1, one_pos, fun z m => (l z m.1 m.2).1⟩), fun z m => (Akin.of_lt (l z m.1 m.2).2).symm⟩
  · exact ⟨(h.hasAnalyticLeadingTerm₂ t m).1.subset (sep_subset ..), fun z k => (h.hasAnalyticLeadingTerm₂ t m).2 z k.1⟩

theorem le (h : Edge S W T) : HasAnalyticLeadingTerm W e → Edge S {z ∈ W | ‖e z‖₊ ≤ 1} (insert e T) := fun ⟨g, a, k⟩ => by
  convert h.sep a (analytic_const 1) (e := e) fun z m => by simpa using (k z m).symm.lt using 1
  exact sep_ext_iff.2 fun z m => by simp [(k z m).le_iff]

theorem ge (h : Edge S W T) : HasAnalyticLeadingTerm W e → Edge S {z ∈ W | 1 ≤ ‖e z‖₊} (insert e⁻¹ T) := fun ⟨g, a, k⟩ => by
  convert h.sep (analytic_const 1) a (e := e⁻¹) fun z m l => ?_ using 1
  · exact sep_ext_iff.2 fun z m => by simp [(k z m).ge_iff]
  rw [nnnorm_one] at l
  have o := (k z m).ge_iff.2 l
  rw [one_div, Pi.inv_apply, inv_sub_inv (Rigid.ne_of_le one_pos l) (Rigid.ne_of_le one_pos o), nnnorm_div, nnnorm_mul, div_lt_one (by positivity)]
  exact ⟨l, ((k z m).trans_eq (max_eq_right o)).trans_le (le_mul_of_one_le_left' l)⟩

theorem all (h : Edge S W T) (f : U.Finite) (k : ∀ e ∈ U, HasAnalyticLeadingTerm W e) : Edge S {z ∈ W | ∀ e ∈ U, ‖e z‖₊ ≤ 1} (T ∪ U) := by
  induction U, f using Finite.induction_on with
  | empty => simpa
  | insert _ _ i => convert (i fun e m => k e (.inr m)).le ((k _ (.inl rfl)).subset (sep_subset ..)) using 1 <;> grind

theorem exists_of_bounded (h : Bounded S) : ∃ W ⊇ S, Edge S W ∅ :=
  let ⟨W, _, a, l, p, k⟩ := h.exists_proper; ⟨W, l, a, proper_trans p fun t m => .of_mem (.inl fun z _ => k t m z), finite_empty, nofun⟩

theorem toProper (h : Edge S W T) (l : W ⊆ S) : Proper W T := proper_trans h.proper fun _ m b => m.elim (fun k => .of_lt fun z m => k z m (l m)) (.of_mem · b)

theorem peak (h : Edge S W T) (l : W ⊆ S) (r : Rough W σ E) (p : 0 < E) {x} (m : x ∈ W) :
    ∃ (𝒰 : Ultrafilter (Pt n)) (t : Fin (2 * n - 1) → _), (∀ i, t i ∈ T) ∧ Free 𝒰.1 t ∧ ∀ᶠ z in 𝒰, z ∈ W ∧ σ x - 3 * E ≤ σ z := by
  by_contra no
  have := h.finite.to_subtype
  have k (t : Fin (2 * n - 1) → T) : ∃ F, Prim F ∧ ∀ z ∈ W, 1 ≤ ‖aeval (fun i => (t i).1 z) F‖₊ → σ z < σ x - 3 * E := by
    by_contra! k
    obtain ⟨𝒰, m, f⟩ := exists_free (t := fun i => (t i).1) (P := {z ∈ W | σ x - 3 * E ≤ σ z}) (fun z m i => (h.hasAnalyticLeadingTerm₂ _ (t i).2).2 z m.1) fun F p =>
      (k F p).imp fun _ h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩
    exact no ⟨𝒰, _, fun i => (t i).2, f, m⟩
  choose F q k using k
  obtain ⟨f, a, u, o, lo, hi⟩ := r x m _ _ (fun _ => σ x - 3 * E) fun t : Fin (2 * n - 1) → T =>
    ⟨(h.ge (.aeval (fun i => (h.hasAnalyticLeadingTerm₂ _ (t i).2).1) (fun i => (h.hasAnalyticLeadingTerm₂ _ (t i).2).2) (F t))).affinoid, sep_subset .., fun z m => (k t z m.1 m.2).le⟩
  obtain ⟨𝒰, t, b, c, e⟩ := (h.toProper l).shilov_exists_max_at_free_vertex h.affinoid a ⟨x, m⟩
  obtain ⟨z, c, w, e⟩ := ((c _ (q fun i => ⟨_, b i⟩)).and e).exists
  nlinarith [negPower_le_negPower.1 ((lo.trans (e x m)).trans (hi (fun i => ⟨_, b i⟩) z ⟨w, c.ge⟩))]

end Edge

end SteinbergForms.Leaf.Potential
