import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.FlagSums
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Factor.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Lemmas

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Nagata Stair Finset
variable {A : Multi} {n : ℕ} {α : Type}

theorem Multi.const_value {j : Fin n} {Y : (Fun A.k).Sub Unit} (y : (A.S j).V.const Y) : (A.var n).const (Fun.value A.k j Y) := by
  rw [Surf.const_eq] at y
  obtain ⟨Y, -, rfl⟩ := y
  rw [A.var_const]; exact ⟨Y, trivial, (Fun.value_const j Y).symm⟩

theorem rank_finsetProd {Ω : Lin} [Tensor Ω] (X : α → Sys Ω) (s : Finset α) : (∏ a ∈ s, X a).rank = ∏ a ∈ s, (X a).rank :=
  map_prod (⟨⟨Sys.rank, Sys.rank_one⟩, Sys.rank_mul⟩ : Sys Ω →* ℝ) X s

def flag {L : Lin} (N J : Fin n → L.Sub Unit) (Z : Fin n → ℕ → L.Sub Unit) (s : Finset (Fin n)) (j : Fin n) : ℕ → L.Sub Unit
  | 0 => N j
  | t + 1 => if j ∈ s then Z j t else J j

theorem flag_cases {L : Lin} {P : L.Sub Unit → Prop} {N J Z} {s : Finset (Fin n)} {j} (a : P (N j)) (b : P (J j)) (c : ∀ t, P (Z j t)) (t) : P (flag N J Z s j t) := by
  cases t; exact a; rw [flag]; split_ifs; exacts [c _, b]

namespace Factor

theorem on_source {K L : Ground} {O : Origin K} {z : α → Centre K L} {B l R u lam M C k m S} (Φ : Factor O z B l R u lam M C k m S) (i) :
    On S (Φ.N i) ∧ On S (Φ.A i) ∧ On S (Φ.Q i) :=
  ⟨On.mono (Φ.on_N i) Set.sdiff_subset, On.mono (Φ.on_A i) Set.sdiff_subset, On.mono (Φ.on_Q i) (Φ.testSites_subset i)⟩

variable {K : Fin n → Ground} {O : ∀ j, Origin (K j)} {z : ∀ j, α → Centre (K j) (A.ground j)} {B : Ball} {l : α → ℕ} {R C k m : ℕ} {u : ℕ → ℕ}
  {lam : ∀ j : Fin n, (A.S j).SystemClass₂} {M v W : ℝ} {S : Fin n → Set Site} (Φ : ∀ j, Factor (O j) (z j) B l R u (lam j) M C k m (S j))

def source (i : ℕ) := univ.inf fun j => Fun.value A.k j ((Φ j).N i)

def kernel (i : ℕ) := univ.sup fun j => Fun.value A.k j ((Φ j).A i)

def infFactorValues (i : ℕ) := univ.inf fun j => Fun.value A.k j ((Φ j).Q i)

def jets (i : ℕ) := univ.sup fun j => Fun.value A.k j ((Φ j).A' i)

def flags (a : α) (s : Finset (Fin n)) (i : ℕ) (j : Fin n) (t : ℕ) :=
  Fun.value A.k j (flag (fun j => (Φ j).N i) (fun j => (Φ j).J i) (fun j t => (Φ j).Z a t i) s j t)

def vanishing {q : ℕ} (e : Fin q → α) (s : Fin q → Finset (Fin n)) (i : ℕ) := source Φ i ⊓ univ.inf fun a => stair (flags Φ (e a) (s a) i) univ (R + 1)

theorem flags_anti (a s i j) : Antitone (flags Φ a s i j) := antitone_nat_of_succ_le fun t => (Fun.value A.k j).mono <| by
  cases t <;> simp only [flag] <;> split_ifs
  exacts [(Φ j).Z_le .., (Φ j).J_le _, (Φ j).anti _ _ (Nat.le_succ _), le_rfl]

theorem on_flags (a s i j t) : On (S j \ (Φ j).probe i) (flags Φ a s i j t) :=
  SitedFieldEmbedding.on _ (flag_cases (P := fun X => On _ X) ((Φ j).on_N i) ((Φ j).on_J i) ((Φ j).on_Z a · i) t)

structure Fine (i : ℕ) : Prop where
  N (j : Fin n) : (A.S j).V.const ((Φ j).N i)
  J (j : Fin n) : (A.S j).V.const ((Φ j).J i)
  Z (j : Fin n) (a t) : (A.S j).V.const ((Φ j).Z a t i)
  before (j : Fin n) : (sys ((Φ j).N i) ((Φ j).A i)).Over (A.S j).V.const (A.S j).V.field
  after (j : Fin n) : (sys ((Φ j).Q i ⊓ (Φ j).N i) ((Φ j).A' i)).Over (A.S j).V.const (A.S j).V.field

theorem rational_before (j) : (fam (A.ground j.1) u).Rational fun i => sys ((Φ j).N i) ((Φ j).A i) :=
  funext (Φ j).before ▸ ((Φ j).norm.1.pow _).mul (Φ j).rational

theorem rational_after (j) : (fam (A.ground j.1) u).Rational fun i => sys ((Φ j).Q i ⊓ (Φ j).N i) ((Φ j).A' i) :=
  funext (Φ j).after ▸ ((Φ j).norm.1.pow _).mul (Φ j).rational'

theorem fine : ∀ᶠ i in 𝒩, Fine Φ i := by
  filter_upwards [eventually_all.2 fun j => (Φ j).const_N, eventually_all.2 fun j => (Φ j).const_J, eventually_all.2 fun j => (Φ j).const_Z,
    eventually_all.2 fun j => (rational_before Φ j).over, eventually_all.2 fun j => (rational_after Φ j).over] with i using Fine.mk

variable {q : ℕ} (e : Fin q → α) (s : Fin q → Finset (Fin n))

theorem const_infFactorValues (i) : (A.var n).const (infFactorValues Φ i) := Class.finsetInf _ fun j _ => A.const_value ((Φ j).const_Q i)

theorem const_vanishing : ∀ᶠ i in 𝒩, (A.var n).const (vanishing Φ e s i) := (fine Φ).mono fun _ h =>
  Class.inf _ (Class.finsetInf _ fun j _ => A.const_value (h.N j)) <| Class.finsetInf _ fun _ _ => stair_mem _ fun j _ t =>
    A.const_value (flag_cases (P := fun X => (A.S j).V.const X) (h.N j) (h.J j) (h.Z j _) t)

variable (d : Pairwise fun i j => Disjoint (S i) (S j))
include d

theorem on_vanishing (j i) : On ((Φ j).probe i)ᶜ (vanishing Φ e s i) := by
  have sub (j') : S j' \ (Φ j').probe i ⊆ ((Φ j).probe i)ᶜ := fun x m p => by
    obtain rfl | ne := eq_or_ne j' j
    exacts [m.2 p, Set.disjoint_left.1 (d ne) m.1 ((Φ j).testSites_subset i p)]
  exact Class.inf _ (Class.finsetInf _ fun j _ => SitedFieldEmbedding.on _ (On.mono ((Φ j).on_N i) (sub j)))
    (Class.finsetInf _ fun _ _ => stair_mem _ fun j _ _ => On.mono (on_flags ..) (sub j))

theorem sys_source (i) : sys (source Φ i) (kernel Φ i) = ∏ j, (Fun.value A.k j).sysMap (sys ((Φ j).N i) ((Φ j).A i)) := by
  simp only [SitedFieldEmbedding.sysMap_sys]
  exact (prod_sys d (fun j => SitedFieldEmbedding.on _ ((Φ j).on_source i).1) (fun j => SitedFieldEmbedding.on _ ((Φ j).on_source i).2.1) _).symm

theorem sys_jets (i) : sys (infFactorValues Φ i ⊓ source Φ i) (jets Φ i) = ∏ j, (Fun.value A.k j).sysMap (sys ((Φ j).Q i ⊓ (Φ j).N i) ((Φ j).A' i)) := by
  simp only [SitedFieldEmbedding.sysMap_sys]
  rw [prod_sys d (fun j => SitedFieldEmbedding.on _ (Class.inf _ ((Φ j).on_source i).2.2 ((Φ j).on_source i).1))
    (fun j => SitedFieldEmbedding.on _ ((Φ j).on_A' i)), infFactorValues, source, ← inf_inf]
  simp [jets, Pi.inf_def]

theorem eventually_corank (a : α) (s : Finset (Fin n)) (M0 : 0 < M) (thin : l a ≤ M) (vol : ∀ j, Surf.dot (lam j) (lam j) / 2 = v) (v0 : 0 ≤ v) (w : 1 ≤ W)
    (mono : ∀ j, MonotoneOn (weights (O j) B R) (.Iio (R + 1))) : letI δ : ℝ := C / (R + 1) + 1 / k
    v + δ ≤ W → (∀ j, ∀ t ≤ R, weights (O j) B R t + δ ≤ W) → ∀ᶠ i in 𝒩, exc (source Φ i) (stair (flags Φ a s i) univ (R + 1)) ≤
      ((M ^ 2 * v) ^ #sᶜ * (l a ^ 2) ^ #s * low (fun j => weights (O j) B R) s (R + 1) + (M ^ 2) ^ n * (n * δ * W ^ n)) *
        (∏ j, (Φ j).κ i) * exc (source Φ i) (kernel Φ i) := by
  intro hv hw
  filter_upwards [eventually_all.2 fun j => (Φ j).few, eventually_all.2 fun j => (Set.finite_Iic R).eventually_all.2 ((Φ j).count a),
    fine Φ] with i few count o
  have pos (j) := (Sys.over_sys.1 (o.before j)).2.2
  have κ (j) := (Φ j).pad.unit_pos i
  let p (j) := M ^ 2 * ((Φ j).κ i * exc ((Φ j).N i) ((Φ j).A i))
  have p0 (j) : 0 < p j := mul_pos (by positivity) (mul_pos (κ j) (pos j))
  let c (j t) := (rk (flags Φ a s i j 0) - rk (flags Φ a s i j (t + 1))) / p j
  have ratio : (l a / M) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one M0).2 thin)
  have w0 (j t) (h : t < R + 1) : 0 ≤ weights (O j) B R t := mono j (a := 0) (by simp) h t.zero_le
  have le := low_le_add (s := univ) (c := c) (c' := fun j t => if j ∈ s then (l a / M) ^ 2 * weights (O j) B R t else v) (r := R + 1) (δ := C / (R + 1) + 1 / k)
    (fun j _ => ⟨fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_left (rk_mono (flags_anti Φ a s i j (by omega))) _) (p0 j).le,
      div_nonneg (sub_nonneg.2 (rk_mono (flags_anti Φ a s i j (by omega)))) (p0 j).le⟩)
    (fun j _ => by
      split_ifs
      exacts [⟨fun _ x _ y h => mul_le_mul_of_nonneg_left (mono j x y h) (sq_nonneg _), by simp [weights]⟩, ⟨monotoneOn_const, v0⟩]) w (by positivity)
    (fun j _ t h => by
      simp only [c, flags, flag, Emb.rk_eq]
      rw [div_le_iff₀ (p0 j)]
      split_ifs
      · refine ⟨?_, by grw [mul_le_of_le_one_left (w0 j t h) ratio]; exact hw j t (by omega)⟩
        have := count j t (show t ≤ R by omega)
        rw [colength_subsystemClassMk, div_le_iff₀ (pos j), mul_assoc] at this
        refine this.trans ((mul_le_mul_of_nonneg_right ?_ (mul_pos (κ j) (pos j)).le).trans_eq (mul_assoc ..))
        calc _ ≤ weights (O j) B R t * l a ^ 2 + C / (R + 1) * M ^ 2 + M ^ 2 / k := by rw [add_mul]; gcongr
          _ = _ := by field_simp; ring
      · have := few j
        rw [colength_subsystemClassMk, div_le_iff₀ (pos j)] at this
        refine ⟨this.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_add_of_nonneg_left (by positivity))) (p0 j).le)), hv⟩
        simp only [p, ← vol j]; ring) le_rfl
  have st := excess_staircase (A := fun _ => ⊥) (flags_anti Φ a s i) d (fun j t => On.mono (on_flags Φ a s i j t) Set.sdiff_subset) (fun _ => Class.bot _) univ
  have eq := st (R + 1)
  have eq₀ := st 0
  simp only [sup_bot, excess_bot₂, stair_zero, low_zero, sub_zero] at eq eq₀
  have : exc (source Φ i) (stair (flags Φ a s i) univ (R + 1)) = (∏ j, p j) * low c univ (R + 1) := by
    refine (excess_of_ge₂ (stair_le (flags_anti Φ a s i))).trans ?_
    simp only [eq, eq₀, ← low_mul, c, mul_div_cancel₀ _ (p0 _).ne', sub_sub_cancel]
  rw [this, ← Sys.rank_sys (source Φ i), sys_source Φ d, rank_finsetProd]
  refine (mul_le_mul_of_nonneg_left le (prod_nonneg fun j _ => (p0 j).le)).trans_eq ?_
  have split : (M ^ 2) ^ n = (M ^ 2) ^ #sᶜ * (M ^ 2) ^ #s := by simp [← pow_add]
  rw [low_ite (c := fun j t => _ * weights (O j) B R t), low_mul]
  simp only [p, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, SitedFieldEmbedding.sysMap_sys, Sys.rank_sys, Emb.excess_hom_eq, split, div_pow, mul_pow]
  field_simp

end Factor
end RankTwoForms.Hybrid
