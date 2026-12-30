import Gln.GaussianModel.RankTwo.Multipliers.Tails.NearlyGenericPoints
import Gln.GaussianModel.RankTwo.TameSystems.Norm.SubspaceTails
import Gln.GaussianModel.MaassForms.Variety.Cut.Systems

noncomputable section
namespace RankTwoForms.Tails
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Norms Lin.Sub Equiv Finset

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} (h : Height k F) {N A A' B C K P Q : Ω.Sub Unit} {V : Sys Ω} {u v ε : ℝ}

def low (u v : ℝ) (N A : Ω.Sub Unit) : ℝ := skewHt u v (h.emb (N ⊓ A))

def raw (u v : ℝ) (X : Sys Ω) : ℝ := low h u v X.source X.kernel

theorem raw_sys_eq_low (n : k N) (a : F A) : raw h u v (sys N A) = low h u v N A := by
  have le (g) (A : h.L.Sub Unit) : skewHt u v (perm g A) = skewHt u v A :=
    (Function.Surjective.iInf_congr (fun B : {B : h.L.Sub Unit // Bdl B} => (⟨perm g B.1, (subbundle_perm_iff g).2 B.2⟩ : {B : h.L.Sub Unit // Bdl B}))
      (fun B => ⟨⟨perm g⁻¹ B.1, (subbundle_perm_iff _).2 B.2⟩, by simp⟩) fun B => by simp [ht_perm g B.2]).symm
  obtain ⟨g, x, y⟩ := Sys.exists_perm N A
  rw [raw, low, x, y, ← Hom.map_inf, h.emb.map_perm g (F.inf (h.le n) a), le, low]

theorem low_mono (p : 0 ≤ u) (q : 0 ≤ v) (n : k N) (a : F A) (c : k C) (l : C ≤ N) : low h u v C A ≤ low h u v N A := by
  rw [low, show C ⊓ A = N ⊓ A ⊓ C by order, h.emb.map_inf (F.inf (h.le n) a) (h.le c)]
  exact skewHt_inf_neutral p q (h.neutral c) _

theorem low_move (p : 0 ≤ u) (q : 0 ≤ v) (n : k N) (a : F A) (a' : F A') (l : N ⊓ A ≤ A') :
    |low h u v N A - low h u v N A'| ≤ (u + v) * (exc N A - exc N A') := by
  have d : dist (h.emb (N ⊓ A)) (h.emb (N ⊓ A')) = exc N A - exc N A' := by
    rw [h.emb.dist_eq (F.inf (h.le n) a) (F.inf (h.le n) a'), dist_of_le (le_inf inf_le_left l), excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; ring
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', ← d]
  exact ⟨skewHt_le_add p q .., by rw [dist_comm]; exact skewHt_le_add p q ..⟩

theorem low_pieces (q : 0 ≤ v) (n : k N) (a : F A) (c : k C) (l : C ≤ N) : low h v v C A + low h v v N (A ⊔ C) ≤ low h v v N A := by
  have e {N A} (n : k N) (a : F A) : low h v v N A = exc N A * h.tilt (sys N A) v := by rw [h.excess_mul_tilt_eq_tiltHt n a q, low, skewHt_self, h.emb.map_inf (h.le n) a]
  rw [e c a, e n a, e n (Class.sup _ a (h.le c))]
  exact h.tilt_pieces n a c l q

variable [Complete Ω] (r : k.Rich)
include r

theorem exists_compl (c : k Q) (i : Indep A Q) : ∃ E, k E ∧ IsCompl Q E ∧ Indep A E := by
  obtain ⟨S, T, s, -, d, a, q⟩ := i.exists_countable
  obtain ⟨E, m, o, e⟩ := r.exists_isCompl_off (r.swaps_iff_le_exchangeable.1 r.swaps c) s (On.compl q d)
  exact ⟨E, m, e, S, a, o⟩

theorem low_tensor (p : 0 ≤ u) (q : 0 ≤ v) (n : k N) (a : F A) (c : k Q) (i : Indep (N ⊓ A) Q) : low h u v (N ⊓ Q) A = rk Q * low h u v N A := by
  obtain ⟨E, m, e, j⟩ := exists_compl r c i
  have f := F.inf (h.le n) a
  rw [low, inf_right_comm, h.emb.map_inf f (h.le c), skewHt_inf p q (h.neutral c) (h.neutral m) (isCompl_emb h (h.le c) (h.le m) e) (h.indep f (h.le c) i)
    (h.indep f (h.le m) j), h.emb.rk_eq (h.le c), low]

theorem exists_blade {R : Set Site} (c : R.Countable) (m : k V.source) (e : sys ⊤ B = V.fill k) (o : On Rᶜ B) :
    ∃ M D, sys M D = V ∧ M ⊓ B = M ⊓ D ∧ On Rᶜ M ∧ On Rᶜ D := by
  obtain ⟨M, D, s, i⟩ : ∃ M D, sys M D = V ∧ M ⊓ B = M ⊓ D := by
    obtain ⟨M, D, Z, -, -, z, s, f⟩ := Cut.exists_fill r m
    obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 (f.trans e.symm)
    exact ⟨perm g M, perm g D, by simpa, by rw [← Hom.map_inf, Cut.inf_fill z, Hom.map_inf]⟩
  obtain ⟨g, x, y⟩ := exists_perm_off_family (X := fun _ : Unit => B) c (fun _ => o) ![M, D]
  exact ⟨perm g M, perm g D, by simpa, by rw [← x (), ← Hom.map_inf, i, Hom.map_inf], y 0, y 1⟩

namespace Pt
variable {p : Pt k F} {J : Sys Ω → Sys Ω} (gives : p.Gives J) (gV : p.Gen ε V) (gL : p.Gen ε (sys N A)) (g : p.Gen ε (sys N A * V.fill k))
  (v0 : 0 ≤ v) (e0 : 0 ≤ ε) (oN : On p.sitesᶜ N) (oA : On p.sitesᶜ A)
include gives gV gL g v0 e0 oN oA

theorem blade (b : sys ⊤ B = V.fill k) (kC : k C) (kK : k K) (lC : C ≤ N) (lK : K ≤ N) (oB : On p.sitesᶜ B) (oC : On p.sitesᶜ C) (oK : On p.sitesᶜ K)
    (i : Indep N B ∧ Indep A B ∧ Indep C B) (f : F A') (l : A' ≤ p.value N A ⊔ p.part ⊓ K) :
    exc C A * (raw h v v (J V) + 2 * v * p.mass * V.rank) - v * p.mass * (10 * ε * exc N A * V.rank + 4 * exc K (A ⊔ B)) ≤
      low h v v (p.part ⊓ C) A' + 2 * v * exc (p.part ⊓ C) A' := by
  obtain ⟨S, s, _, _, _, _⟩ : ∃ S : Set Site, S.Countable ∧ On S N ∧ On S A ∧ On S C ∧ On Sᶜ B := by
    obtain ⟨_, _, x, -, _, _, _⟩ := i.1.exists_countable
    obtain ⟨_, _, y, -, _, _, _⟩ := i.2.1.exists_countable
    obtain ⟨_, _, z, -, _, _, _⟩ := i.2.2.exists_countable
    exact ⟨_, (x.union y).union z, by and_intros <;> sites⟩
  have rB : 1 - rk B = V.rank := by rw [← Cut.rank_fill r gV.over.source, ← b]; simp [exc]
  have fB := (Sys.over_sys.1 (b ▸ Norms.over_fill p.le r gV.over)).2.1
  obtain ⟨M, D, rfl, eq, _, _⟩ := exists_blade r (p.countable.union s) gV.over.source b (by apart)
  obtain ⟨T, t, _, _, _⟩ := Site.exists_large ((eventually_on M).and ((eventually_on D).and (eventually_on B)))
  have ⟨kN, fA, _⟩ := Sys.over_sys.1 gL.over
  have ⟨kM, fD, rM⟩ := Sys.over_sys.1 gV.over
  obtain ⟨a, ⟨⟨ka, la, ta⟩, ra⟩, _⟩ := p.exists_basis kC fA (p.countable.union (t.mono (Set.sdiff_subset (t := S))))
  rw [← b, Cut.sys_mul (by apart), inf_top_eq] at g
  rw [gives kM fD (by apart) (by apart), raw_sys_eq_low h (by member p) (by member p)]
  rw [Sys.rank_sys] at rB ⊢
  have hi := (g.bounds kK lK).1
  have lo := (g.bounds (k.inf kM ka) (by order)).2
  rw [Cut.excess_sup_of_indep₃ (N := N) (by apart) (by apart), rB] at hi lo
  rw [show exc (M ⊓ a) (A ⊔ B) = exc M D * rk a by rw [sup_comm, Cut.excess_inf_sup_of_indep (by apart), ta, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, eq], ← inf_assoc] at lo
  have v₁ : p.value N A ≤ p.value N (A ⊔ B) := p.value_mono kN fA kN (by member p) oN oA le_rfl (by order)
  have v₂ : p.value M D ⊓ a ≤ p.value N (A ⊔ B) := (p.value_const kM fD ka (by apart) (by apart) (by apart)).trans
    (p.value_mono (by member p) fD kN (by member p) (by apart) (by apart) (by order) (by order))
  have le := l.trans (sup_le_sup_right v₁ _)
  have sub : p.part ⊓ M ⊓ a ≤ p.part ⊓ C := inf_le_inf inf_le_left la
  have m₁ := (abs_le.1 (low_move h (N := p.part ⊓ M ⊓ a) v0 v0 (by member p) f (by member p) (inf_le_of_right_le le))).1
  have m₂ := (abs_le.1 (low_move h (N := p.part ⊓ M ⊓ a) (A := p.value M D) (A' := p.value N (A ⊔ B) ⊔ p.part ⊓ K) v0 v0 (by member p) (by member p)
    (by member p) (by order))).2
  rw [low_tensor h r v0 v0 (by member p) (by member p) ka (by apart), Cut.excess_inf_of_indep (A := p.value M D) (by apart) (by apart)] at m₂
  have μ0 := p.mass_pos
  have x := mul_le_mul_of_nonneg_left (gV.bounds kM le_rfl).1 (rk_nonneg a)
  have y := mul_le_mul_of_nonneg_left (ra ▸ excess_mono₃ lC le_rfl : rk a ≤ exc N A) (show 0 ≤ ε * (p.mass * exc M D) by positivity)
  rw [← ra]
  linear_combination low_mono h v0 v0 (by member p) f (by member p) sub + m₁ + m₂ + 2 * v * (x + y + excess_mono₃ sub (le_refl A')) +
    4 * v * (hi + lo + excess_le_excess_sup_add₂ (p.part ⊓ M ⊓ a) (p.part ⊓ K) (p.value N (A ⊔ B)))

theorem chain {j : ℕ} {B : Fin j → Ω.Sub Unit} (b : Knife k V B) (cut : IsCut k B (ε * exc N A) P N A) (oB : ∀ l, On p.sitesᶜ (B l)) (oP : On p.sitesᶜ P)
    (thin : V.rank < 1) (short : j * V.rank ≤ 1 / 2) (exact : ((1 - V.rank) ^ j - ε) * exc N A ≤ exc P A) :
    exc N A * ((1 - 4 * ε) * (1 - (1 - V.rank) ^ j) * (raw h v v (J V) / V.rank) - 28 * v * ε * p.mass) ≤ low h v v (p.part ⊓ N) (p.value N A ⊔ p.part ⊓ P) := by
  have ⟨kN, fA, rN⟩ := Sys.over_sys.1 gL.over
  have kP := cut.const
  have ρ0 := gV.over.pos
  have μ0 := p.mass_pos
  obtain ⟨K, kK, lP, lK, ind, oK, sum⟩ : ∃ K : Fin j → Ω.Sub Unit, (∀ l, k (K l)) ∧ (∀ l, P ≤ K l) ∧ (∀ l, K l ≤ N) ∧ (∀ l m, l ≠ m → Indep (K l) (B m)) ∧
      (∀ l, On p.sitesᶜ (K l)) ∧ ∑ l, exc (K l) (A ⊔ B l) ≤ ε * exc N A := by
    obtain ⟨K, kK, lP, lK, ind, sum⟩ := cut.exists_rel' kN
    obtain ⟨g, x, y⟩ := exists_perm_off_family (X := Sum.elim ![P, N, A] B) p.countable (by simp [Fin.forall_fin_succ, *]) K
    simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ] at x
    refine ⟨fun l => perm g (K l), by simpa, by rw [← x.1.1]; simpa, by rw [← x.1.2.1]; simpa, fun l m n => x.2 m ▸ (ind l m n).perm g, y, ?_⟩
    simpa only [← excess_perm₂ g (K _), Hom.map_sup, x.1.2.2.1, x.2] using sum
  obtain ⟨t, t0, e⟩ : ∃ t, 0 ≤ t ∧ raw h v v (J V) = t * V.rank := ⟨_, div_nonneg (skewHt_nonneg v0 v0 _) ρ0.le, (div_mul_cancel₀ _ ρ0.ne').symm⟩
  have key (s : Finset (Fin j)) (C) (σ : ℝ) (kC : k C) (lo : P ≤ C) (hi : C ≤ N) (oC : On p.sitesᶜ C) (i : ∀ l ∈ s, Indep C (B l))
      (le : σ * (1 - V.rank) ^ #s + ∑ l ∈ s, exc (K l) (A ⊔ B l) ≤ exc P A) : σ ≤ exc C A ∧
      σ * (1 - (1 - V.rank) ^ #s) * (t + 2 * v * p.mass) - v * p.mass * (10 * ε * exc N A * (#s * V.rank) + 4 * ∑ l ∈ s, exc (K l) (A ⊔ B l)) ≤
        low h v v (p.part ⊓ C) (p.value N A ⊔ p.part ⊓ P) + 2 * v * exc (p.part ⊓ C) (p.value N A ⊔ p.part ⊓ P) := by
    induction s using Finset.cons_induction generalizing C σ with
    | empty => exact ⟨le_trans (by simpa using le) (excess_mono₃ lo le_rfl), le_trans (by simp) (add_nonneg (skewHt_nonneg v0 v0 _) (mul_nonneg (by positivity) (exc_nonneg ..)))⟩
    | cons l s n ih =>
      simp only [mem_cons, forall_eq_or_imp, card_cons, sum_cons, pow_succ, Nat.cast_succ] at i le ⊢
      have one : (1 - V.rank) ^ #s ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have z := mul_nonneg (exc_nonneg (K l) (A ⊔ B l)) (sub_nonneg.2 one)
      have := kK l
      obtain ⟨x, y⟩ := ih (C ⊓ K l) (σ * (1 - V.rank) + exc (K l) (A ⊔ B l)) (by member p) (le_inf lo (lP l)) (inf_le_of_left_le hi) (Class.inf _ oC (oK l))
        (fun m o => (i.2 m o).inf_left (ind _ _ fun e => n (e ▸ o))) (by linarith)
      have share : σ ≤ exc C A := by
        have a := Cut.excess_inf_left_of_le (N := C ⊓ K l) (le_sup_left (a := A) (b := B l))
        have c := Cut.excess_inf_left_of_le (N := C) (le_sup_left (a := A) (b := B l))
        rw [b.excess_sup_eq_mul_rank l i.1 (cut.kernel l)] at c
        refine le_of_mul_le_mul_right ?_ (sub_pos.2 thin)
        linarith [excess_mono₃ (inf_le_right (a := C) (b := K l)) (le_refl (A ⊔ B l)), excess_mono₃ (inf_le_inf_right (A ⊔ B l) (inf_le_left (a := C) (b := K l))) (le_refl A)]
      have sub : p.part ⊓ (C ⊓ K l) ≤ p.part ⊓ C := inf_le_inf_left _ inf_le_left
      have piece := blade h r gives gV gL g v0 e0 oN oA (A' := p.value N A ⊔ p.part ⊓ P ⊔ p.part ⊓ (C ⊓ K l)) (b.copy l) kC (kK l) hi (lK l) (oB l) oC (oK l)
        ⟨cut.source l, cut.kernel l, i.1⟩ (by member p) (by have := lP l; order)
      rw [Cut.excess_sup_of_le₄ sub, e] at piece
      exact ⟨share, by linear_combination y + piece + low_pieces h (A := p.value N A ⊔ p.part ⊓ P) v0 (by member p) (by member p) (by member p) sub +
        (t + 2 * v * p.mass) * (z + V.rank * share)⟩
  have half := one_add_mul_le_pow (a := -V.rank) (by linarith) j
  rw [← sub_eq_add_neg] at half
  have := (key univ N ((1 - 4 * ε) * exc N A) kN cut.le le_rfl oN (fun l _ => cut.source l) (by
    rw [card_fin]; linear_combination sum + exact + 4 * ε * exc N A * (half + short))).2
  rw [card_fin] at this
  have rest := gL.excess_le_of_constant_le kN kP le_rfl cut.le
  rw [Cut.excess_sup_of_le₄ cut.le] at rest
  rw [e, mul_div_cancel_right₀ _ ρ0.ne']
  have time : 10 * (j * V.rank) ≤ 10 + 8 * (1 - V.rank) ^ j := by linarith
  linear_combination this + 2 * v * rest + 2 * v * p.mass * exact + 4 * v * p.mass * sum + v * p.mass * ε * exc N A * time

end Pt
end RankTwoForms.Tails
