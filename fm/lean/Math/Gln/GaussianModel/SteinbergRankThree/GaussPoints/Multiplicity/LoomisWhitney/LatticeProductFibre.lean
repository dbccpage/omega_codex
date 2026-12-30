import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.LoomisWhitney.GeneralSection
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators

noncomputable section
namespace SteinbergRankThree.Gauss.LoomisWhitneyProductFibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset RankTwoForms RankTwoForms.ValuedField

variable {E : Lin} [Tensor E] [ValuedField E] {S T : Set Site} {M M' : E.Mod Unit} {u v : E.Map Unit Unit} {R R' G : E.Sub Unit}

omit [ValuedField E] in
theorem commute_of_indep {a b : E.Map Unit Unit} (h : Indep a.graph b.graph) : Commute a b := Lin.Map.ext fun x => by
  obtain ⟨y, k, e⟩ := mem_map.1 ((map_tens h .fst).le (show (fun p => Sum.elim x (b x) p.2) ∈ _ from mem_tens.2 ⟨by simp, fun _ => Lin.Map.mem_graph.2 rfl⟩))
  have e i : (fun u => y (.inl u, i)) = fun _ => Sum.elim x (b x) i := funext fun u => by simpa using congrFun e (u, i)
  have f i := Lin.Map.mem_graph.1 ((mem_tens.1 k).1 i)
  simp only [e] at f
  exact (f (.inr ())).trans ((Lin.Map.mem_graph.1 ((mem_tens.1 k).2 (.inr ()))).symm.trans (congrArg b (f (.inl ())).symm))

theorem act_mul_of_lies (o : On S u.graph) (m : Lies S M) (m' : Lies Sᶜ M') : u.act (M' * M) = M' * u.act M := by
  have i : Indep u.graph (span M') := by sites
  simp only [act_eq_relImage, mul_eq_smul]
  rw [smul_relImage, left_eq_inf, ← act_eq_relImage, pow_unit]
  grw [smul_le_span_pow, pow_unit, act_sub]
  refine sub.mono fun _ h => ?_
  obtain ⟨x, h, rfl⟩ := Lin.Map.mem_image.1 h
  obtain ⟨y, k⟩ := mem_map_fst.1 ((map_inf_pow i .fst).ge (show x ∈ _ by simpa))
  simp [Lin.Map.mem_graph] at k; exact k.1 ▸ mem_pow.1 k.2 (.inr ())

structure Chart (S : Set Site) (M : E.Mod Unit) (u : E.Map Unit Unit) : Prop where
  on : (On S).HasMap u
  act : u.act (ball 0) = M

theorem exists_chart (w : M ≲ ball 0) : ∃ u : E.Map Unit Unit, u.act (ball 0) = M := by
  obtain ⟨a, -, e, -⟩ := exists_act_lat_off (M := M) Set.countable_empty (by simp)
  obtain ⟨p, -, -, h⟩ := exists_proj_act (ball 0) (span M)
  exact ⟨a * p, by rw [act_mul, h, inf_comm]; exact e⟩

namespace Chart
variable (c : Chart S M u) (d : Chart T M' v)
include c

theorem lies : Lies S M := c.act ▸ Lies.act (by simp) c.on

theorem mono (l : S ⊆ T) : Chart T M u := ⟨On.mono c.on l, c.act⟩

theorem copy (g : Equiv.Perm Site) : Chart (g '' S) (move g M) ((perm g).onMap u) :=
  ⟨show On _ _ by simpa only [Hom.map_graph] using On.image c.on g, by simp [← c.act, move_act]⟩

theorem range : u.range = span M := by simp [← c.act]

theorem corank (R) : 1 - rk (red (u.preimage R)) = exc (span M) R := by
  simp [← c.range, u.rk_preimage]

include d

theorem commute (h : Disjoint S T) : Commute u v := commute_of_indep (On.indep c.on d.on h)

theorem mul (h : Disjoint S T) : Chart (S ∪ T) (M * M') (u * v) :=
  ⟨Class.HasMap.comp (P := On (S ∪ T)) (On.inl c.on) (On.inr d.on), by
    simpa [d.act, c.act, mul_comm M] using act_mul_of_lies (M := ball 0) c.on (by simp) (d.mono h.subset_compl_left).lies⟩

theorem preimage_le (h : Disjoint S T) (o : On Sᶜ R') (l : span M ⊓ R' ≤ R) : v.preimage R' ≤ (u * v).preimage R := by
  have e := congr(span $(act_mul_of_lies (M := ball 0) (M' := sub R') c.on (by simp) (by sites)))
  simp [c.act] at e
  exact fun x m => by simpa using l ((e.trans (inf_comm ..)).le (Lin.Map.mem_image.2 ⟨v x, by simpa using m, rfl⟩))

theorem gens_le (h : Disjoint S T) (o : On S G) :
    gens (M' * M) (M' * (M ⊓ sub (u.image G)) ⊔ sub R) ≤ 1 - rk (red G ⊔ red ((u * v).preimage R)) := by
  have m := c.lies
  have m' := d.lies
  have i : On S (u.image G) := c.on.image o
  have j : Lies S (u.act (lat G)) := Lies.act (by sites) c.on
  have e : v.act (lat G) = M' * lat G := by simpa [d.act, mul_comm M'] using act_mul_of_lies (M := ball 0) (M' := lat G) d.on (by simp) (by sites)
  have k := gens_relImage ((act_eq_relImage ..).symm.trans (c.mul d h).act) (M' * (M ⊓ sub (u.image G)) ⊔ sub R) 0
  rw [twist_zero, ← preact_eq_relPreimage] at k
  rw [mul_comm M' M, k]; gcongr
  · exact rk_le_one _
  refine sup_le ?_ ?_ <;> rw [← fib_lat, lead_zero] <;> gcongr <;> rw [← act_le_iff]
  · rw [act_mul, e, act_mul_of_lies c.on (by sites) (by sites)]
    exact le_sup_of_le_left (mul_le_mul_of_apart le_rfl (le_inf (c.act ▸ act_mono _ inf_le_right) (act_sub u G ▸ act_mono _ inf_le_left)))
  · exact le_sup_of_le_right (act_le_iff.2 (by rw [preact_sub]; exact inf_le_left))

end Chart

variable {α : Type} {P : α → Set Site} {I : α → E.Mod Unit} {a : α → E.Map Unit Unit}

theorem Chart.commutes (c : ∀ i, Chart (P i) (I i) (a i)) (d : Pairwise fun i j => Disjoint (P i) (P j)) (s : Set α) :
    s.Pairwise (Function.onFun Commute a) := fun i _ j _ n => (c i).commute (c j) (d n)

theorem Chart.prod (c : ∀ i, Chart (P i) (I i) (a i)) (d : Pairwise fun i j => Disjoint (P i) (P j)) (s : Finset α) :
    Chart (⋃ i ∈ s, P i) (∏ i ∈ s, I i) (s.noncommProd a (commutes c d s)) := by
  induction s using Finset.cons_induction with
  | empty => rw [noncommProd_empty]; exact ⟨.one, by simp⟩
  | cons i s n h =>
    rw [prod_cons, noncommProd_cons]
    exact ((c i).mul h (by simpa using fun j m => d (by grind))).mono (by simp)

theorem exists_generates {ε : ℝ} (p : 0 < ε) : ∃ σ > (0 : ℝ), ∀ {n : ℕ} {P : Fin n → Set Site} {S : Set Site} {I : Fin n → E.Mod Unit} {M : E.Mod Unit}
    {a : Fin n → E.Map Unit Unit} {v} {R R₀ : E.Sub Unit} {J : Fin n → E.Sub Unit} {r u : ℝ}, 0 < n → S.Countable → (∀ i, (P i).Countable) →
    (Pairwise fun i j => Disjoint (P i) (P j)) → (∀ i, Disjoint S (P i)) → Chart S M v → (∀ i, Chart (P i) (I i) (a i)) → r ∈ Set.Ioc 0 1 → 0 < u →
    |exc (span (M * ∏ i, I i)) R - u * r| ≤ σ * (u * r) →
    (∀ i, On (P i)ᶜ (J i) ∧ span (I i) ⊓ J i ≤ R ∧ |exc (span (M * ∏ j ∈ univ.erase i, I j)) (J i) - u| ≤ σ * u) →
    On (⋃ i, P i) R₀ → span M ⊓ R₀ ≤ R → exc (span (∏ i, I i)) R₀ ≤ ((1 + σ) * r) ^ n → ∃ i C, On (S ∪ ⋃ j ∈ univ.erase i, P j)ᶜ C ∧ rk C ≤ r ∧
      gens ((M * ∏ j ∈ univ.erase i, I j) * I i) ((M * ∏ j ∈ univ.erase i, I j) * (I i ⊓ sub C) ⊔ sub R) ≤ ε * (u * r) := by
  obtain ⟨σ, s, H⟩ := exists_section p
  refine ⟨σ, s, fun {n P S I M a v R R₀ J r u} n0 cS cP d dS c₀ c r0 u0 hR hJ o l h₀ => ?_⟩
  have dis (s : Finset (Fin n)) : Disjoint S (⋃ i ∈ s, P i) := by simp [dS]
  have dis' (i) : Disjoint (P i) (S ∪ ⋃ j ∈ univ.erase i, P j) := by simpa [(dS i).symm] using fun j n => d (Ne.symm n)
  have all (s) := c₀.mul (.prod c d s) (dis s)
  have one := Chart.prod c d univ
  have cU := cS.union (Set.countable_iUnion cP)
  rw [← (all univ).corank] at hR; rw [← one.corank] at h₀
  simp only [← (all _).corank] at hJ
  obtain ⟨i, G, g, e, k⟩ := H n0 cU (fun i => (Set.subset_iUnion P i).trans Set.subset_union_right) d r0 u0 hR (fun i => ⟨
    red.on (((all (univ.erase i)).mono (dis' i).subset_compl_left).on.preimage (hJ i).1), red.mono (by
      have := (c i).preimage_le (all _) (dis' i) (hJ i).1 (hJ i).2.1
      rwa [((c i).commute c₀ (dS i).symm).left_comm, mul_noncommProd_erase _ (mem_univ i) a (Chart.commutes c d _) (Chart.commutes c d _)] at this), (hJ i).2.2⟩)
    (red.on ((one.mono (by simp)).on.preimage o)) (red.mono (c₀.preimage_le one (dis _) (On.compl o (by simp [dS])) l)) h₀
  obtain ⟨T, t, cT, g'⟩ := On.exists_countable g
  obtain ⟨G, T', -, -, t', oG, -, rfl⟩ := exists_lift_fresh (Y := ⊤) cT cU (by simp) g' (by simp)
  have c' := (c i).mono (dis' i).subset_compl_right
  replace g : On (S ∪ ⋃ j ∈ univ.erase i, P j)ᶜ G := On.mono oG <| by
    have : ⋃ j ∈ univ.erase i, P j ⊆ ⋃ j, P j := Set.iUnion₂_subset_iUnion ..
    have x := dis' i; clear * - x this t t'; generalize ⋃ j ∈ univ.erase i, P j = A, ⋃ j, P j = B at *; grind
  exact ⟨i, _, c'.on.image g, (Lin.Map.rk_image_le ..).trans (by simpa using e.le), (c'.gens_le (all _) disjoint_compl_left g).trans (by
    rwa [((c i).commute c₀ (dS i).symm).left_comm, mul_noncommProd_erase _ (mem_univ i) a (Chart.commutes c d _) (Chart.commutes c d _)])⟩

end SteinbergRankThree.Gauss.LoomisWhitneyProductFibre
