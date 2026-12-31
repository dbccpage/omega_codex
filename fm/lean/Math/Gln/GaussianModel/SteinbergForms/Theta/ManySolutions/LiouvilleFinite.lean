import Gln.GaussianModel.SteinbergForms.Theta.ManySolutions.LiouvilleSolutions
import Gln.GaussianModel.SteinbergForms.Theta.SolutionCounts
import Gln.GaussianModel.SteinbergForms.Legs.Places.PrimeOfPlace
import Gln.GaussianModel.MaassForms.AdicConstants.BoundedMatrices

noncomputable section
namespace SteinbergForms.Theta.Many
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields Lin.Sub Maass Filter Finset NumberField
open Maass.Legs (primesAbove mem_primesAbove)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} [Fintype α] {U V : L.Div} {f : α → L.Map Unit Unit} {Y : α → L.Sub Unit} {s H : ℝ}

theorem solves_of_model (p : PosDiv V) (d : U ⊓ V = 0) (m : ∀ a, (f a).Mor 0 fun _ => U) (i : ∀ a, Indep (f a).graph (Y a)) {J : Legs.Model L α} (o : J.config.Off Y)
    (e : ∀ a, distAt V (J.graph a) (f a).graph ≤ 0) (l : s ≤ J.config.count Y) : Solves (.tuple f) V (.pi Y) s := by
  have u : 0 ≤ U := d ▸ inf_le_left
  obtain ⟨F, r, graph⟩ := exists_reduces (.tuple (E := fun _ => U) m) d
  choose g rg eg using fun a => exists_reduces (m a) d
  rw [Solves, ← mul_rk_map_red p.nonneg, Lax.map_prod, ← graph, rk_map_graph_prod, (red V).rk_eq]
  refine mul_le_mul_of_nonneg_left (sub_le_sub_left (l.trans ?_) _) p.pos.le
  rw [Config.count_eq o, ← (red V).rk_eq, Lax.map_pi]
  refine rk_mono fun x k => Lin.Map.mem_preimage.2 (Lin.Sub.mem_pi.2 fun a => ?_)
  have sup : red V (J.config.ker a) ⊔ red V (Y a) = red V (J.config.ker a ⊔ Y a) :=
    eq_of_le_of_rk_le (sup_le ((red V).mono le_sup_left) ((red V).mono le_sup_right)) <| by
      have := rk_sup_add_inf (red V (J.config.ker a)) (red V (Y a))
      rw [← show red V (J.config.ker a ⊓ Y a) = red V (J.config.ker a) ⊓ red V (Y a) by simpa using red_inf_pow (V := V) (o.indep a a)] at this
      simp only [(red V).rk_eq] at this ⊢; linarith [rk_sup_add_inf (J.config.ker a) (Y a)]
  have le : red V (J.config.ker a) ⊔ red V (Y a) ≤ (g a).preimage (red V (Y a)) := by
    refine sup_le (((red V).comap_le _ _).trans fun x k => ?_) fun x k => Lin.Map.mem_preimage.2 ((rg a).mapsTo
      (fun x k => ((Adic.image_of_indep (i a)).le (Lin.Map.mem_image.2 ⟨x, k, rfl⟩)).2) x k)
    rw [dist_le_zero.1 ((distAt_eq p ..).ge.trans (e a)), ← eg] at k
    simp [show g a x = 0 by simpa [Lin.Map.mem_graph] using! k]
  have same : g a x = fun i => F x (a, i) := congrFun ((rg a).unique (v' := fun x i => F x (a, i)) (by simpa using (Reduction.Reduces.mat (.pull fun u : Unit => (a, u))).comp r)) x
  exact same ▸ Lin.Map.mem_preimage.1 (le (sup ▸ (red V).mono (Config.sol_le _ Y a) k))

theorem exists_layer (p : Nat.Primes) {Q : L.Div → Prop} (h : ∀ P : Legs.Prime, P.p = p → ∃ n, Q (W.splitting.part n (P.under (algebraMap _ Qbar)))) :
    ∃ n, ∀ v ∈ primesAbove (layer n) p, ∃ V ≥ W.splitting.part n v, Q V := by
  by_contra! bad
  choose v mem bad using bad
  have lift (n) : ∃ P : Legs.Prime, P.p = p ∧ P.under (algebraMap _ Qbar) = v n := by
    obtain ⟨I, i, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 Qbar) (v n).asIdeal (by simp)
    exact ⟨⟨p, I, by simpa [← e] using mem_primesAbove.1 (mem n)⟩, rfl, IsDedekindDomain.HeightOneSpectrum.ext e⟩
  choose P eq under using lift
  let I : Ideal (𝓞 Qbar) := ⟨⟨⟨{x | ∀ᶠ n in hyperfilter ℕ, x ∈ (P n).ideal}, fun a b => (a.and b).mono fun _ h => add_mem h.1 h.2⟩, by simp⟩,
    fun c _ h => h.mono fun _ => Ideal.mul_mem_left _ c⟩
  have : I.IsPrime := ⟨I.ne_top_iff_one.2 fun h => h.exists.elim fun n => (P n).ideal.one_notMem, fun h => Ultrafilter.eventually_or.1 (h.mono fun n => (P n).isPrime.2)⟩
  obtain ⟨m, good⟩ := h ⟨p, I, .of_forall fun n => eq n ▸ (P n).mem⟩ rfl
  obtain ⟨u, -, often⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) (P := fun u n => (P n).under (algebraMap (layer m) Qbar) = u)
    (primesAbove (layer m) p).finite_toSet).1 (.of_forall fun n => ⟨_, eq n ▸ (P n).under_mem _, rfl⟩)
  obtain ⟨n, e, l⟩ := (often.and (Nat.hyperfilter_le_atTop (eventually_ge_atTop m))).exists
  refine bad n _ ?_ good
  rw [← under n, show Legs.Prime.under ⟨p, I, _⟩ _ = (P n).under (algebraMap (layer m) Qbar) from .trans (IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x =>
    (eventually_congr (often.mono fun _ e => by rw [← e]; rfl)).trans eventually_const)) e.symm]
  exact (P n).part_le (algebraMap (layer n) Qbar) (IntermediateField.inclusion (layer_mono l)).toRingHom

theorem inf_smul {P Q : L.Div} (d : P ⊓ Q = 0) {x y : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) : x • P ⊓ y • Q = 0 := Subtype.ext <| funext fun v => by
  change min (x * P.1 v) (y * Q.1 v) = 0
  obtain ⟨a, b⟩ | ⟨a, b⟩ := min_eq_iff.1 (show min (P.1 v) (Q.1 v) = 0 from congr($d.1 v)) <;> simp [a] at b ⊢ <;> positivity

theorem le_count_of_specialises {I : Legs.Model L α} (e : ∀ a, I.graph a = (f a).graph) (pH : 0 ≤ H) (m : ∀ a, (f a).Mor 0 fun _ => H • W.rat.div none) (n : ∀ a, Neutral (Y a))
    {t : Finset Nat.Primes} {Δ ε : ℝ} (pos : 0 < Δ) (h : ∀ P : Legs.Prime, P.p ∈ t → ∃ c : Config L α, s ≤ c.count Y ∧ Legs.Specialises W P (Δ * Real.log P.p) c I ε) :
    (s - ε - I.config.count Y) * (Δ * ∑ p ∈ t, Real.log p) ≤ H := by
  have depth (p : Nat.Primes) : 0 < Δ * Real.log p := mul_pos pos p.2.log_pos
  have part (n v) : PosDiv (W.splitting.part n v) := ⟨W.splitting.part_nonneg n v, W.splitting.divisorDegree_part_pos ..⟩
  have mono {U V : L.Div} {c : ℝ} {X Z : L.Sub (Unit ⊕ Unit)} (p : PosDiv U) (z : 0 < c) (l : U ≤ V) (h : distAt (c • V) X Z ≤ 0) : distAt (c • U) X Z ≤ 0 :=
    have l : c • U ≤ c • V := fun v => mul_le_mul_of_nonneg_left (l v) z.le
    nonpos_of_mul_nonpos_right ((mul_distAt_mono (p.smul z).1 l X Z).trans (mul_nonpos_of_nonneg_of_nonpos (Divisors.degree_nonneg _ _ ((p.smul z).1.trans l)) h)) (p.smul z).2
  choose k V le J many near using fun p : t => exists_layer (W := W) p
    (Q := fun V => ∃ J : Legs.Model L α, s - ε ≤ J.config.count Y ∧ ∀ a, distAt ((Δ * Real.log p.1) • V) (J.graph a) (I.graph a) ≤ 0) fun P eq => by
    obtain ⟨c, l, J, below, near⟩ := h P (eq ▸ p.2)
    choose n near using fun a => (near a).2.2
    obtain ⟨k, le⟩ := Finite.exists_le n
    exact ⟨k, J, by linarith [below Y], fun a => eq ▸ mono (part ..) (depth _) (P.part_le _ (IntermediateField.inclusion (layer_mono (le a))).toRingHom) (near a)⟩
  let S := I.sites ∪ ⋃ (p : t) (v : primesAbove (layer (k p)) p), (J p v v.2).sites
  obtain ⟨g, off⟩ : ∃ g, ∀ a, On Sᶜ (perm g (Y a)) := by
    obtain ⟨g, o⟩ := Config.exists_off (⟨S, I.countable.union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => (J ..).countable), fun _ => ⊤,
      fun _ => GaussianFoundations.Class.top _⟩ : Config L Unit) Y
    exact ⟨g⁻¹, fun a => On.mono (On.image (o a) g⁻¹) (by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩)⟩
  have all : Solves (.tuple f) (∑ p ∈ t, (Δ * Real.log p) • W.splitting.div p) (.pi fun a => perm g (Y a)) (s - ε) :=
    .sum (fun p _ v => mul_nonneg (depth p).le (W.splitting.div_nonneg p v)) (fun p _ q _ n => inf_smul (W.splitting.div_inf n) (depth p).le (depth q).le) fun p i => by
      have sum := W.splitting.sum_part (primesAbove (layer (k ⟨p, i⟩)) p) fun _ => mem_primesAbove
      rw [← sum, smul_sum]
      refine .sum (fun _ _ => ((part ..).smul (depth p)).1) (fun _ _ _ _ n => inf_smul (W.splitting.part_inf n) (depth p).le (depth p).le) fun v j =>
        solves_of_model ((part ..).smul (depth p)) (inf_smul ?_ pH (depth p).le) m (fun a => On.indep_compl (On.mono (e a ▸ I.on a) Set.subset_union_left) (off a))
          (J := J ⟨p, i⟩ v j) (fun a => On.mono (off a) (Set.compl_subset_compl.2 fun _ h => .inr (Set.mem_iUnion₂.2 ⟨⟨p, i⟩, ⟨v, j⟩, h⟩)))
          (fun a => e a ▸ mono (part ..) (depth p) (le _ v j) (near _ v j a)) (by simpa using many _ v j)
      exact le_antisymm ((inf_le_inf_left _ ((single_le_sum (fun v _ => (part _ v).1) j).trans_eq sum)).trans_eq (W.rat.div_inf (by simp))) (le_inf (W.rat.div_nonneg _) (part ..).1)
  have mor := Lin.Map.Mor.tuple (E := fun _ => H • W.rat.div none) m
  have main := (all.le mor.bundle_graph₃ (GaussianFoundations.Class.pi _ fun a => by simpa using n a)).trans (ht_graph_le mor fun v => mul_nonneg pH (W.rat.div_nonneg _ v))
  have o : I.config.Off fun a => perm g (Y a) := fun a => On.mono (off a) (Set.compl_subset_compl.2 Set.subset_union_left)
  have ker (a) : I.config.ker a ⊔ perm g (Y a) = (f a).preimage (perm g (Y a)) := by
    rw [show I.config.ker a = (f a).ker by ext; simp [e, Lin.Map.mem_graph]; rfl, sup_comm, ← Lin.Map.preimage_image, Adic.image_of_indep (On.indep_compl (e a ▸ I.on a) (o a))]
    ext; simp
  rw [← Config.count_perm _ g, Config.count_eq o]
  convert main using 3
  · congr 1; ext x; simp only [Config.mem_sol, ker]; simp
  · simp [mul_sum, Wide.divisorDegree_div, W.unit_rat]
  · simp [Wide.divisorDegree_div, W.unit_rat]

end SteinbergForms.Theta.Many
