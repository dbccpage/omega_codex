import Gln.GaussianModel.MaassForms.RichFields.Mixture
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

namespace SteinbergRankThree.Separation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable {L : Lin} [Tensor L] {ι κ J N α : Type} [Finite ι] [Finite κ] [Fintype J] [DecidableEq J] [Fintype α] [Finite N] {S T : Set Site} {d ε : ℝ}

namespace Convert

theorem image_inf_pow {f : L.Map ι κ} {Y R} (i : Indep f.graph R) (j : Indep Y R) : f.image (Y ⊓ Lin.Sub.pow ι R) = f.image Y ⊓ R.pow κ := by
  have k : Indep (Y.comap .fst ⊓ f.graph) R := by indep
  have e : (Y.comap .fst ⊓ f.graph).map .fst = Y := by ext; rw [mem_map_fst]; simp
  conv_lhs => rw [← e, ← map_inf_pow k]
  conv_rhs => rw [Lin.Map.image, relImage, ← map_inf_pow k]
  ext y
  simp only [Lin.Map.mem_image, mem_map_fst, mem_map_snd, rel_inf, Lin.Map.rel_graph]
  grind

theorem image_inf {f : L.Map Unit Unit} {Y R} (i : Indep f.graph R) (j : Indep Y R) : f.image (Y ⊓ R) = f.image Y ⊓ R := by
  simpa using image_inf_pow i j

theorem pi_inf_pow (A : N → L.Sub ι) (Q : L.Sub Unit) : .pi A ⊓ Q.pow _ = .pi fun j => A j ⊓ Q.pow ι := by ext; simp [forall_and]

theorem excess_preimage₇ (f : L.Map ι κ) (X Y) : exc X (f.preimage Y) = exc (f.image X) Y := by
  have := f.rk_exact (X ⊓ f.preimage Y)
  rw [f.image_inf_preimage, inf_assoc, inf_eq_right.2 (f.preimage_mono bot_le)] at this
  linarith [f.rk_exact X, excess_eq_rank_sub_rank_inf₂ X (f.preimage Y), excess_eq_rank_sub_rank_inf₂ (f.image X) Y]

variable [Complete L] [IsRich L]

theorem exists_onto (c : S.Countable) {Y : N → L.Sub ι} {F : L.Sub κ} (y : ∀ i, On Sᶜ (Y i)) (o : On Sᶜ F) (r : ∀ i, rk F ≤ rk (Y i)) :
    ∃ f : L.Map ι κ, ∀ i R, On S R → f.image (Y i ⊓ Lin.Sub.pow ι R) = F ⊓ R.pow κ := by
  obtain ⟨f, -, l, e⟩ := rich_top.exists_general_map (Y := Y) (F := F) (fun _ => auxiliaryOperator_top) trivial
  have e i : f.image (Y i) = F := eq_of_le_of_rk_le ((f.image_mono le_top).trans l) (by simp [e, r])
  obtain ⟨g, x, k⟩ := exists_perm_off c (X := (Lin.Sub.pi Y).prod F) (by in_class) f.graph
  have x : (∀ i, perm g (Y i) = Y i) ∧ perm g F = F := by
    have := Fintype.ofFinite N
    rw [← dist_eq_zero, Lax.map_prod, Lax.map_pi, dist_prod, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_pi,
      sum_eq_zero_iff_of_nonneg fun _ _ => dist_nonneg] at x
    simpa using x
  refine ⟨(perm g).onMap f, fun i R s => ?_⟩
  rw [image_inf_pow (On.indep_compl s (by simpa using k)).symm (On.indep_compl s (y i)).symm]
  congr 1; simpa [x] using congr(perm g $(e i))

theorem exists_swap (A : N → L.Sub Unit) (g) (e : 0 < ε) : ∃ f : L.Map Unit Unit, ∀ i, dist (f.image (perm g (A i))) (A i) ≤ ε := by
  obtain ⟨Θ, -, -, p, h⟩ := rich_top.exists_swap_family (ι := fun _ => Unit) (X := fun i => perm g (A i)) (fun _ => auxiliaryOperator_top) g⁻¹ Set.countable_empty (by simp) e
  have t : Θ.map .fst = ⊤ := by rw [p.packs.map_fst, show packBase Θ = ⊤ from rk_eq_card.1 (by simp [p.rk_base])]; simp
  refine ⟨.ofGraph Θ t (le_bot_iff.1 fun y m => mem_bot.2 ((p.packs.zero_iff (mem_comap_inr.1 m)).1 rfl)), fun i => le_of_lt ?_⟩
  convert h i using 2
  · ext y
    simp only [Lin.Map.image, Lin.Map.graph_ofGraph, mem_relImage, turn, mem_pack, mem_packAlong, mem_left]
    exact ⟨fun ⟨x, a, b⟩ => ⟨fun _ => x (), fun _ => a, fun _ => b⟩, fun ⟨x, a, b⟩ => ⟨_, a (), b ()⟩⟩
  · simp

end Convert
open Separation.Convert

variable [Complete L] [IsRich L]

theorem exists_unmix (c : S.Countable) {Q : Partition L α} {R : L.Sub Unit} (q : Q.In (On Sᶜ)) (r : On Sᶜ R) (e : ∀ p, rk (Q p) = rk R) :
    ∃ f : L.Map Unit (α × Unit), Function.Injective f ∧ ∀ A : α → L.Sub Unit, (∀ p, On S (A p)) → f.image (Q.mix A) = .pi A ⊓ R.pow _ := by
  classical
  choose f h using fun p => exists_onto c (Y := fun _ : Unit => R) (fun _ => r) (q p) fun _ => (e p).le
  have k (A : α → L.Sub Unit) (o : ∀ p, On S (A p)) : (Lin.Map.cotuple f).image (.pi A ⊓ R.pow _) = Q.mix A := by
    have h p : (f p).image (A p ⊓ R) = A p ⊓ Q p := by simpa [inf_comm] using h p () _ (o p)
    simp [Lin.Map.cotuple, Convert.pi_inf_pow, h, Q.mix_unit, map_sumFst_pi]
  generalize Lin.Map.cotuple f = φ at k
  have t : φ.image (R.pow _) = ⊤ := by simpa using k (fun _ => ⊤) fun _ => Class.top _
  have z : R.pow _ ⊓ φ.ker = ⊥ := by
    have s : Fintype.card α * rk R = 1 := by simpa [e] using Q.sum_rk
    simpa [t, s] using φ.rk_exact (R.pow _)
  obtain ⟨ψ, p⟩ : ∃ ψ : L.Map Unit (α × Unit), ∀ x y, ψ x = y ↔ y ∈ R.pow _ ∧ φ y = x := by
    refine ⟨.ofGraph ((R.pow _).comap .snd ⊓ φ.graph.relSymm) ?_ ?_, fun x y => by rw [← Lin.Map.rel_graph, Lin.Map.graph_ofGraph]; simp⟩
    · rw [← t]; ext; rw [mem_map_fst]; simp
    · rw [← z]; ext; rw [mem_comap_inr]; simp
  refine ⟨ψ, fun x y e => ((p _ _).1 e).2.symm.trans ((p _ _).1 rfl).2, fun A o => ?_⟩
  rw [← k A o]; ext y
  simp only [Lin.Map.mem_image, Lin.Sub.mem_inf]
  grind

variable {A : N → J → L.Sub Unit} {g : J → Equiv.Perm Site} {F : Finset J} (c : S.Countable) (o : ∀ i j, On S (A i j))
  (h : Pairwise fun i j => Disjoint (g i '' S) (g j '' S)) (d0 : 0 ≤ d) (d1 : d ≤ 1) (r : ∀ i, ∀ j ∈ F, d ≤ rk (A i j))
include c o h d0 d1 r

theorem Convert.exists_letter (e : 0 < ε) (j) : ∀ᶠ T in Site.large, ∀ Q, On Tᶜ Q → rk Q = d ^ Fintype.card J → ∃ f : L.Map Unit Unit,
    ∀ i, dist (f.image (F.inf fun j => perm (g j) (A i j))) (A i j ⊓ Q) ≤ (if j ∈ Fᶜ then rk Q * rk (A i j) else 0) + ε := by
  obtain ⟨θ, s⟩ := exists_swap (A · j) (g j) e
  filter_upwards [eventually_on θ.graph, Site.eventually_subset c, Site.eventually_subset (c.image (g j))] with T t a b Q q k
  by_cases m : j ∈ F
  swap
  · exact ⟨0, fun i => by simp [m, dist_of_le, rk_bot, (On.indep_compl (On.mono (o i j) a) q).rk_inf, mul_comm, e.le]⟩
  have x i j := On.image (o i j) (g j)
  obtain ⟨f, p⟩ := exists_onto (c.image (g j)) (Y := fun i => (F.erase j).inf fun j => perm (g j) (A i j))
    (fun i => Class.finsetInf _ fun l n => On.compl (x i l) (h (ne_of_mem_erase n).symm)) (On.mono q (Set.compl_subset_compl.2 b)) fun i => by
      rw [rk_finsetInf_indep fun a _ b _ n => On.indep (x i a) (x i b) (h n), k]
      exact (pow_le_pow_of_le_one d0 d1 (card_le_univ (F.erase j))).trans (prod_const d ▸ prod_le_prod₀ (fun _ _ => d0) fun l n =>
        by simpa using r i l (mem_of_mem_erase n))
  refine ⟨θ.comp f, fun i => ?_⟩
  have p := p i _ (x i j)
  rw [pow_unit, inf_comm, ← inf_insert (f := fun j => perm (g j) (A i j)), insert_erase m, inf_comm] at p
  have y := On.mono (x i j) b
  rw [Lin.Map.image_comp, p, image_inf (On.indep_compl t q) (On.indep_compl y q),
    isProduct_inf.dist_eq (On.indep_compl (Class.HasMap.image t y) q) (On.indep_compl (On.mono (o i j) a) q)]
  simpa [m] using mul_le_mul (s i) (rk_le_one Q) (rk_nonneg _) e.le

theorem exists_convert (t : T.Countable) (e : 0 < ε) : ∃ (Q : L.Sub Unit) (f : L.Map Unit (J × Unit)), On Tᶜ Q ∧ rk Q = d ^ Fintype.card J / (Fintype.card J + 1) ∧
    ∀ i, dist (f.image (F.inf fun j => perm (g j) (A i j))) (.pi (A i) ⊓ Q.pow _) ≤ rk Q * ∑ j ∈ Fᶜ, rk (A i j) + ε := by
  obtain ⟨U, u, a, k⟩ := Site.exists_large ((Site.eventually_subset t).and (Filter.eventually_all.2 (exists_letter c o h d0 d1 r e)))
  obtain ⟨Q, -, q, s⟩ := (rich_top (Ω := L)).ample.exists_rk u (pow_nonneg d0 (Fintype.card J)) (pow_le_one₀ d0 d1)
  choose f k using fun j => k j Q q s
  set X := fun i => F.inf fun j => perm (g j) (A i j)
  obtain ⟨V, v, b, n, w, x, y⟩ := Site.exists_large <| (Site.eventually_subset t).and <| (eventually_on Q).and <|
    (Filter.eventually_all.2 fun j => eventually_on (f j).graph).and <|
    (Filter.eventually_all.2 fun i => eventually_on (X i)).and (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => eventually_on (A i j ⊓ Q))
  obtain ⟨R, -, z, p⟩ := (rich_top (Ω := L)).ample.exists_rk (t := (Fintype.card J + 1)⁻¹) v (by positivity) (inv_le_one_of_one_le₀ (by simp))
  have l : Fintype.card J * rk R ≤ 1 := p ▸ mul_inv_le_one_of_le₀ (by simp) (by positivity)
  obtain ⟨π, m⟩ := exists_onto v (Y := fun _ : Unit => (⊤ : L.Sub Unit)) (F := R.pow (J × Unit)) (fun _ => Class.top _) (Class.pow _ z) (by simpa)
  have n := (On.indep_compl n z).rk_inf
  refine ⟨Q ⊓ R, (Lin.Map.pi f).comp π, by sites, by rw [n, s, p, div_eq_mul_inv], fun i => ?_⟩
  have m : π.image (X i) = .pi fun _ => X i ⊓ R := by
    rw [← top_inf_eq (X i), ← pow_unit (X i), m () _ (x i)]; ext; simp [forall_and, and_comm, Unique.forall_iff]
  have d j : dist ((f j).image (X i ⊓ R)) (A i j ⊓ (Q ⊓ R)) = dist ((f j).image (X i)) (A i j ⊓ Q) * rk R := by
    rw [image_inf (On.indep_compl (w j) z) (On.indep_compl (x i) z), ← inf_assoc,
      isProduct_inf.dist_eq (On.indep_compl (Class.HasMap.image (w j) (x i)) z) (On.indep_compl (y i j) z)]
  have k := sum_le_sum (s := univ) fun j _ => k j i
  rw [sum_add_distrib, sum_ite_mem, univ_inter, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at k
  simp only [X] at m d
  simp only [Lin.Map.image_comp, m, Lin.Map.image_pi, pi_inf_pow, dist_pi, pow_unit, d, ← sum_mul, n]
  nlinarith [rk_nonneg R]

theorem exists_product_test (Y : L.Sub (J × Unit)) (e : 0 < ε) : ∃ Y' : L.Sub Unit, ∀ i,
    |exc (F.inf fun j => perm (g j) (A i j)) Y' - d ^ Fintype.card J / (Fintype.card J + 1) * exc (.pi (A i)) Y| ≤
      d ^ Fintype.card J / (Fintype.card J + 1) * ∑ j ∈ Fᶜ, rk (A i j) + ε := by
  obtain ⟨T, t, y⟩ := exists_on Y
  obtain ⟨Q, f, q, s, k⟩ := exists_convert c o h d0 d1 r (c.union t) e
  refine ⟨f.preimage (Y ⊓ Q.pow _), fun i => s ▸ le_trans ?_ (k i)⟩
  rw [excess_preimage₇, mul_comm, ← excess_inf_pow₃ (On.indep_compl (On.inl (Class.pi _ (o i))) q) (On.indep_compl (On.inr y) q), abs_sub_le_iff]
  generalize f.image _ = B, Lin.Sub.pi (A i) ⊓ _ = C, Y ⊓ _ = D
  constructor <;> linarith [excess_triangle₄ B C D, excess_triangle₄ C B D, excess_le_dist₂ B C, excess_le_dist₂ C B, dist_comm B C]

end SteinbergRankThree.Separation
