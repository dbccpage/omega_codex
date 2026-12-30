import Gln.GaussianModel.Varieties.Fibre.Generic.AlgebraicExtension
import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.Ideal
import Gln.GaussianModel.Varieties.CycleClasses.BoundedFamilies
import Gln.GaussianModel.Varieties.Product.OmegaSheafSpan

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function Jets Finset
open CategoryTheory hiding Mod

variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S T : Blocks} {Y Z : Variety Qbar} [e : Embedded Y S] [e' : Embedded Z T]

theorem ord_layer_prod (s t) : ClassSpace.ord R ((Embedded.prod (e := e) (e' := e')).layer (Sum.elim s t)) = ClassSpace.pull (Y.fst Z) (.ord R (e.layer s)) * ClassSpace.pull (Y.snd Z) (.ord R (e'.layer t)) := by
  let E : Embedded (Y.prod Z) _ := .prod
  have key {X U} [e : Embedded X U] (π : Map (Y.prod Z) X) [π.Linear] (s) : letI B := (diagonal (Y.prod Z)).pull ((π.prodMap π).pull ((X.prod X).O.sub (e.power s)))
      (Y.prod Z).BundleOfRank B #(orders s) ∧ ClassSpace.ord R B = ClassSpace.pull π (.ord R (e.layer s)) :=
    have i := ((π.prodMap π).pullComp ((X.prod X).O.sub (e.power s)) (diagonal _)).symm ≪≫ (diagonal X).pullComp _ π (by simp [Map.prodMap])
    ⟨((bundleOfRank_layer X s).pull π).of_equiv (LinearEquiv.ofBijective _ (bijective_hom i)).symm, (ClassSpace.ord_congr i).trans (by
      rw [← ClassSpace.times_one (bundleOfRank_layer X s).1, ClassSpace.pull_times _ π (bundleOfRank_layer X s).1, ClassSpace.pull_one, ClassSpace.times_one ((bundleOfRank_layer X s).1.pull _)])⟩
  have map {X U} [e : Embedded X U] (π : Map (Y.prod Z) X) [π.Linear] (s) : (e.power s).map (π.prodMap π).ring =
      ∏ i, .span (.range fun p : _ × _ => (π.prodMap π).ring (e.minor i p.1 p.2)) ^ s i := by
    rw [Embedded.power, ← Ideal.mapHom_apply, map_prod]; simp only [Ideal.mapHom_apply, Ideal.map_pow, Embedded.diag, Ideal.map_span, ← Set.range_comp, comp_def]
  let u := ((Y.fst Z).prodMap (Y.fst Z)).pullMap (Mod.incl _ (e.power s)) ≫ (Map.pullStructureSheafIso _).hom
  let v := ((Y.snd Z).prodMap (Y.snd Z)).pullMap (Mod.incl _ (e'.power t)) ≫ (Map.pullStructureSheafIso _).hom
  let w := Mod.tensorMap u v ≫ (Mod.tensorLid _).hom
  have : w.hom.range = E.power (Sum.elim s t) := .trans (b := (u.hom.range * v.hom.range : Ideal _))
    (le_antisymm (fun _ ⟨m, o⟩ => o ▸ TensorProduct.inductionOn m (fun a b => Ideal.mul_mem_mul ⟨a, rfl⟩ ⟨b, rfl⟩) fun _ _ a b => by rw [map_add]; exact add_mem a b)
      (Ideal.mul_le.2 fun _ ⟨a, p⟩ _ ⟨b, q⟩ => ⟨a ⊗ₜ b, congr($p * $q)⟩)) <| by
    rw [range_pull_incl, range_pull_incl, map, map, Embedded.power, Fintype.prod_sum_type]
    simp only [Embedded.diag, Embedded.minor, map_sub, map_mul, Map.prodMap, pair_fst, pair_snd, show ∀ i j, (E.system (.inl i)).val j = (Y.fst Z).ring ((e.system i).val j) from
      fun _ _ => MvPolynomial.aeval_X .., show ∀ i j, (E.system (.inr i)).val j = (Y.snd Z).ring ((e'.system i).val j) from fun _ _ => MvPolynomial.aeval_X ..]; rfl
  let w' : _ ⟶ Mod.sub (Variety.O _) (E.power (Sum.elim s t)) := ⟨w.hom.codRestrict _ fun m => this.le ⟨m, rfl⟩, w.map_mem⟩
  let θ := ((diagonal _).pullTensor _ _).inv ≫ (diagonal (Y.prod Z)).pullMap w'
  have onto : Surjective θ.hom := (Map.pullLin_surjective _ (u := w'.hom) fun a => (this.ge a.2).imp fun _ => Subtype.ext).comp (bijective_hom (Map.pullTensor ..).symm).2
  obtain ⟨⟨a, p⟩, b, q⟩ := And.intro (key (Y.fst Z) s) (key (Y.snd Z) t)
  rw [← p, ← q, ClassSpace.ord_mul_bundle .of_finite b.1]
  refine (ClassSpace.ord_of_isoOn θ fun x _ => ?_).symm
  have c := bundleOfRank_layer (Y.prod Z) (Sum.elim s t)
  have := c.flat.free (Set.mem_univ x); have := (a.tensor b).flat.free (Set.mem_univ x)
  exact OrzechProperty.bijective_of_surjective_of_finrank_le _ (SurjOn.of_surjective onto x (Set.mem_univ x))
    (((a.tensor b).rank x).trans (.trans (by simp [card_orders]) (c.rank x).symm)).le

theorem ord_layers (t) : ClassSpace.ord R (layers Y t) = ∑ s ∈ below t, .ord R (e.layer s) := (ord_pi ..).trans (sum_coe_sort _ fun s => ClassSpace.ord R (e.layer s))

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R) (Y) {s : S.ι → ℕ}

abbrev volume (s : S.ι → ℕ) (i : ℕ) : ℝ := S.vol fun k => ((s * S.units (γ.n i)) k : ℕ)

omit [IsHard (lin R)] [AlgClosed R] in
theorem volume_eq (i) : volume γ s i = S.vol (s ·) * S.volAt (γ.n i) := by simp [Blocks.vol, Blocks.volAt, mul_pow, prod_mul_distrib]

def jetClass (s : S.ι → ℕ) : Λ Y γ := γ.limCl fun i => (volume γ s i)⁻¹ • .ord R (layers Y (s * S.units (γ.n i)))

omit [IsHard (lin R)] [AlgClosed R] in
theorem exists_good_thick (s : S.ι → ℕ) : ∃ C : ℕ, ∀ n > 0, ∀ g : (S.prod S).ι → ℤ, (∀ j, (C * (S.prod S).units n j : ℕ) ≤ g j) →
    ((Y.prod Y).O.sub (e.thick (s * S.units n))).Good (Embedded.degree g) := by
  obtain ⟨c, h⟩ := exists_thick Y
  refine (Finite.exists_le (c + s)).imp fun C l n p g k => ?_
  have (j : S.ι) : (c + s * S.units n) j ≤ C * S.units n j := by have := S.units_pos p j; have l := l j; simp at l ⊢; nlinarith
  have (g : S.ι → ℤ) (l : ∀ j, (C * S.units n j : ℕ) ≤ g j) : e.degree g = e.unit (c + s * S.units n) + e.unit fun j => (g j - (c + s * S.units n) j).toNat :=
    .trans (congrArg _ (funext fun j => by have := this j; have := l j; simp only [Pi.add_apply] at *; omega)) (map_add ..)
  exact (congrArg _ (Prod.ext (this _ (k <| .inl ·)) (this _ (k <| .inr ·)))).mpr
    ((h _).1 (Sum.elim (fun j => (g (.inl j) - (c + s * S.units n) j).toNat) fun j => (g (.inr j) - (c + s * S.units n) j).toNat))

theorem exists_lim_thick (s : S.ι → ℕ) : ∃ x, γ.LimCl (fun i => .ord R ((Y.prod Y).O.sub (e.thick (s * S.units (γ.n i))))) x ∧
    γ.LimCl (fun i => (volume γ s i)⁻¹ • .ord R (layers Y (s * S.units (γ.n i)))) ((S.vol (s ·))⁻¹ • Λ.push (Y.fst Y) (1 - x)) :=
  have l := (γ.boundedCl_ideal _ ((exists_good_thick Y s).imp fun _ h => .of_forall fun i => h _ (γ.pos i))).lim
  ⟨_, l, (((Germs.LimCl.one.sub l).push _).const_smul _).congr fun i => by
    rw [Product.ord_sub, sub_sub_cancel, ord_thick, volume_eq]; simp [CorrespondenceSpace.mult, smul_smul]; field_simp [γ.volAt_ne]⟩

theorem lim_jetClass (s : S.ι → ℕ) : γ.LimCl (fun i => (volume γ s i)⁻¹ • .ord R (layers Y (s * S.units (γ.n i)))) (jetClass Y γ s) :=
  have ⟨_, _, h⟩ := exists_lim_thick Y γ s; (congrArg _ h.limCl_eq).mpr h

variable (Z) in
theorem jetClass_prod (s t) : jetClass (Y.prod Z) γ (Sum.elim s t) = Λ.pull (Y.fst Z) (jetClass Y γ s) * Λ.pull (Y.snd Z) (jetClass Z γ t) :=
  (lim_jetClass _ γ _).unique (((lim_jetClass Y γ s).pull _).mul ((lim_jetClass Z γ t).pull _)) fun i => by
    simp only [map_smul, smul_mul_smul, ord_layers, map_sum, sum_mul_sum, ← sum_product', ← ord_layer_prod, ← mul_inv]
    refine congrArg₂ (·⁻¹ • ·) (Fintype.prod_sum_type _) (sum_equiv (.sumArrowEquivProdArrow ..) ?_ fun r _ => ?_)
    exacts [by simp [Blocks.units], congrArg (fun r => ClassSpace.ord R (Embedded.prod.layer r)) (Sum.elim_comp_inl_inr r).symm]

variable {Y γ} in
theorem isNilpotent_of_lim {c : ℕ → ClassSpace Y R} {x} (l : γ.LimCl c x) (h : ∀ i, c i ∈ nilradical _) : IsNilpotent x :=
  have : IsNoetherianRing (ClassSpace Y R) := .of_finite ℝ _
  (IsNoetherianRing.isNilpotent_nilradical (ClassSpace Y R)).imp fun N z => (l.pow N).unique .zero fun i => z.le (Ideal.pow_mem_pow (h i) N)

theorem unipotent_jetClass (mov : ∀ k, S.moving k) (pos : ∀ k, 0 < s k) : IsNilpotent ((∏ k, (S.factor k).d.factorial : ℝ) • jetClass Y γ s - 1) := by
  have one (d : ℕ) : Tendsto (fun t : ℕ => d.factorial * (∑ n ∈ range t, d.multichoose n : ℝ) / t ^ d) atTop (𝓝 1) := by
    refine Tendsto.congr' (f₁ := fun t : ℕ => ∏ i ∈ range d, (1 + i / t : ℝ)) ((eventually_gt_atTop 0).mono fun | t + 1, _ => ?_)
      (by simpa using tendsto_finsetProd (range d) fun i _ => (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).const_add 1)
    beta_reduce
    rw [← Nat.cast_sum, ← Nat.cast_mul, Nat.sum_range_multichoose, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    simp [one_add_div (t.cast_add_one_ne_zero (R := ℝ))]
  have t := tendsto_finsetProd univ fun k _ => (one (S.factor k).d).comp (γ.tendsto.const_mul_atTop' (pos k))
  rw [prod_const_one] at t
  refine isNilpotent_of_lim (((lim_jetClass Y γ s).const_smul _).sub (one_smul ℝ (1 : Λ Y γ) ▸ Germs.LimCl.one.smul t)) fun i => ?_
  convert Submodule.smul_of_tower_mem (nilradical _) ((∏ k, (S.factor k).d.factorial : ℝ) * (volume γ s i)⁻¹)
    (sum_mem fun r (_ : r ∈ below (s * S.units (γ.n i))) => nilpotent_bundle (R := R) (bundleOfRank_layer Y r)) using 1
  rw [sum_sub_distrib, ← ord_layers, smul_sub, ← sum_smul, smul_smul, smul_smul]; congr 2
  simp [card_orders, prod_mul_distrib, prod_univ_sum, Blocks.vol, Blocks.units, mov, below]; ring

end GaussianVarieties.Fibre.Generic
