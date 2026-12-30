import Gln.GaussianModel.FormsAsCovers.RankModules.Ultraproducts.Operators
import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Lin.Sub Filter Topology
open Grand.Volume (Exact)

variable {I : Type} [Countable I] (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)]

variable (K) in
theorem exists_ultraproductOpHom : ∃ φ : (∀ i, Op (K i)) →+* Op (FieldUltraproduct 𝒰 K), ∀ a, (φ a).graph = ulim 𝒰 fun i => (a i).graph := by
  have (a : ∀ i, Op (K i)) : ∃ b : Op _, b.graph = ulim 𝒰 fun i => (a i).graph := Op.exists_graph.2 (by rw [← ultralimit_map₂, ← ultralimit_comap]; simp)
  choose φ e using this
  refine ⟨.mk' ⟨⟨φ, Op.graph_inj.1 ?_⟩, fun a b => Op.graph_inj.1 ?_⟩ fun a b => Op.graph_inj.1 ?_, e⟩
  · simpa [e, Op.graph_one] using (ultralimit_natural₂ 𝒰 (K := K) (ι := Unit) (κ := Unit) (fun _ => ⊤) (fun _ => ⊤) (fun _ _ => relOfMat (1 : Mat Unit Unit)) (by simp)).2
  · simp only [e, Op.graph_mul, Pi.mul_apply]
    exact (ultralimit_natural₂ 𝒰 _ _ relComp (by simp)).2
  · change (φ _).graph = (φ a + φ b).graph
    simp only [e, Op.graph_add, Pi.add_apply]
    have := (ultralimit_natural₂ 𝒰 (fun i => (a i).graph) (fun i => (b i).graph)
      (fun X Y => (relOfMat (.fst + .snd : Mat (Unit ⊕ Unit) Unit)).relComp ((X.relProd Y).relComp (relOfMat (.pair 1 1 : Mat Unit _)))) (by simp)).2
    exact this

def ultraproductOpHom : (∀ i, Op (K i)) →+* Op (FieldUltraproduct 𝒰 K) := (exists_ultraproductOpHom 𝒰 K).choose

theorem graph_ultraproductOpHom (a : ∀ i, Op (K i)) : (ultraproductOpHom 𝒰 a).graph = ulim 𝒰 fun i => (a i).graph := (exists_ultraproductOpHom 𝒰 K).choose_spec a

theorem smul_ultraproductOpHom (g : Laurent.Sym) (a : ∀ i, Op (K i)) : g • ultraproductOpHom 𝒰 a = ultraproductOpHom 𝒰 fun i => g • a i := Op.graph_inj.1 (by simp [graph_ultraproductOpHom])

theorem tendsto_ultraproductOpHom (a : ∀ i, Op (K i)) : Tendsto (‖a ·‖) 𝒰 (𝓝 ‖ultraproductOpHom 𝒰 a‖) := by
  simpa only [← Op.rk_range, Op.range, graph_ultraproductOpHom, ultralimit_map₂] using tendsto_rk_ultralimit 𝒰 fun i => (a i).range

theorem lies_ultraproductOpHom {S} {a : ∀ i, Op (K i)} (h : ∀ i, Lies S (a i)) : Lies S (ultraproductOpHom 𝒰 a) :=
  Op.lies_iff.2 (graph_ultraproductOpHom 𝒰 a ▸ on_ultralimit (.of_forall fun i => Op.lies_iff.1 (h i)))

variable [∀ i, Complete (K i)] [∀ i, Products (K i)]

theorem ultraproductOpHom_surjective : Function.Surjective (ultraproductOpHom 𝒰 (K := K)) := fun a => by
  obtain ⟨Γ, -, e⟩ := exists_ultralimit_eq a.graph
  choose x l using fun i => Labels.exists_near_graph (Γ i)
  refine ⟨x, (Op.eq_of_graph_le ?_).symm⟩
  rw [graph_ultraproductOpHom, ← e, ultralimit_le_iff]
  have t := tendsto_rk_ultralimit 𝒰 fun i => Γ i ⊓ ker .fst
  have v : ulim 𝒰 (fun i => (ker .fst : (K i).Sub (Unit ⊕ Unit))) = ker .fst := by
    simpa using (ultralimit_comap (fun i => (⊥ : (K i).Sub Unit)) (.fst : Mat (Unit ⊕ Unit) Unit) : ulim 𝒰 _ = _)
  have z : rk (a.graph ⊓ ker .fst) = 0 := by simpa [Op.graph_fst, Op.rk_graph] using rk_exact .fst a.graph
  rw [ultralimit_inf, e, v, z] at t
  exact squeeze_zero (fun _ => exc_nonneg ..) l t

instance (priority := low) instProductsUProd : Products (FieldUltraproduct 𝒰 K) := by
  refine ⟨fun ι _ _ => ?_, fun g R ι _ Y c f _ => ?_⟩
  · choose Φ p _ using fun i => (Products.out (L := K i)).packings ι
    exact ⟨_, isPacking_ultralimit p, trivial⟩
  choose X _ e using fun m => exists_ultralimit_eq (Y m)
  choose Θ _ o p h using fun i => (Products.out (L := K i)).swaps g R (X · i) c f fun _ => trivial
  refine ⟨ulim 𝒰 Θ, trivial, on_ultralimit (.of_forall o), isPacking_ultralimit p, fun m => ?_⟩
  rw [← e, ← ultralimit_turn, ← ultralimit_perm]; simp only [h]

variable [Unbounded (𝒰 : Filter I)]

instance instExactUprod (k : ∀ i, SubField (K i)) [∀ i, Exact (k i)] : Exact (.uprod 𝒰 k) := by
  refine ⟨(SubField.Rich.uprod fun i => Exact.rich (k i)).packings, fun t _ c g R r fix => ?_⟩
  choose X _ e using fun a : Elem (FieldUltraproduct 𝒰 K) => exists_ultralimit_eq a.X
  choose θ m u o h using fun i => Exact.exchanges (k := k i) _ (Set.subset_univ _) (c.image fun a => ⟨X a i⟩) g R r fix
  refine ⟨ultraproductOpHom 𝒰 θ, ⟨_, inferInstance, m, (graph_ultraproductOpHom ..).symm⟩,
    Op.isPacking_graph.1 (graph_ultraproductOpHom 𝒰 θ ▸ isPacking_ultralimit fun i => Op.isPacking_graph.2 (u i)), lies_ultraproductOpHom 𝒰 o, fun a m => ?_⟩
  rw [graph_ultraproductOpHom, ← e, ← ultralimit_turn, ← ultralimit_perm]
  exact congrArg _ (funext fun i => h i _ ⟨a, m, rfl⟩)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω]

variable (Ω) in
theorem exists_toUltra : ∃ φ : Op (FieldUltrapower 𝒰 Ω) →ₒ UltraPower (Op Ω) 𝒰, ∀ a, φ (ultraproductOpHom 𝒰 a) = UltraPower.mk 𝒰 a := by
  have onto := ultraproductOpHom_surjective 𝒰 (K := fun _ => Ω)
  have rank (a : I → Op Ω) : ‖UltraPower.mk 𝒰 a‖ = ‖ultraproductOpHom 𝒰 a‖ := tendsto_nhds_unique (UltraPower.tendsto_rank 𝒰 a) (tendsto_ultraproductOpHom 𝒰 a)
  obtain ⟨φ, e⟩ : ∃ φ : Op (FieldUltrapower 𝒰 Ω) →+* UltraPower (Op Ω) 𝒰, ∀ a, φ (ultraproductOpHom 𝒰 a) = UltraPower.mk 𝒰 a :=
    ⟨_, RingHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv onto) ⟨UltraPower.mk 𝒰, fun a z => by
      rw [RingHom.mem_ker, ← norm_eq_zero, rank, RingHom.mem_ker.1 z, norm_zero]⟩⟩
  exact ⟨⟨φ, fun g => onto.forall.2 fun a => by rw [smul_ultraproductOpHom, e, e, UltraPower.smul_mk], onto.forall.2 fun a => by rw [e, rank]⟩, e⟩

def toUltra : Op (FieldUltrapower 𝒰 Ω) →ₒ UltraPower (Op Ω) 𝒰 := (exists_toUltra 𝒰 Ω).choose

@[simp] theorem toUltra_ultraproductOpHom (a : I → Op Ω) : toUltra 𝒰 (ultraproductOpHom 𝒰 a) = UltraPower.mk 𝒰 a := (exists_toUltra 𝒰 Ω).choose_spec a

end FormsAsCovers.Summit.Closed
