import Gln.GaussianModel.SteinbergRankThree.Adic.DeepReduction
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryMapLaws

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Half Filter
open GaussianFoundations.Motives (Qbar)

variable {I : Type} (𝒰 : Ultrafilter I) {K : I → Lin} [∀ i, Tensor (K i)]

namespace Place
variable {f g : ∀ i, (K i).Map Unit Unit}

open Classical in
def limMap (f : ∀ i, (K i).Map Unit Unit) : (FieldUltraproduct 𝒰 K).Map Unit Unit := if _ : HasLim fun i => (f i).graph then ultralimitMap 𝒰 f else 0

theorem limMap_eq (h : HasLim fun i => (f i).graph) : limMap 𝒰 f = ultralimitMap 𝒰 f := by simp [limMap, h]

theorem graph_limMap (h : HasLim fun i => (f i).graph) : (limMap 𝒰 f).graph = ulim 𝒰 fun i => (f i).graph := by rw [limMap_eq 𝒰 h, ultralimit_graph]

theorem limMap_ofMat (m : Mat Unit Unit) : limMap 𝒰 (K := K) (fun _ => .ofMat m) = .ofMat m := by rw [limMap_eq 𝒰 inferInstance, ultralimitMap_ofMat]

theorem limMap_mul (h : HasLim fun i => (f i).graph) (k : HasLim fun i => (g i).graph) : (limMap 𝒰 fun i => f i * g i) = limMap 𝒰 f * limMap 𝒰 g := by
  simp only [Lin.Map.mul_eq_comp]; rw [limMap_eq 𝒰 h, limMap_eq 𝒰 k, limMap_eq 𝒰 inferInstance, ultralimitMap_comp]

theorem limMap_add (h : HasLim fun i => (f i).graph) (k : HasLim fun i => (g i).graph) : (limMap 𝒰 fun i => f i + g i) = limMap 𝒰 f + limMap 𝒰 g := by
  have : HasLim fun i => ((f i).prod (g i)).graph := by simp only [Lin.Map.graph_prod]; infer_instance
  have : (ultralimitMap 𝒰 fun i => (f i).prod (g i)) = (ultralimitMap 𝒰 f).prod (ultralimitMap 𝒰 g) :=
    Lin.Map.graph_injective (by simp only [← ultralimit_graph, Lin.Map.graph_prod, ultralimit_relProd])
  simp only [Lin.Map.add_eq, Lin.Map.pair]
  rw [limMap_eq 𝒰 h, limMap_eq 𝒰 k, limMap_eq 𝒰 inferInstance]; simp only [ultralimitMap_comp, ultralimitMap_ofMat, this]

end Place
open Place

variable [Datum] {σ τ : Scale}

instance UProd.adicAction [∀ i, AdicAction σ (K i)] : AdicAction σ (FieldUltraproduct 𝒰 K) :=
  let 𝓜 i := AdicAction.matrices (K := K i)
  have l {ι : σ → Type} (R : Chart ι) {a} (h : Ordinary a) : HasLim fun i => ((𝓜 i).act (R.kernel a)).graph :=
    .of_on R.sites.countable_toSet fun i => (𝓜 i).on_act R h
  { matrices.act k := limMap 𝒰 fun i => (𝓜 i).act k
    matrices.act_unit := by simpa [Matrices.act_unit] using limMap_ofMat 𝒰 (K := K) 1
    matrices.act_congr R _ _ h k e := by simp only [fun i => (𝓜 i).act_congr R h k e]
    matrices.act_add R _ _ h k := by simp only [fun i => (𝓜 i).act_add R h k, limMap_add 𝒰 (l R h) (l R k)]
    matrices.act_mul R _ _ h k := by simp only [fun i => (𝓜 i).act_mul R h k, limMap_mul 𝒰 (l R h) (l R k)]
    matrices.act_tens R R' d _ _ h k := by simp only [fun i => (𝓜 i).act_tens R R' d h k, limMap_mul 𝒰 (l R h) (l R' k)]
    matrices.perm_act R g _ h := by
      have := l R h
      rw [graph_limMap 𝒰 (l R h), graph_limMap 𝒰 (l _ h), ← ultralimit_perm]; simp only [fun i => (𝓜 i).perm_act R g h]
    act_null R _ h n := by simpa [𝓜, AdicAction.act_null R h n] using limMap_ofMat 𝒰 (K := K) 0 }

instance hasLim_ordMap [∀ i, AdicAction σ (K i)] {ι : σ → Type} (R : Chart ι) (a : I → ∀ i, Matrix (ι i) (ι i) Cl) :
    HasLim fun i => (ordMap (K i) R (a i)).graph := .of_on R.sites.countable_toSet fun _ => on_ordMap ..

theorem graph_ordMap_uprod [∀ i, AdicAction σ (K i)] {ι : σ → Type} (R : Chart ι) (a) :
    (ordMap (FieldUltraproduct 𝒰 K) R a).graph = ulim 𝒰 fun i => (ordMap (K i) R a).graph := by
  rw [← graph_limMap 𝒰 inferInstance]; congr 1
  by_cases h : Ordinary a
  · simp only [ordMap_eq R h]; rfl
  · simpa [ordMap_of_not R h] using (limMap_ofMat 𝒰 (K := K) 0).symm

theorem Place.exists_num (n : I → Qbar →+* Cl) : ∃ num : Qbar →+* Cl, ∀ c, ∀ᶠ i in 𝒰, n i c = num c := by
  have (c : Qbar) : ∃ x ∈ (minpoly ℚ c).rootSet Cl, ∀ᶠ i in 𝒰, n i c = x :=
    (Ultrafilter.eventually_exists_mem_iff (Polynomial.rootSet_finite ..)).1 <| .of_forall fun i =>
      ⟨_, Polynomial.rootSet_mapsTo (n i).toRatAlgHom (Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c), minpoly.aeval ..⟩), rfl⟩
  choose f _ e using this
  refine ⟨.mk' ⟨⟨f, ?_⟩, fun x y => ?_⟩ fun x y => ?_, e⟩
  · obtain ⟨i, h⟩ := (e 1).exists; simp [← h]
  · obtain ⟨i, ⟨a, b⟩, c⟩ := (((e x).and (e y)).and (e (x * y))).exists; simp [← a, ← b, ← c]
  · obtain ⟨i, ⟨a, b⟩, c⟩ := (((e x).and (e y)).and (e (x + y))).exists; simp [← a, ← b, ← c]

variable {𝒰} in
theorem Place.eventually_comp {n : I → Qbar →+* Cl} {num : Qbar →+* Cl} (h : ∀ c, ∀ᶠ i in 𝒰, n i c = num c) {F : Type} [Field F] [NumberField F]
    (j : F →+* Qbar) : ∀ᶠ i in 𝒰, (n i).comp j = num.comp j := by
  obtain ⟨f, e⟩ : ∃ f, ∀ᶠ i in 𝒰, (n i).comp j = f := Ultrafilter.eventually_exists_iff.1 (by simp)
  obtain rfl : f = num.comp j := RingHom.ext fun x => by obtain ⟨i, rfl, h⟩ := (e.and (h (j x))).exists; exact h
  exact e

namespace Deep
variable {L : Lin} [World L] {W : AllFields τ L} {𝒱 : Ultrafilter ℕ} [∀ i, AdicAction (τ.outer 𝒱) (K i)] (D : ∀ i, Deep W 𝒱 (K i))

@[simps hat] def uprod : Deep W 𝒱 (FieldUltraproduct 𝒰 K) where
  free := (D (nonempty_of_neBot (𝒰 : Filter I)).some).free
  hat := .ulim 𝒰 (D · |>.hat)
  hat_sup x y := by simp only [Point.ultralimit_apply, fun i => (D i).hat_sup x y, ultralimit_sup]
  num := (exists_num 𝒰 (D · |>.num)).choose
  hat_act j _ R a l b := by
    rw [graph_ordMap_uprod, Point.ultralimit_apply]
    refine ultralimit_congr₄ ((eventually_comp (exists_num 𝒰 (D · |>.num)).choose_spec j).mono fun i e => ?_)
    rw [← e] at b ⊢; exact (D i).hat_act j R a l b

theorem eventually_num (c) : ∀ᶠ i in 𝒰, (D i).num c = (uprod 𝒰 D).num c := (exists_num 𝒰 (D · |>.num)).choose_spec c

theorem exists_faithful (h : ∀ {α β : Type} [Finite α] [Finite β] (f : Mat α β) (X : L.Sub α), ∀ᶠ i in 𝒰, rk (X.map f) ≤ rk (((D i).hat (udiag 𝒱 L X)).map f)) :
    ∃ F : Faithful W 𝒱 (FieldUltraproduct 𝒰 K), F.hat = .ulim 𝒰 (D · |>.hat) ∧ (∀ c, ∀ᶠ i in 𝒰, (D i).num c = F.num c) ∧
      ∀ {α : Type} [Finite α] (X : L.Sub α), F.emb X = ulim 𝒰 fun i => (D i).hat (udiag 𝒱 L X) := by
  refine ⟨⟨uprod 𝒰 D, ((uprod 𝒰 D).hat.comp (udiag 𝒱 L).toPoint).toSitedFieldEmbedding fun _ _ X Y => ?_, by simp⟩, rfl, eventually_num 𝒰 D, by simp⟩
  simpa [← Lin.Sub.sup_eq_map] using le_rk_ultralimit (h (.fst + .snd) (X.prod Y))

end Deep
end SteinbergRankThree
