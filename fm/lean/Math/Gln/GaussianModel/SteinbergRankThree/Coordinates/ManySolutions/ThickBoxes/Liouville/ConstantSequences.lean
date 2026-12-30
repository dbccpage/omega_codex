import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThickBoxes.Liouville.IntegralMatrices
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.MarkedConditions
import Gln.GaussianModel.SteinbergRankThree.Adic.DeepReduction
import Gln.GaussianModel.MaassForms.RichFields.Point

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thick.Liouville
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Motives Maass Maass.Adic NumberField Half
open Fintype (card)

variable {τ : Scale} {𝒱 : Ultrafilter ℕ} {J I : τ → Type} {K : Lin} [Tensor K]

variable (𝒱) in
@[simps sites] def lift (R : Chart J) : Chart fun i : τ.outer 𝒱 => J i.2 := ⟨R.sites, fun i => R.Copy i.2, fun i => R.emb i.2, R.inj⟩

theorem eventually_lift {p : τ → Prop} (h : ∀ᶠ i in τ.𝒰, p i) : ∀ᶠ i : ℕ × τ in (τ.outer 𝒱).𝒰, p i.2 := Scale.eventually_outer.2 (.of_forall fun _ => h)

theorem bounded_lift {k : Type} [NormedField k] {a : ∀ i, Matrix (J i) (I i) k} (h : Bounded a) : Bounded fun i : τ.outer 𝒱 => a i.2 :=
  h.imp fun _ => eventually_lift

def constants {k : Type} [NormedField k] (𝒜 : Adic (τ.outer 𝒱) k K) : Adic τ k K where
  act k := 𝒜.act fun i => k i.2
  act_unit := 𝒜.act_unit
  act_congr R _ _ h k e := 𝒜.act_congr (lift 𝒱 R) (bounded_lift h) (bounded_lift k) (eventually_lift e)
  act_add R _ _ h k := 𝒜.act_add (lift 𝒱 R) (bounded_lift h) (bounded_lift k)
  act_mul R _ _ h k := 𝒜.act_mul (lift 𝒱 R) (bounded_lift h) (bounded_lift k)
  act_tens R R' d _ _ h k := 𝒜.act_tens (lift 𝒱 R) (lift 𝒱 R') d (bounded_lift h) (bounded_lift k)
  perm_act R g _ h := 𝒜.perm_act (lift 𝒱 R) g (bounded_lift h)
  act_null R a h := 𝒜.act_null (lift 𝒱 R) (a := fun i => a i.2) fun C => eventually_lift (h C)

theorem op_constants {k : Type} [NormedField k] (𝒜 : Adic (τ.outer 𝒱) k K) (R : Chart J) {a} (h : Bounded a) :
    (constants 𝒜).op R a = 𝒜.op (lift 𝒱 R) fun i => a i.2 := (ite_eq_left h).trans (ite_eq_left (bounded_lift h)).symm

variable [Datum] {L : Lin} [World L] {W : AllFields τ L} [AdicAction (τ.outer 𝒱) K] (𝔇 : Deep W 𝒱 K) {F : Type} [Field F] [NumberField F] {𝕜 : Coef}

theorem exists_num_comp (f : F →+* Cl) : ∃ j : F →+* Qbar, ∀ x, 𝔇.num (j x) = f x := by
  have := AlgebraicClosure.isAlgebraic ℚ
  have i : Function.Injective fun j : F →+* Qbar => 𝔇.num.comp j := fun _ _ => (RingHom.cancel_left 𝔇.num.injective).1
  obtain ⟨j, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨i, by rw [Embeddings.card, Embeddings.card]⟩).2 f
  exact ⟨j, fun _ => rfl⟩

omit [NumberField F] in
theorem norm_integer_le (g : 𝓞 F →+* 𝕜.field) (x) : ‖g x‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := 𝕜.field))).mem_of_integral (x.isIntegral.map g.toIntAlgHom).tower_top

omit [NumberField F] in
theorem bounded_map {σ : Scale} {I J : σ → Type} (g : 𝓞 F →+* 𝕜.field) (a : ∀ i, Matrix (I i) (J i) (𝓞 F)) : Bounded fun i => (a i).map g :=
  .of_le_one fun _ _ _ => norm_integer_le ..

def place : Point L K := 𝔇.hat.comp (udiag 𝒱 L).toPoint

variable {𝔇} {j : F →+* Qbar} {g : 𝓞 F →+* 𝕜.field} (e : ∀ x : 𝓞 F, 𝔇.num (j x) = g x) (R : Chart J)
include e

theorem place_graph {a : ∀ i, Matrix (J i) (J i) (𝓞 F)} (h : Small a) :
    place 𝔇 (oper (W.wide j) R a).graph = ((constants (adic K 𝕜)).op R fun i => (a i).map g).graph := by
  have o := Ordinary.of_bounded (bounded_map g fun i : τ.outer 𝒱 => a i.2)
  have k : (fun i : τ.outer 𝒱 => ((a i.2).map (algebraMap _ F)).map (𝔇.num.comp j)) = fun i : τ.outer 𝒱 => ((a i.2).map g).map (algebraMap _ Cl) := by
    ext; exact e _
  refine (𝔇.hat_act j (lift 𝒱 R) (fun i => (a i.2).map (algebraMap _ F)) (fun _ => h) (k ▸ o.bounded)).trans ?_
  rw [k, ordMap, ite_eq_left o, Adic.op, ite_eq_left (bounded_map g a),
    (lift 𝒱 R).kernel_map (fun i => (a i.2).map g) (fun _ => algebraMap 𝕜.field Cl) fun _ => map_zero _]; rfl

variable [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] {R} (top : (constants (adic K 𝕜)).top R = ⊤)
include top

theorem sum_rk_proj_le {α : Type} [Fintype α] (s : α → ∀ i, Finset (J i)) {b : τ → ℝ} {p : ℝ} (t : Tendsto (fun i => b i / card (J i)) τ.𝒰 (𝓝 p))
    (l : ∀ᶠ i in τ.𝒰, ∑ a, (s a i).card ≤ b i) : ∑ a, rk (oper (W.wide j) R (proj F (s a))).range ≤ p := by
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (le_of_tendsto_of_tendsto
    (tendsto_finsetSum .univ fun a _ => (constants (adic K 𝕜)).tendsto_coords R (s a)) t (l.mono fun i l => ?_))
  · have c i : (proj F (s a) i).map g = coords 𝕜.field (s a i) := by simp [proj, coords]
    have p := place_graph e R (Small.proj (F := F) (s a))
    have q : proj F (s a) * proj F (s a) = proj F (s a) := by funext i; simp +contextual [proj]
    simp only [c] at p
    have m : (oper (W.wide j) R (proj F (s a))).range ≤ (oper (W.wide j) R (proj F (s a))).graph.comap (.pair 1 1) :=
      Lin.Map.image_le_iff.2 fun x _ => by simp [Lin.Map.mem_graph, ← oper_mul _ R (.proj _) (.proj _), q]
    rw [← (place 𝔇).rk_eq]
    refine rk_mono (((place 𝔇).le_comap m).trans fun x h => ?_)
    rw [Lin.Sub.mem_comap, p, Lin.Map.mem_graph] at h
    exact Lin.Map.mem_image.2 ⟨x, trivial, by simpa using h⟩
  · simp only [top, rk_top, Nat.card_unique, Nat.cast_one, one_mul, ← Finset.sum_div]
    gcongr; exact_mod_cast l

theorem rk_le_portion [Complete K] {S : Type} [Finite S] {a : S → ∀ i, Matrix (J i) (J i) (𝓞 F)} (h : ∀ s, Small (a s)) {Y : S → L.Sub Unit}
    (o : ∀ s, On (↑R.sites)ᶜ (Y s)) {X : L.Sub Unit} (l : ∀ s, X ≤ (oper (W.wide j) R (a s)).preimage (Y s)) :
    rk X ≤ portion (adic K 𝕜) (fun s => Kills fun i : τ.outer 𝒱 => (a s i.2).map g) (fun s => place 𝔇 (Y s)) .univ := by
  have t : (adic K 𝕜).top (lift 𝒱 R) = ⊤ := by rw [← top, top_eq, top_eq, op_constants _ _ .one]
  have r := rk_solve (adic K 𝕜) (R := lift 𝒱 R) Set.finite_univ (fun s _ => isCond_kills (bounded_map g fun i : τ.outer 𝒱 => a s i.2))
    fun s _ => (place 𝔇).on (o s)
  simp only [t, rk_top, Nat.card_unique, Nat.cast_one, one_mul] at r
  rw [← r, ← (place 𝔇).rk_eq]
  refine rk_mono ((le_solve _).2 ⟨le_top.trans t.ge, fun s _ x m => ?_⟩)
  rw [mem_ker_sup (adic K 𝕜) (R := lift 𝒱 R) (bounded_map g fun i : τ.outer 𝒱 => a s i.2) ((place 𝔇).on (o s)) (t.ge trivial)]
  rw [← op_constants _ R (bounded_map g (a s))]
  exact Lin.Map.mem_preimage.1 ((place 𝔇).toSpec.le_preimage (place_graph e R (h s)) (l s) m)

end SteinbergRankThree.Coordinates.Many.Thick.Liouville
