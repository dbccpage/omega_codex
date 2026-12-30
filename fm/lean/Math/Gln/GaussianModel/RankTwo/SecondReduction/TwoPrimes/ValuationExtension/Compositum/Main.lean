import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Compositum.Compatibility
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Compositum.CountableConditions
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.VaryingPlaces

noncomputable section
namespace RankTwoForms.Integers.Total
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Set

variable {L Ω K : Lin} [World L] [Tensor Ω] [Tensor K] {I : Type} {s : I → Type} [∀ i, Finite (s i)] (A : ∀ i, Ω.Sub (s i)) (V : Set Site)

theorem point_eq_of_gen (x : Maass.PPoint (.gen A) K) (σ : PartialFieldEmb (.gen A) K) (h : ∀ i, x (A i) = σ (A i)) {ι : Type} [Finite ι] {Y : Ω.Sub ι}
    (y : SubField.gen A Y) : x Y = σ Y := by
  let P := (SubField.gen A).sep (fun Y => x Y = σ Y) (by simp)
    (fun X Y a b e f => by rw [σ.map_inf a b, x.map_inf_of_rk a b, e, f]; rw [e, f, ← σ.map_inf a b, σ.rk_eq (Class.inf _ a b)])
    (fun f X a e => by rw [σ.map_map f a, x.map_map_of_rk f a, e]; rw [e, ← σ.map_map f a, σ.rk_eq (Class.map _ a)])
    fun f X a e => by rw [σ.map_comap f a, x.map_comap_of_rk f a, e]; rw [e, ← σ.map_comap f a, σ.rk_eq (Class.comap _ a)]
  exact ((SubField.gen_le (F := ⟨P, fun ι _ => ((SubField.gen A).closed ι).isClosed_eq x.continuousOn σ.continuousOn,
    fun g _ h => ⟨SubField.perm_mem _ g h.1, by simp only [x.map_perm g h.1, σ.map_perm g h.1, h.2]⟩⟩)).2 (fun i => ⟨SubField.gen_self A i, h i⟩) y).2

structure Model (t : Tests L) where
  K : Lin
  [tensor : Tensor K]
  [valued : ValuedField K]
  σ : PartialFieldEmb (.gen A) K
  w : Galois.Point L K
  test_eq ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : ∀ θ > 0, test θ f (w X) = t θ f X
  B (k : ℕ × Finset V × ℕ) : K.Sub (Fin k.1)
  sites (k) : On (Subtype.val '' (k.2.1 : Set V)) (B k)

namespace Model
attribute [instance] tensor valued

variable (s) in
def Shape : I ⊕ ℚ ⊕ ℕ × Finset V × ℕ → Type := Sum.elim s (Sum.elim (fun _ => Unit ⊕ Unit) (Fin ·.1))

instance : ∀ g, Finite (Shape s V g) := by rintro (_ | _ | _) <;> dsimp [Shape] <;> infer_instance

variable {A V} {t : Tests L} (m : Model A V t)

def family : ∀ g, m.K.Sub (Shape s V g) := Sum.rec (fun i => m.σ (A i)) (Sum.rec (fun t : ℚ => scalarGraph t) m.B)

variable (L A V) in
theorem exists_values [Countable I] [Countable V] (h : ∀ i, finitary (A i)) : ∃ (C : Type) (_ : Countable C) (val : ∀ t : Tests L, Model A V t → C → ℝ),
    ∀ {J : Type} {𝒰 : Ultrafilter J} {t : Tests L} {u : J → Tests L} (m : Model A V t) (n : ∀ i, Model A V (u i)) (U : ValuedProd 𝒰 (n · |>.K) fun _ => 1),
      Tendsto (fun i => val _ (n i)) 𝒰 (𝓝 (val _ m)) →
        ∃ ρ : PartialFieldEmb (.gen m.family) U.K, ρ.IsValued ∧ ∀ g, ρ (m.family g) = U.lim fun i => (n i).family g := by
  choose S f o using h
  let T : I ⊕ ℚ ⊕ ℕ × Finset V × ℕ → Set Site := Sum.elim S (Sum.elim (fun _ => ∅) fun k => Subtype.val '' (k.2.1 : Set V))
  have fin : ∀ g, (T g).Finite := Sum.rec f (Sum.rec (fun _ => finite_empty) fun k => k.2.1.finite_toSet.image _)
  have z {t : Tests L} (m : Model A V t) : ∀ g, On (T g) (m.family g) := Sum.rec (fun i => m.σ.on (SubField.gen_self A i) (o i)) <|
    Sum.rec (fun t => (on_iff countable_empty).2 fun g _ => perm_scalarGraph g t) m.sites
  obtain ⟨p, all⟩ := exists_valued_emb_of_countable_copies fin (countable_iUnion (fin · |>.countable))
  refine ⟨(Σ n, BlockTest (Fin n) (ℕ ⊕ Bool) (Shape s V)) × ℚ, inferInstance, fun _ m c => c.1.2.value p (.of m.K) c.2 m.family, fun m n U l => ?_⟩
  have has (g) : HasLim fun i => (n i).family g := .of_on (fin g).countable fun _ => z ..
  refine all (z m) (fun g => On.mono (U.on_lim (.of_forall fun _ => z ..)) (subset_iUnion T g))
    (fun t p => ⟨.inr (.inl t), _, map_lat_scalarGraph (mod_cast p)⟩) fun k T θ q => tendsto_nhds_unique (T.tendsto_value U p (mod_cast q) has) ?_
  simpa only [mul_one] using tendsto_pi_nhds.1 l (⟨k, T⟩, θ)

end Model

instance : ValuationExtendsToCompositum where
  out {τ L Ω} _ _ _ _ _ _ W j E e := by
    obtain ⟨I, _, s, _, A, fin, rfl⟩ := id e
    obtain ⟨V, c, inf, -⟩ := exists_infinite_off countable_empty
    have := c.to_subtype
    obtain ⟨C, _, val, copy⟩ := Model.exists_values L A V fin
    let G (p) (α : Finset (Σ n, L.Sub (Fin n))) :=
      {x : L.Place × (C → ℝ) | ∃ m : Model A V (testAt (power W p 1) x.1), val _ m = x.2 ∧ ∀ X ∈ α, Exact j m.σ m.w X.2}
    choose D d good using fun p => (RankTwoForms.placeLaw_power W p one_pos).exists_countable_closed fun α => isClosed_closure (s := G p α)
    have (p : RayPrime) := (d p).to_subtype
    obtain ⟨H, part, ex⟩ := exists_exact j e fun X : Σ (p : _) (α : D p), α.1 => X.2.2.1.2
    refine ⟨H, part, fun p => ?_⟩
    filter_upwards [good p, (RankTwoForms.placeLaw_power W p one_pos).ae_ord_pos] with v good pos K _ _ M σ w N le agree tests n into
    obtain ⟨B, o, gen⟩ := n.exists_family inf
    let m : Model A V (testAt (power W p 1) v) := ⟨K, σ.restrict le, w, tests, B, o⟩
    have near := good (val _ m) fun α a => subset_closure ⟨m, rfl, fun X x => ex m.σ w
      (fun _ _ _ _ f X n => (test_le_rk_map _ _ one_pos).trans_eq' ((tests f X 1 one_pos).trans (testAt_neutral _ _ _ _ n)))
      (fun _ _ X h Y y => by rw [← σ.rk_eq (M.inf (agree h).1 (le y)), σ.map_inf (agree h).1 (le y), (agree h).2]; rfl) ⟨p, ⟨α, a⟩, X, x⟩⟩
    have : (comap (Subtype.val (p := fun i => i.2 ∈ G p i.1)) (atTop ×ˢ 𝓝 (v, val _ m))).NeBot := comap_neBot fun _ h => by
      obtain ⟨α, h⟩ := (Eventually.curry h).exists
      obtain ⟨x, g, h⟩ := ((mem_closure_iff_frequently.1 (near α)).and_eventually h).exists
      exact ⟨⟨(α, x), g⟩, h⟩
    obtain ⟨𝒰, l⟩ := exists_ultrafilter_iff.2 this
    have grow := (tendsto_iff_comap.2 l).fst; have lim := (tendsto_iff_comap.2 l).snd
    have := Unbounded.of_tendsto (tendsto_card_atTop_atTop.comp grow)
    choose n value exact using fun i : {i : _ × _ // i.2 ∈ G p i.1} => i.2
    obtain ⟨U, -⟩ := exists_valuedProd 𝒰 (n · |>.K) (.of_forall fun _ => one_pos)
    obtain ⟨ρ, valued, r⟩ := copy m n U (by simpa only [value] using lim.snd_nhds)
    obtain ⟨φ, a, b⟩ := exists_glue j (σ := (n · |>.σ)) (w := (n · |>.w)) fun ι _ X =>
      (grow.eventually_ge_atTop {⟨_, X.reindex (Finite.equivFin ι)⟩}).mono fun i h => (exact i _ (Finset.singleton_subset_iff.1 h)).of_reindex
    have small : N ≤ .gen m.family := gen.trans (SubField.gen_le.2 fun k => SubField.gen_self m.family (.inr (.inr k)))
    let x := (U.point.toPPoint ⊤).comp φ.toPPoint fun _ _ _ _ => trivial
    refine ⟨⟨U.K, ρ.restrict small, valued.restrict _, x, point_eq_of_gen A (x.restrict le_sup_left) (ρ.comp m.σ fun _ _ _ y => small (into y))
      fun i => (congrArg _ (a (SubField.gen_self A i))).trans (r (.inl i)).symm, fun f X θ q => ?_⟩⟩
    rw [show x (j X) = U.point _ from congrArg (U.point ·) (b X)]
    refine tendsto_nhds_unique (U.tendsto_test f _ q) (((continuousAt_testAt_place f pos q X).tendsto.comp lim.fst_nhds).congr fun i => ?_)
    rw [mul_one]; exact ((n i).test_eq f X θ q).symm

end RankTwoForms.Integers.Total
