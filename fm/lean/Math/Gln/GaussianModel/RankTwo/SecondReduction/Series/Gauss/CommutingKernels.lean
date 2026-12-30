import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.GenericNumbers
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.CommutingClasses
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace RankTwoForms.Integers.Gauss
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {S T : Set Site}

theorem exists_commuting (c : ∀ a : ℕ → ℕ, (∀ m n, m < n → a m ≠ a n) → Cuts K T) (l : T ⊆ S) (s : S.Countable) {U : ℕ → K.Map Unit Unit}
    (o : ∀ n, (On S).HasMap (U n)) (u : ∀ n, (U n).act (ball 0) = ball 0) : ∃ P, Commuting S P ∧ ∀ {ι : Type} [Finite ι] {Y : Option ℕ → K.Sub ι} {X},
      (∀ a h, (c a h).Splits a Y) → (∀ k : ℕ, On Sᶜ (Y k)) → Tendsto (fun n => (each ι (U n)).image (Y none)) atTop (𝓝 X) → P X := by
  let σ (n) := conj (bijective_of_act (u n).ge)
  let M {ι : Type} [Finite ι] (Y : Option ℕ → K.Sub ι) (X) := (∀ a h, (c a h).Splits a Y) ∧ (∀ k : ℕ, On Sᶜ (Y k)) ∧ Tendsto (σ · (Y none)) atTop (𝓝 X)
  have const {ι : Type} [Finite ι] {X : K.Sub ι} (x : On Sᶜ X) : M (fun _ => X) X := ⟨fun _ _ => .const (On.mono x (Set.compl_subset_compl.2 l)), fun _ => x,
    tendsto_const_nhds.congr fun n => (image_each (o n) (bijective_of_act (u n).ge) x).symm⟩
  have inf {ι : Type} [Finite ι] {X X' : K.Sub ι} {Y Y'} (x : M Y X) (y : M Y' X') : M (fun k => Y k ⊓ Y' k) (X ⊓ X') :=
    ⟨fun a h => (x.1 a h).inf (y.1 a h), fun k => Class.inf _ (x.2.1 k) (y.2.1 k), by simpa using x.2.2.inf_nhds y.2.2⟩
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat κ ι) {X Y} (x : M Y X) : M (fun k => (Y k).comap f) (X.comap f) :=
    ⟨fun a h => (x.1 a h).comap f, fun k => Class.comap _ (x.2.1 k), (((continuous_comap f).tendsto _).comp x.2.2).congr (by simp)⟩
  have copy {ι : Type} [Finite ι] {g : Equiv.Perm Site} (f : ∀ s ∈ S, g s = s) {X : K.Sub ι} {Y} (x : M Y X) : M (fun k => perm g (Y k)) (perm g X) :=
    ⟨fun a h => (x.1 a h).copy fun s m => f s (l m), fun k => on_perm_off f (x.2.1 k), (((perm g).continuous.tendsto _).comp x.2.2).congr fun n => by
      have : (perm g).onMap (U n) = U n := Lin.Map.graph_injective ((Hom.map_graph _).symm.trans (On.fixed (o n) f))
      simp [σ, conj_apply, this]⟩
  let P : Class K := ⟨fun X => ∃ Y, M Y X, ⟨_, const (Class.top _)⟩, fun x y => ⟨_, inf x.choose_spec y.choose_spec⟩,
    fun {_ _ _ _ f _} => Exists.elim (h₂ := fun Y x => ⟨_, fun a h => (x.1 a h).map f, fun k => Class.map _ (x.2.1 k),
      (((continuous_map f).tendsto _).comp x.2.2).congr (by simp)⟩), fun x => ⟨_, comap _ x.choose_spec⟩⟩
  let b : Pairing K.Res (FieldUltrapower (hyperfilter ℕ) K.Res) :=
    { Rel Z Z' := ∃ Y X, M Y X ∧ ValuedField.red X = Z ∧ (ulim _ fun k : ℕ => ValuedField.red (Y k)) = Z'
      top := ⟨_, _, const (Class.top _), by simp⟩
      prod := by
        rintro ι κ _ _ _ _ _ _ ⟨Y, X, x, rfl, rfl⟩ ⟨Y', X', y, rfl, rfl⟩
        exact ⟨fun k => (Y k).prod (Y' k), X.prod X', inf (comap _ x) (comap _ y), by simp⟩ }
  let m := b.matching <| by
    rintro ι κ _ _ f _ _ ⟨Y, X, x, rfl, rfl⟩
    have ct : Continuous fun X : K.Sub ι => rk ((ValuedField.red X).map f) := by fun_prop
    have t := tendsto_of_mean (l := cofinite) (fun y => (eventually_cofinite_ne y).mono fun _ => Ne.symm) (fun a h => ⟨_, x.1 a h⟩) ct
      fun c n _ x => rk_red_mix (c.red_eq n) (c.on n) x f
    refine .trans (tendsto_nhds_unique (by simpa using tendsto_rk_ultralimit (𝒰 := hyperfilter ℕ) fun k : ℕ => (ValuedField.red (Y k)).map f)
      (t.mono_left hyperfilter_le_cofinite)) (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => ?_) ((ct.tendsto _).comp x.2.2))
    exact tendsto_nhds_unique (tendsto_test_zero f _) ((tendsto_test_zero f _).congr fun _ => test_each (u n) ..)
  obtain ⟨φ, -, lim, k⟩ := exists_equivariant (S := S) m <| by
    rintro ι _ g _ _ e ⟨κ, μ, _, _, _, _, f, f', ⟨Y, X, x, rfl, rfl⟩, rfl, rfl⟩
    exact ⟨κ, μ, _, ‹_›, _, _, f, f', ⟨_, _, copy e x, rfl, rfl⟩, by simp⟩
  have le : P.fibres ≤ m.dom.closure := Class.fibres_le m.dom.closed_closure fun _ _ _ x => m.dom.le_closure ⟨_, Pairing.Expr.of ⟨_, _, x.choose_spec, rfl, rfl⟩⟩
  have site {ι : Type} [Finite ι] {X : K.Res.Sub ι} (x : P.fibres X) {V} (o : On (S ∪ V) X) : On V (φ X) := by
    refine On.mono (On.inter (on_of_equivariant s (fun g f e => by rw [← (k f (le x)).2, e]) o) <|
      closure_minimal ?_ ((On.closed Sᶜ ι).preimage continuous_snd) (lim (le x))) (by grind)
    rintro ⟨_, _⟩ ⟨κ, μ, _, _, _, _, f, f', ⟨Y, X, x, rfl, rfl⟩, rfl, rfl⟩
    exact Class.map _ (Class.inf _ (on_ultralimit (.of_forall fun k => Point.on _ (x.2.1 k))) (Class.comap _ (Class.bot _)))
  refine ⟨P, ⟨fun _ _ _ x => ⟨_, const x⟩, fun f x => ⟨_, copy f x.choose_spec⟩, fun x y ⟨V, a, b⟩ => ?_⟩, fun a b t => ⟨_, a, b, t⟩⟩
  rw [← φ.rk_eq (Class.tens _ (le x) (le y)), φ.map_tens (le x) (le y), Tensor.rk_tens (site x a) (site y b), φ.rk_eq (le x), φ.rk_eq (le y)]

end RankTwoForms.Integers.Gauss
