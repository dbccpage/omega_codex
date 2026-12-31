import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.InnerSymmetries
import Gln.GaussianModel.SteinbergRankThree.LineBundles.WildField.SystemField

noncomputable section

namespace SteinbergRankThree.Bundles

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Equiv DeFinettiTheory Filter
open GaussianFoundations.Laurent (Op)
open scoped Pointwise Classical

namespace DeFinettiTheory.Symmetric

variable {M N : Lin} [Sited M] [Ranked N] {Y : Symmetric N} {i : Emb M N} {S : Set Site}

variable (Y i) in
def Onto : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (X : Perm Site → N.Sub ι), Y.Orbit X ↔ ∃ Z, ∀ g, i (perm g Z) = X g

namespace Onto

variable (h : Y.Onto i)
include h

theorem gen {r} (c : S.Countable) (m : r ∈ Y.gen S) : ∃ x : (Y.system i).ring, ∀ g : Perm Site, (g • x.1).map i.toHom = r g := by
  obtain ⟨X, e⟩ := (h _).1 (.gen c m)
  have := perm_one X ▸ e 1
  obtain ⟨x, rfl⟩ := (Op.exists_graph (Γ := X)).2 (by simp only [← i.eq_iff]; simp [this])
  have q (g : Perm Site) : (g • x).map i.toHom = r g := Op.graph_inj.1 (by simp [-Op.graph_inj, e])
  exact ⟨⟨x, Subring.subset_closure ⟨S, c, by simpa [system, q]⟩⟩, q⟩

theorem test {P} (c : S.Countable) (m : P ∈ Y.test S) : ∃ X, (Y.system i).exact X ∧ ∀ g, i (perm g X) = P g :=
  ((h _).1 (.test c m)).imp fun _ e => ⟨System.exact_test _ c (.inr (by simpa only [e])), e⟩

theorem inner : (Y.system i).Inner := fun g R c f ι _ X => by
  obtain ⟨θ, ⟨u, S, l, c, m⟩, e⟩ := ((h _).2 ⟨X, fun _ => rfl⟩).inner g c f
  obtain ⟨x, q⟩ := h.gen c m
  rw [← q, one_smul] at u e
  refine ⟨x, ?_, ⟨S, l, c, fun g f => ?_⟩, i.eq_iff.1 (by simpa using e)⟩
  · simp only [Op.isUnit_iff_bijective, Function.Bijective, ← Op.ker_eq_bot, ← Op.range_eq_top, ← i.eq_iff] at u ⊢; simpa using u
  · rw [← Op.graph_smul, map_injective i ((q g).trans ((Y.gen_fixed f _ m).trans (q 1).symm)), one_smul]

end Onto

end DeFinettiTheory.Symmetric

namespace Tests.Tower

variable {K M : Lin} [Tensor K] [Datum] [ValuedField K] {𝒯 : Tests K} (Z : 𝒯.Tower) {S U : Set Site}

def lifts (U : Set Site) : Class Z.N := Z.Λ.image
  { Mem X := ∀ᶠ i : 𝒯.Stage × ℕ in Z.𝒰, ∀ a : Bop K, a.IntOn U → a.On i.1.S → stable (act a i) (X i)
    top := by simp
    inf h k := (h.and k).mono fun _ h a o p => (stable _).inf (h.1 a o p) (h.2 a o p)
    map h := h.mono fun _ h a o p => (stable _).map (h a o p)
    comap h := h.mono fun _ h a o p => (stable _).comap (h a o p) }

theorem lifts_gen (d : Disjoint U S) {r} (m : r ∈ Z.gen S) : Z.lifts U (r 1).graph := by
  obtain ⟨a, π, o, -, -, rfl⟩ := m
  have {a : Bop K} (o : a.IntOn S) (π) : Z.lifts U (Z.κ a * Z.τ π).graph := by
    rw [Z.κ_eq o.1, τ, ← map_mul, graph_op]
    refine ⟨_, trivial, (Z.always (𝒯.eventually_on (Bop.val a).graph)).mono fun i x b h y => ?_, rfl⟩
    refine stable_graph.2 (Commute.mul_right (Commute.map (congrFun (?_ : _ * _ = i.1.model.κ a * i.1.model.κ b) i.2) (Power.hom _)) rfl)
    rw [← i.1.model.κ_mul ⟨o.1, x⟩ ⟨h.1, y⟩, ← h.2.commute o.2 d, i.1.model.κ_mul ⟨h.1, y⟩ ⟨o.1, x⟩]
  obtain ⟨n, l⟩ := (eventually_integral a).exists
  have z := (Bop.on_power (K := K) S 1).pow n
  have u := (Op.isUnit_iff_bijective.1 (((Bop.power K 1).isUnit.pow n).map Z.κ)).1
  convert (Z.lifts U).relComp ((Z.lifts U).relSymm (this ⟨norm_power_le n, z⟩ 1)) (this ⟨l, z.mul o⟩ π)
  ext x; rw [← Sum.elim_comp_inl_inr x]
  change Lin.Sub.Rel .. ↔ Lin.Sub.Rel ..; simp [-map_pow, u.eq_iff, Laurent.exists_unit_fun, eq_comm]

theorem lifts_test (d : Disjoint U S) {X} (m : X ∈ Z.test S) : Z.lifts U (X 1) := by
  obtain ⟨I, P, p, -, o, rfl⟩ := m
  obtain ⟨X, e, k⟩ := Z.exists_stable p (On.compl o d)
  exact ⟨X, trivial, k, by simpa⟩

variable [SaturatedField K] [Sited M] {i : Emb M Z.N}

theorem lifts_of_on (h : Z.symmetric.Onto i) {ι : Type} [Finite ι] {X : M.Sub ι} (c : U.Countable) (o : On Uᶜ X) : Z.lifts U (i X) := by
  obtain ⟨S, s, k⟩ := Site.exists_large ((h _).2 ⟨X, fun _ => rfl⟩).eventually
  obtain ⟨T, l, t, e⟩ := o
  obtain ⟨g, f, d⟩ := Site.exists_move_off t s c (Set.subset_compl_iff_disjoint_right.1 l)
  rw [← e g f]
  exact k ⟨fun Y => Z.lifts U (Y g), Class.top _, Class.inf _, Class.map _, Class.comap _⟩
    (fun r m => by simpa using Z.lifts_gen d (Z.symmetric.gen_copy g r m)) fun P m => by simpa using Z.lifts_test d (Z.symmetric.test_copy g P m)

theorem torsion (h : Z.symmetric.Onto i) {γ : Bop K → M.Sub (Unit ⊕ Unit)} (e : ∀ a, i (γ a) = (Z.κ a).graph) : (State.self M).Torsion γ := fun T c => by
  let R : Limits M Z.𝒰 level := ⟨fun X Y => i X = Z.Λ.lim Y, by simp, by simp +contextual, by simp +contextual, by simp +contextual,
    fun {_ _ X Y} q => by rw [← i.rk_eq X, q]; exact Z.Λ.tendsto_rk Y⟩
  let J := {j : 𝒯.Stage × ℕ | T ⊆ j.1.S}
  have o (j : J) (a : Picard.integers K T) : a.1.IntOn j.1.1.S := ⟨a.2.1, a.2.2.mono j.2⟩
  refine ⟨J, _, .comap_of_range_mem Z.𝒰.neBot (Subtype.range_val.symm ▸ Z.always (𝒯.eventually_subset c)), _, _, R.restrict Subtype.val tendsto_comap,
    fun j => (Power.hom _).comp (.mk' ⟨⟨fun a => j.1.1.model.κ a j.1.2, congrFun j.1.1.model.κ_one _⟩,
      fun a b => congrFun (j.1.1.model.κ_mul (o j a) (o j b)) _⟩ fun a b => congrFun (j.1.1.model.κ_add (o j a) (o j b)) _),
    fun j => (j.1.1.model.nilpotent _).map (Power.hom _), fun a => ⟨_, (e a).trans (Z.κ_eq a.2.1 ▸ Z.graph_op (act a.1)), fun _ => rfl⟩, fun ι _ X U l x => ?_⟩
  obtain ⟨Y, -, s, q⟩ := Z.lifts_of_on h (c.mono l) x
  refine ⟨_, ⟨fun j => if ∀ a : Bop K, a.IntOn U → a.On j.1.S → stable (act a j) (Y j) then Y j else ⊥,
    q.symm.trans (Z.Λ.lim_congr (s.mono fun _ h => (ite_eq_left h).symm)), fun _ => rfl⟩, fun j a u => ?_⟩
  beta_reduce; split_ifs with k
  exacts [k a ⟨a.2.1, u⟩ (o j a).2, Class.bot _]

end Tests.Tower

end SteinbergRankThree.Bundles
