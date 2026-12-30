import Gln.GaussianModel.RankTwo.Heights.Defs
import Gln.GaussianModel.RankTwo.Points.Values.Basic

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub Points

variable {Ω E K K' : Lin} [Tensor E] [Tensor K] [Tensor K'] {ι β : Type} [Finite ι]

theorem continuous_mul_ratio (m : Member) : Continuous fun u => m * ratio u := continuous_induced_rng.2 <| .prodMk (continuous_const (y := m.g * 1)) <|
  continuous_pi (Fin.forall_fin_two.2 ⟨(Leg.continuous_exp.comp LogLeg.continuous_ofMain).const_mul _, continuous_const (y := m.leg 1 * 1)⟩)

variable (E β ι) in
structure Formula where
  {α : Type}
  [finite : Finite α]
  p : α → Equiv.Perm Site
  m : α → β
  R : E.Sub ((Σ _ : α, Unit) ⊕ ι)

attribute [instance] Formula.finite

namespace Formula
variable (e : Formula E ι β) (f : SitedFieldEmbedding E K) (v : β → K.Sub Unit)

def eval : K.Sub ι := (f e.R).relImage (blockOf v e.p e.m)

theorem map_eval (σ : SitedFieldEmbedding K K') : σ (e.eval f v) = e.eval (σ.comp f) fun b => σ (v b) := by simp [eval]

theorem dist_le [Fintype e.α] (f' : SitedFieldEmbedding E K) (v') : dist (e.eval f v) (e.eval f' v') ≤ dist (f e.R) (f' e.R) + ∑ a, dist (v (e.m a)) (v' (e.m a)) :=
  (dist_relImage ..).trans (by simp [dist_sigma])

theorem exists_on {T : Set Site} (c : T.Countable) : ∃ U : Set Site, U.Countable ∧
    ∀ {K : Lin} [Tensor K] (f : SitedFieldEmbedding E K) {v}, (∀ b, On T (v b)) → On U (e.eval f v) := by
  obtain ⟨U, u, o⟩ := Site.exists_large (eventually_on e.R)
  refine ⟨U ∪ ⋃ a, e.p a '' T, u.union (Set.countable_iUnion fun _ => c.image _), fun f v h => Class.relImage _ (On.inl (f.on o)) ?_⟩
  exact On.inr (Class.sigma _ fun a => On.mono (On.image (h _) _) (Set.subset_iUnion (e.p · '' T) a))

end Formula

variable [Tensor Ω] [Complete Ω] (S : GenericSurface Ω) (j : SitedFieldEmbedding S.const.lin E)

def Formula.generic (e : Formula E ι Member) : (Fun E).Sub ι := e.eval (Fun.const E) fun m => fn S j (S.member m)

@[simp] theorem map_const (f : SitedFieldEmbedding E K) (X : E.Sub ι) : Fun.map f (Fun.const E X) = Fun.const K (f X) := by simp

theorem map_fn (f : SitedFieldEmbedding E K) (X : Ω.Sub ι) : Fun.map f (fn S j X) = fnOver S (f.comp j) X := by
  obtain ⟨Y, _, e⟩ := exists_ultralimit_eq (S.toFun X)
  simp [fnOver, ← e]

variable {S j} {f : SitedFieldEmbedding E K} (Q : Sample S (f.comp j)) (e : Formula E ι Member)

instance Formula.hasLim : HasLim fun z => e.eval f (Q.value z) := let ⟨_, c, h⟩ := e.exists_on S.countable; .of_on c fun z => h f (Q.on_value z)

theorem Formula.tracks [Complete K] (l : Filter Q.P) :
    Tracks l (fun _ => (Fun.const K).invOn) Q.value (fun m => fnOver S (f.comp j) (S.member m)) (fun z => e.eval f (Q.value z)) (Fun.map f (e.generic S j)) := by
  have := Tracks.image (l := l) (j := (Fun.const K).invOn) (a := Q.value) (x := fun m => fnOver S (f.comp j) (S.member m))
    (Tracks.sigma fun a => (Tracks.gen (e.m a)).copy (e.p a)) (Tracks.const ((Fun.const K).range_self (f e.R)))
  simp only [generic, map_eval, map_fn]
  simpa only [eval, SitedFieldEmbedding.comp_apply, map_const, SitedFieldEmbedding.invOn_apply] using this

variable [Complete E] [IsRich E] (S j)

theorem fn_mem (X : Ω.Sub ι) : (surface S j).field (fn S j X) := by
  obtain ⟨e, h⟩ := S.surf.isChange j
  exact (h ▸ e.field (X := S.toFun X) ⟨_, trivial, rfl⟩ :)

theorem surface_field : (surface S j).field = (Fun.const E).range.adjoin fun m => fn S j (S.member m) := by
  obtain ⟨e, h⟩ := S.surf.isChange j
  have c := (S.surf.map j).const_eq
  refine le_antisymm (e.generate (c ▸ SubField.le_adjoin ..) ?_) (SubField.adjoin_le.2 ⟨c ▸ (surface S j).le, fun m => fn_mem ..⟩)
  rintro ι _ _ ⟨X, -, rfl⟩
  rw [h]
  exact (SubField.adjoin_le (F := .preimage (fn S j) ((Fun.const E).range.adjoin fun m => fn S j (S.member m)))).2 ⟨fun _ _ _ c => SubField.adjoin_const ⟨_, trivial, (fnOver_const S j c).symm⟩,
    SubField.adjoin_self _ fun m => fn S j (S.member m)⟩ (show S.const.adjoin S.member X by rw [S.generate]; trivial)

theorem Formula.generic_mem : (surface S j).field (e.generic S j) :=
  Class.relImage _ (surface_field S j ▸ SubField.adjoin_const ((Fun.const E).range_self _)) (blockOf_mem (fun _ => fn_mem ..) ..)

variable {S j} {A : (Fun E).Sub ι}

theorem exists_formula (a : (surface S j).field A) {ε} (p : 0 < ε) : ∃ e : Formula E ι Member, dist A (e.generic S j) < ε := by
  obtain ⟨α, _, p, m, _, ⟨R, -, rfl⟩, d⟩ := SubField.exists_expr ((surface_field S j).le a) p
  exact ⟨⟨p, m, R⟩, d⟩

theorem map_mem [Complete K] (a : (surface S j).field A) (f : SitedFieldEmbedding E K) : ((Fun.const K).range.adjoin fun m => fnOver S (f.comp j) (S.member m)) (Fun.map f A) := by
  refine (SubField.adjoin_le (F := .preimage (Fun.map f) ((Fun.const K).range.adjoin fun m => fnOver S (f.comp j) (S.member m)))).2
    ⟨?_, fun m => ?_⟩ ((surface_field S j).le a)
  · rintro _ _ _ ⟨X, -, rfl⟩; exact SubField.adjoin_const ⟨f X, trivial, (map_const f X).symm⟩
  · exact (congrArg _ (map_fn S j f _)).mpr (SubField.adjoin_self _ (fun m => fnOver S (f.comp j) (S.member m)) m)

end RankTwoForms.Heights
