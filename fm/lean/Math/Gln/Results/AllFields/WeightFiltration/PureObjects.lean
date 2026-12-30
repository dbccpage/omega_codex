import Gln.Results.AllFields.WeightFiltration.GeometricStatements
import Gln.Reciprocity.AllWeights.EtaleCohomology.KisinLocalConstancy.IntegralCohomologyFunctor
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.EtalePropertiesLemmas

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace MainClauses.ArithmeticGeometry.Mixed

namespace Class

variable {G K : Type} [Field K]

def prod (A B : OperatorSpace G K) : OperatorSpace G K := ⟨.of K (A.V × B.V), fun g => (A.act g).prodMap (B.act g)⟩

theorem prod_sq {A B A' B' : OperatorSpace G K} (h : A.IsSubquotient A') (h' : B.IsSubquotient B') : (prod A B).IsSubquotient (prod A' B') := by
  obtain ⟨W, -, p, hp, -, e⟩ := h
  obtain ⟨V, -, q, hq, -, e'⟩ := h'
  refine ⟨W.prod V, _, p.prodMap q, ?_, rfl, fun g x hx => ⟨⟨(e g _ hx.1).1, (e' g _ hx.2).1⟩, Prod.ext (e g _ hx.1).2 (e' g _ hx.2).2⟩⟩
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨a, ha, ea⟩ := eq_top_iff.1 hp (Submodule.mem_top (x := y.1))
  obtain ⟨b, hb, eb⟩ := eq_top_iff.1 hq (Submodule.mem_top (x := y.2))
  exact ⟨(a, b), ⟨ha, hb⟩, Prod.ext ea eb⟩

def coord {n m : ℕ} (C : Fin n ⊕ Fin m → OperatorSpace G K) :
    ∀ s, (prod (.pi fun a => C (.inl a)) (.pi fun a => C (.inr a))).V →ₗ[K] (C s).V
  | .inl a => ⟨⟨fun x => x.1 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  | .inr a => ⟨⟨fun x => x.2 a, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem prod_pi (F : St_Filt) {n m : ℕ} (C : Fin n ⊕ Fin m → OperatorSpace G K) :
    (prod (.pi fun a => C (.inl a)) (.pi fun a => C (.inr a))).IsSubquotient (.pi fun a => C (finSumFinEquiv.symm a)) := by
  have e : ∀ s g x, coord C s ((prod (.pi fun a => C (.inl a)) (.pi fun a => C (.inr a))).act g x) = (C s).act g (coord C s x) := by
    rintro (a | a) g x <;> rfl
  refine F.inj (LinearMap.pi fun a => coord C (finSumFinEquiv.symm a)) (fun g x => funext fun a => e _ g x) fun x y h => ?_
  have h' (s) : coord C s x = coord C s y := by
    obtain ⟨a, rfl⟩ := finSumFinEquiv.symm.surjective s
    exact congrFun h a
  exact Prod.ext (funext fun a => h' (.inl a)) (funext fun a => h' (.inr a))

theorem single (F : St_Filt) (A : OperatorSpace G K) : A.IsSubquotient (.pi fun _ : Fin 1 => A) :=
  F.inj (LinearMap.pi fun _ => LinearMap.id) (fun _ _ => rfl) fun _ _ h => congrFun h 0

theorem finite_sq {A B : OperatorSpace G K} (h : A.IsSubquotient B) [Module.Finite K B.V] : Module.Finite K A.V := by
  obtain ⟨W, -, p, hp, -⟩ := h
  refine .of_surjective p fun y => ?_
  obtain ⟨a, -, ea⟩ := eq_top_iff.1 hp (Submodule.mem_top (x := y))
  exact ⟨a, ea⟩

end Class

theorem cls : St_Filt → PoincareDualityWithGaloisAction → St_Class := fun F _ k ℓ _ => by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun Y j m => ⟨1, fun _ => Y, fun _ => j, fun _ => m, fun _ => rfl, ?_⟩⟩
  · rintro w T V h ⟨n, Y, j, m, e, h'⟩
    exact ⟨n, Y, j, m, e, F.trans h h'⟩
  · intro w T h
    exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun a => a.elim0, F.inj 0 (fun g x => funext fun a => a.elim0) fun x y _ => Subsingleton.elim x y⟩
  · rintro w A B C φ ψ hφ hψ inj ⟨n, Y, j, m, e, h⟩ ⟨n', Y', j', m', e', h'⟩
    refine ⟨n + n', fun a => Sum.elim Y Y' (finSumFinEquiv.symm a), fun a => Sum.elim j j' (finSumFinEquiv.symm a),
      fun a => Sum.elim m m' (finSumFinEquiv.symm a), fun a => ?_, F.trans (F.trans (B := Class.prod B C) ?_ (Class.prod_sq h h'))
        (Class.prod_pi F fun s => negTateTwist (cohomology (Sum.elim Y Y' s).g ℓ (Sum.elim j j' s)) (Sum.elim m m' s))⟩
    · have : ∀ s, (Sum.elim j j' s : ℕ) + 2 * Sum.elim m m' s = w := by
        rintro (s | s)
        exacts [e s, e' s]
      exact this _
    · exact F.inj (φ.prod ψ) (fun g x => Prod.ext (hφ g x) (hψ g x))
        ((injective_iff_map_eq_zero _).2 fun x hx => inj x (congrArg Prod.fst hx) (congrArg Prod.snd hx))
  · rintro w T ⟨n, Y, j, m, -, h⟩
    have fin (a) : Module.Finite ℚ_[ℓ] (negTateTwist (cohomology (Y a).g ℓ (j a)) (m a)).V :=
      (EtaleCohomologyTheory.W_fin _ _ (EtaleCohomologyTheory.sp_pullback_snd_spm (Y a).variety.sp (algebraMap k CharactersWithLocalConditions.Qb))).1 (j a)
    have : Module.Finite ℚ_[ℓ] (OperatorSpace.pi fun a => negTateTwist (cohomology (Y a).g ℓ (j a)) (m a)).V := Module.Finite.pi
    exact Class.finite_sq h
  · exact Class.single F _

end MainClauses.ArithmeticGeometry.Mixed
