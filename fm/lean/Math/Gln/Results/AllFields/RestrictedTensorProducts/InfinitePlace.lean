import Gln.Results.AllFields.RestrictedTensorProducts.SmoothFiniteModules
import Gln.Functoriality.Statements.RealGroups.Casselman.Pairing

set_option autoImplicit false

open Module
noncomputable section
namespace MainClauses.ArithmeticGeometry.FlathDecomposition
open RamanujanSelberg AutomorphicRepresentation
open LanglandsQuotient (IsGKSubmodule)
namespace InfinitePlaceAction

theorem hull {V M K I : Type} [AddCommGroup V] [Module ℂ V] [Finite I] (D : M → End ℂ V) (k : K → End ℂ V) (B : I → M)
    (hB : ∀ X u (S : Submodule ℂ V), (∀ i, D (B i) u ∈ S) → D X u ∈ S) (hk : ∀ a X, ∃ Y, ∀ u, k a (D X u) = D Y (k a u))
    (W : Submodule ℂ V) (fg : W.FG) (hW : ∀ a, ∀ u ∈ W, k a u ∈ W) :
    ∃ U : Submodule ℂ V, W ≤ U ∧ Module.rank ℂ U ≤ Cardinal.aleph0 ∧ (∀ a, ∀ u ∈ U, k a u ∈ U) ∧ ∀ X, ∀ u ∈ U, D X u ∈ U := by
  obtain ⟨U, z, s⟩ : ∃ U : ℕ → Submodule ℂ V, U 0 = W ∧ ∀ r, U (r + 1) = ⨆ i, (U r).map (D (B i)) :=
    ⟨fun r => Nat.rec W (fun _ S => ⨆ i, S.map (D (B i))) r, rfl, fun _ => rfl⟩
  have d : ∀ r X, ∀ u ∈ U r, D X u ∈ U (r + 1) := fun r X u hu => hB X u _ fun i => by
    rw [s]; exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hu)
  have f : ∀ r, (U r).FG := fun r => by
    induction r with
    | zero => rw [z]; exact fg
    | succ r ih => rw [s]; exact Submodule.fg_iSup _ fun i => ih.map _
  have kk : ∀ a r, U r ≤ (U r).comap (k a) := fun a r => by
    induction r with
    | zero => rw [z]; exact fun u hu => hW a u hu
    | succ r ih =>
      refine (s r).le.trans (iSup_le fun i => ?_)
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨Y, hY⟩ := hk a (B i)
      rw [Submodule.mem_comap, hY]
      exact d r Y _ (ih hu)
  have f' : ∀ r, ∃ t : Finset V, Submodule.span ℂ (t : Set V) = U r := f
  choose t ht using f'
  have k1 : ∀ a, (⨆ r, U r) ≤ (⨆ r, U r).comap (k a) := fun a =>
    iSup_le fun r => (kk a r).trans (Submodule.comap_mono (le_iSup U r))
  have d1 : ∀ X, (⨆ r, U r) ≤ (⨆ r, U r).comap (D X) := fun X =>
    iSup_le fun r u hu => Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem (r + 1) (d r X u hu))
  have e : (⨆ r, U r) = Submodule.span ℂ (⋃ r, (t r : Set V)) := by
    rw [Submodule.span_iUnion]; exact iSup_congr fun r => (ht r).symm
  refine ⟨⨆ r, U r, z.ge.trans (le_iSup U 0), ?_, fun a u hu => k1 a hu, fun X u hu => d1 X hu⟩
  rw [e]
  exact (rank_span_le _).trans (Cardinal.mk_le_aleph0_iff.2 (Set.countable_iUnion fun r => (t r).countable_toSet).to_subtype)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {N Q : Submodule ℂ (GL (Fin n) 𝕜 → ℂ)}

theorem stable_iff : IsGKSubmodule N ↔ ∀ o, ∀ f ∈ N, act (.id _) o f ∈ N := by
  refine ⟨fun h o f hf => ?_, fun h f hf => ⟨fun k hk => h (.inl ⟨k, hk⟩) f hf, fun X => h (.inr X) f hf⟩⟩
  rcases o with k | X
  exacts [(h f hf).1 k.1 k.2, (h f hf).2 X]

def op (σ : AutomorphicRepresentationsGL.IsGK Q) : UnitaryMatrices n 𝕜 ⊕ Matrix (Fin n) (Fin n) 𝕜 → End ℂ Q :=
  Sum.elim (fun k => AutomorphicRepComparison.CasselmanPairing.kLin σ (mem_maximalCompact_iff_mem_unitary.1 k.2)) fun X => AutomorphicRepComparison.CasselmanPairing.dLin σ X

theorem op_val (σ : AutomorphicRepresentationsGL.IsGK Q) (o) (u : Q) : (op σ o u).1 = act (.id _) o u.1 := by
  rcases o with k | X <;> rfl

theorem mk_zero {f : Q} : Submodule.mkQ (N.submoduleOf Q) f = 0 ↔ f.1 ∈ N := Submodule.Quotient.mk_eq_zero _

theorem induces (h : IsMod Q) (s : IsGKSubmodule N) : ∃ b, Induces N Q (act (.id _)) b := by
  have σ := isMod_iff_isGK.1 h
  have st : ∀ o, N.submoduleOf Q ≤ (N.submoduleOf Q).comap (op σ o) := fun o u hu => by
    show (op σ o u).1 ∈ N
    rw [op_val]; exact stable_iff.1 s o _ hu
  exact ⟨fun o => Submodule.mapQ _ _ (op σ o) (st o), fun o f => ⟨stable_iff.1 h.1 o _ f.2,
    congrArg (Submodule.mkQ (N.submoduleOf Q)) (Subtype.ext (op_val σ o f))⟩⟩

theorem simple (c : IrreducibleGKModule 𝕜 n) {b} (hb : Induces c.N c.Q (act (.id _)) b) : Simple b := by
  obtain ⟨-, -, lt, ir⟩ := c.irr
  obtain ⟨g, gQ, gN⟩ := SetLike.exists_of_lt lt
  refine ⟨⟨Submodule.mkQ _ ⟨g, gQ⟩, 0, fun e => gN (mk_zero.1 e)⟩, fun U hU => ?_⟩
  have h := ir ((U.comap (Submodule.mkQ _)).map c.Q.subtype) (stable_iff.2 ?_) (fun f hf => ⟨⟨f, lt.le hf⟩, ?_, rfl⟩)
    (Submodule.map_subtype_le _ _)
  · refine h.imp (fun e => (Submodule.eq_bot_iff _).2 fun x hx => ?_) fun e => Submodule.eq_top_iff'.2 fun x => ?_
    · obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      exact mk_zero.2 (e.le ⟨f, hx, rfl⟩)
    · obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨f', h', e'⟩ := e.ge f.2
      obtain rfl : f' = f := Subtype.ext e'
      exact h'
  · rintro o _ ⟨u, hu, rfl⟩
    obtain ⟨m, e⟩ := hb o u
    refine ⟨⟨_, m⟩, Submodule.mem_comap.2 ?_, rfl⟩
    rw [← e]; exact hU o _ hu
  · refine Submodule.mem_comap.2 ?_
    rw [mk_zero.2 hf]; exact U.zero_mem

theorem rank_le (c : IrreducibleGKModule 𝕜 n) {b} (hb : Induces c.N c.Q (act (.id _)) b) :
    Module.rank ℂ (Subquotient₂ c.N c.Q) ≤ Cardinal.aleph0 := by
  have σ := isMod_iff_isGK.1 c.isMod
  obtain ⟨g, gQ, gN⟩ := SetLike.exists_of_lt c.irr.2.2.1
  let W := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k g) '' (AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin n) : Set (GL (Fin n) 𝕜)))
  have fW : FiniteDimensional ℂ W := (σ g gQ).2.1
  have lW : W ≤ c.Q := Submodule.span_le.2 (by rintro _ ⟨k, hk, rfl⟩; exact (σ g gQ).2.2.1 k hk)
  have gW : g ∈ W := Submodule.subset_span ⟨1, one_mem _, funext fun x => congrArg g (mul_one x)⟩
  have kW : ∀ a ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin n), W ≤ W.comap (LinearMap.funLeft ℂ ℂ (· * a)) := fun a ha => Submodule.span_le.2 (by
    rintro _ ⟨k, hk, rfl⟩
    exact Submodule.subset_span ⟨a * k, mul_mem ha hk, funext fun x => congrArg g (mul_assoc x a k).symm⟩)
  have fd : FiniteDimensional ℂ (W.comap c.Q.subtype) := (Submodule.comapSubtypeEquivOfLe lW).symm.finiteDimensional
  have fM : Module.Finite ℝ (Matrix (Fin n) (Fin n) 𝕜) := inferInstanceAs (Module.Finite ℝ (Fin n → Fin n → 𝕜))
  let B := Module.finBasis ℝ (Matrix (Fin n) (Fin n) 𝕜)
  have hB : ∀ (X : Matrix (Fin n) (Fin n) 𝕜) (u : c.Q) (S : Submodule ℂ c.Q), (∀ i, AutomorphicRepComparison.CasselmanPairing.dLin σ (B i) u ∈ S) →
      AutomorphicRepComparison.CasselmanPairing.dLin σ X u ∈ S := fun X u S h => by
    rw [← B.sum_repr X, map_sum, LinearMap.sum_apply]
    refine S.sum_mem fun i _ => ?_
    rw [map_smul]
    exact S.smul_of_tower_mem (B.repr X i) (h i)
  obtain ⟨U, lU, rk, hK, hD⟩ := hull (fun X => op σ (.inr X)) (fun k => op σ (.inl k)) B hB
    (fun a X => ⟨_, fun u => AutomorphicRepComparison.CasselmanPairing.d_K σ (mem_maximalCompact_iff_mem_unitary.1 a.2) X u⟩) (W.comap c.Q.subtype) (Module.Finite.iff_fg.1 fd)
    fun a u hu => kW a.1 (mem_maximalCompact_iff_mem_unitary.1 a.2) hu
  · rcases (simple c hb).2 (U.map (Submodule.mkQ _)) (by
      rintro o _ ⟨u, hu, rfl⟩
      obtain ⟨m, e⟩ := hb o u
      refine ⟨op σ o u, ?_, (congrArg (Submodule.mkQ _) (Subtype.ext (op_val σ o u))).trans e.symm⟩
      rcases o with k | X
      exacts [hK k u hu, hD X u hu]) with e | e
    · exact absurd (mk_zero.1 ((Submodule.eq_bot_iff _).1 e _ ⟨⟨g, gQ⟩, lU gW, rfl⟩)) gN
    · rw [← rank_top, ← e]
      exact (rank_map_le _ _).trans rk
end InfinitePlaceAction

theorem localInf : LocalInf := fun _ _ _ => ⟨fun _ _ h s _ => InfinitePlaceAction.induces h s, fun c _ hb => ⟨InfinitePlaceAction.simple c hb, InfinitePlaceAction.rank_le c hb⟩⟩

end MainClauses.ArithmeticGeometry.FlathDecomposition
