import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Main

set_option autoImplicit false

open Matrix

namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open WeilDeligneTheory (Pt Par WeilDeligneRep₂ trOn Stab)
open WeilDeligneTheory.P

namespace ParameterPrimitivePart
variable (γ : ℂ ≃+* ℂ) {n m : ℕ}

theorem map_mulVec (M : Matrix (Fin n) (Fin m) ℂ) (v : Fin m → ℂ) : M.map γ.toRingHom *ᵥ (γ ∘ v) = γ ∘ (M *ᵥ v) :=
  funext fun i => (γ.toRingHom.map_mulVec M v i).symm

theorem mem_range (M : Matrix (Fin n) (Fin m) ℂ) (v : Fin n → ℂ) : γ ∘ v ∈ LinearMap.range (M.map γ.toRingHom).mulVecLin ↔ v ∈ LinearMap.range M.mulVecLin :=
  γ.surjective.comp_left.exists.trans (exists_congr fun w => (map_mulVec γ M w).congr_left.trans γ.injective.comp_left.eq_iff)

theorem trOn_map {A : WeilDeligneTheory.Mat n ℂ} {U U' : Submodule ℂ (Fin n → ℂ)} (h : Stab A U) (h' : Stab (A.map γ.toRingHom) U') (e : ∀ v, γ ∘ v ∈ U' ↔ v ∈ U) :
    trOn (A.map γ.toRingHom) U' = γ (trOn A U) := by
  obtain ⟨a, b, R, I, -, -, -, -, one, -, -, rfl, -⟩ := WeilDeligneTheory.exists_split U
  obtain rfl : U' = LinearMap.range (I.map γ.toRingHom).mulVecLin := Submodule.ext (γ.surjective.comp_left.forall.2 fun v => (e v).trans (mem_range γ I v).symm)
  rw [WeilDeligneTheory.trOn_eq one h, WeilDeligneTheory.trOn_eq (R := R.map γ.toRingHom) (by rw [← Matrix.map_mul, one, Matrix.map_one _ (map_zero _) (map_one _)]) h', ← Matrix.map_mul, ← Matrix.map_mul]
  exact (AddMonoidHom.map_trace γ _).symm

variable {x : Pt} (V : WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ)

theorem stab (w : x.W) : Stab (V.ρ w) (V.K j) := by
  rw [K_eq]
  exact stable_kerInfRangePow (rel V w) (nu_ne ℂ x _) _

theorem prim_map : (V.map γ.toRingHom).prim j = γ ∘ V.prim j := funext fun g => by
  have e i (w : x.W) : trOn ((V.map γ.toRingHom).ρ w) ((V.map γ.toRingHom).K i) = γ (trOn (V.ρ w) (V.K i)) :=
    trOn_map γ (stab V i w) (stab (V.map γ.toRingHom) i w) fun v => and_congr
      ((map_mulVec γ V.N v).congr_left.trans (γ.injective.comp_left.eq_iff' (funext fun _ => map_zero γ)))
      (.trans (by rw [show (V.N ^ i).map γ.toRingHom = (V.map γ.toRingHom).N ^ i from map_pow γ.toRingHom.mapMatrix V.N i]; rfl) (mem_range γ (V.N ^ i) v))
  simp only [WeilDeligneRep₂.prim, WeilDeligneTheory.subgroupExtendByZero₃, Function.comp, e]
  split_ifs <;> simp

theorem top_par : top V.par j = V.prim j := by
  refine (map_sum (Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom _)) _ _).trans ((Finset.sum_eq_single j (fun i _ ne => by simp [ne]) fun h => ?_).trans ?_)
  all_goals
    obtain ⟨m, b⟩ := isSmoothCharacterBounded_prim V j
    refine Eq.trans (by simp) ((WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.1.ex x m _ (WeilDeligneTheory.isWeilCharacter_iff.2 b)).trans ?_)
  exacts [prim_big V (by simpa using h), rfl]

end ParameterPrimitivePart
open ParameterPrimitivePart

theorem parameters : St_parameters := fun x => by
  refine ⟨fun γ n V j => by rw [top_par, top_par, prim_map], fun φ φ' h => ?_, fun φ => (parFacts.surj x φ).imp fun _ => And.right⟩
  obtain ⟨V, -, e⟩ := parFacts.surj x φ
  obtain ⟨V', -, e'⟩ := parFacts.surj x φ'
  exact e.symm.trans ((par_ext fun j => by rw [← top_par, ← top_par, e, e', h]).trans e')

end LocalLanglandsTheory.ConjugatesUnderAutComplex
