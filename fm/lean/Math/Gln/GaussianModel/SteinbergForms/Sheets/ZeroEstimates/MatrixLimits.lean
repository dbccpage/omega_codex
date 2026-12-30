import Gln.GaussianModel.SteinbergForms.Sheets.IntegralOperatorLimits
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Lengths
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergForms.Sheets
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open Maass.Reduction.ValuationRanks.Valuations (HasValue)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {I α β : Type} [Fintype α] [Fintype β] {𝒰 : Ultrafilter I} {θ : ℝ}

omit [SteinbergRankThree.Datum] in
theorem exists_incl [DecidableEq α] (u : α) : ∃ s : Mat Unit α, ∀ (L : Lin) (x : Unit → L.M), s.app x = fun w => if w = u then x () else 0 :=
  ⟨.of fun x w => if w = u then x () else 0, by simp⟩

theorem toMap_induction {J : Type*} {Ω : J → Lin} [∀ j, Tensor (Ω j)] [∀ j, ValuedField (Ω j)]
    (p : ∀ {ι κ : Type} [Finite ι] [Finite κ], (∀ j, (Ω j).Map ι κ) → Prop) (mat : ∀ {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ), p fun _ => .ofMat m)
    (comp : ∀ {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {f : ∀ j, (Ω j).Map κ μ} {g : ∀ j, (Ω j).Map ι κ}, p f → p g → p fun j => (f j).comp (g j))
    (prod : ∀ {f g : ∀ j, (Ω j).Map β α}, p f → p g → p fun j => (f j).prod (g j))
    (A : ∀ j, Matrix α β (Bop (Ω j))) (h : ∀ u v, p fun j => (A j u v).val) : p fun j => toMap (A j) := by
  classical
  choose s e using exists_incl (α := α)
  have H (t : Finset (α × β)) : p fun j => ∑ x ∈ t, (Lin.Map.ofMat (s x.1)).comp ((A j x.1 x.2).val.comp (.ofMat (.pull fun _ => x.2))) := by
    induction t using Finset.cons_induction with
    | empty => convert mat (0 : Mat β α); ext; simp
    | cons x t _ ih =>
      convert comp (mat (.fst + .snd)) (comp (prod (comp (mat (s x.1)) (comp (h x.1 x.2) (mat (.pull fun _ => x.2)))) ih) (mat (.pair (1 : Mat β β) (1 : Mat β β)))) using 2
      rw [Finset.sum_cons]; ext; simp
  convert H .univ using 2
  ext; simp [toMap_apply, e, Fintype.sum_prod_type, Function.comp_def]

omit [SteinbergRankThree.Datum] [Fintype α] [Fintype β] in
theorem len_act_eq_test [Finite α] [Finite β] {f : K.Map β α} (h : f.act (ball 0) ≤ ball 0) : len (f.act (ball 0)) (ball θ) / θ = test θ .snd f.graph := by
  unfold test; congr 2
  ext y
  simp only [mem_act, mem_map_snd, lat, mem_inf, Hom.map_graph, Lin.Map.mem_graph]
  refine exists_congr fun x => ?_
  have := @h (sub.onMap f x)
  simp only [mem_act] at this
  rw [← ball_prod (ι := β) (κ := α)]
  simp [Lin.Sub.Rel, Lin.Map.mem_graph, -ball_prod]; grind

variable (V : ValuedPow 𝒰 1 K) (A : Matrix α β (terms I K))

theorem norm_term_le (a : terms I K) (i) : ‖a.1 i‖ ≤ 1 := norm_le_one_iff.2 (a.2.1 i)
theorem norm_limOp_le (a : terms I K) : ‖limOp V a‖ ≤ 1 := norm_le_one_iff.2 (divisible_limOp V a)

theorem lim_toMap : ∃ _ : HasLim fun i => (toMap (A.map (·.1 i))).graph, V.lim (fun i => (toMap (A.map (·.1 i))).graph) = (toMap (A.map (limOp V))).graph := by
  let Ω (j : Option I) : Lin := j.elim V.K fun _ => K
  let _ : ∀ j, Tensor (Ω j) := fun | none => V.tensor | some _ => ‹Tensor K›
  let _ : ∀ j, ValuedField (Ω j) := fun | none => V.valued | some _ => ‹ValuedField K›
  have E {ι κ : Type} [Finite ι] [Finite κ] {f : I → K.Map ι κ} [HasLim fun i => (f i).graph] {g} :
    HasValue V.point.toSpec (ultralimitMap 𝒰 f) g ↔ V.lim (fun i => (f i).graph) = g.graph := by rw [HasValue, ← ultralimit_graph]; rfl
  let p {ι κ : Type} [Finite ι] [Finite κ] (f : I → K.Map ι κ) (g : V.K.Map ι κ) := ∃ _ : HasLim fun i => (f i).graph, V.lim (fun i => (f i).graph) = g.graph
  have mat {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) : p (fun _ => .ofMat m) (.ofMat m) := ⟨inferInstance, by simp only [Lin.Map.graph_ofMat, V.lim_relOfMat]⟩
  have comp {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {f : I → K.Map κ μ} {g : I → K.Map ι κ} {a b} : p f a → p g b → p (fun i => (f i).comp (g i)) (a.comp b) :=
    fun ⟨_, h⟩ ⟨_, k⟩ => ⟨inferInstance, E.1 (by rw [ultralimitMap_comp]; exact (E.2 h).comp (E.2 k))⟩
  have prod {f g : I → K.Map β α} {a b} : p f a → p g b → p (fun i => (f i).prod (g i)) (a.prod b) := fun ⟨_, h⟩ ⟨_, k⟩ => by
    have : HasLim fun i => ((f i).prod (g i)).graph := by simp only [Lin.Map.graph_prod]; infer_instance
    refine ⟨this, E.1 ?_⟩
    convert (E.2 h).prod (E.2 k)
    exact Lin.Map.graph_injective (by rw [← ultralimit_graph]; simp [Lin.Map.graph_prod])
  exact toMap_induction (Ω := Ω) (fun f => p (f <| some ·) (f none)) mat comp prod (fun | none => A.map (limOp V) | some i => A.map (·.1 i))
    fun u v => show p (fun i => ((A u v).1 i).val) _ from ⟨inferInstance, (graph_limOp V _).symm⟩

theorem tendsto_matLen_limOp (p : 0 < θ) : Tendsto (fun i => matLen (A.map (·.1 i)) θ / θ) 𝒰 (𝓝 (matLen (A.map (limOp V)) θ / θ)) := by
  obtain ⟨_, e⟩ := lim_toMap V A
  rw [matLen, len_act_eq_test (act_toMap_le (by simp [norm_limOp_le])), ← e]
  refine (V.tendsto_test _ _ p).congr fun i => ?_
  rw [matLen, len_act_eq_test (act_toMap_le (by simp [norm_term_le])), mul_one]

end SteinbergForms.Sheets
