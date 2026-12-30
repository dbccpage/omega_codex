import Gln.GaussianModel.Varieties.Transfer.SolutionsAsKernel
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct
import Gln.GaussianModel.Cohomology.Rank.Action
noncomputable section
namespace GaussianVarieties.Transfer
open Matrix Module Filter Topology GaussianCohomology GaussianFoundations.Laurent Neumann
open Fintype (card)
open scoped Kronecker
variable {S : Blocks} {F R J L α β : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [Fintype J] [Fintype α] [Fintype β] [Fintype L] [DecidableEq L]
  {m : J → S.Mark} {a : S.ι → ℝ} {l : Ultrafilter ℕ} {b : ℝ}

theorem mrank_comp {Λ Ω : Type} [Ring Λ] [Norm Λ] [Neumann Λ] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (A : Matrix α β (Matrix Ω Ω Λ)) : mrank A = mrank (comp _ _ _ _ _ A) / card Ω := by
  have : IsMatrixRank fun α β _ _ (A : Matrix α β (Matrix Ω Ω Λ)) => mrank (comp _ _ _ _ _ A) := by
    refine ⟨fun a b c => ?_, fun a b => ?_⟩
    · have {α β γ : Type} [Fintype β] (a : Matrix α β (Matrix Ω Ω Λ)) (b : Matrix β γ (Matrix Ω Ω Λ)) : comp _ _ _ _ _ (a * b) = comp _ _ _ _ _ a * comp _ _ _ _ _ b := by
        ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
      grw [this, this, mrank_mul_le_left, mrank_mul_le_right]
    · rw [← mrank_fromBlocks, ← mrank_submatrix (fromBlocks (comp _ _ _ _ _ a) 0 0 (comp _ _ _ _ _ b)) (.sumProdDistrib ..) (.sumProdDistrib ..)]
      congr 1; ext ⟨_ | _, _⟩ ⟨_ | _, _⟩ <;> rfl
  rw [this.eq A, comp_one]; simp

theorem mrank_plain {K Λ Ω : Type} [Field K] [Ring Λ] [Norm Λ] [Neumann Λ] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (χ : Matrix Ω Ω K →+* Λ) (A : Matrix α β (Matrix Ω Ω K)) :
    mrank (A.map χ) = (comp _ _ _ _ _ A).rank / card Ω := by
  let := Neumann.trivialNorm K; have := Neumann.of_divisionRing K
  rw [mrank_map, mrank_comp, ← mrank_scalar (.id K)]; rfl

def stageRank (w : ℕ) (A : Matrix α β (L × Qbar × ℝ ⊕ R)) : ℝ := mrank (.of fun (p : α × (L → Fin w)) (q : β × (L → Fin w)) =>
  (A p.1 q.1).elim (fun s => algebraMap Qbar R (Line.jet _ s p.2 q.2)) fun x => if p.2 = q.2 then x else 0) / w ^ card L

variable (R L l) in
structure Limit (w : ℕ → ℕ) where
  {Λ : Type}
  [ring : Ring Λ]
  [norm : Norm Λ]
  [neumann : Neumann Λ]
  x : L × Qbar × ℝ → Λ
  φ : UltraPower R l →+* Λ
  tendsto {α β E : Type} [Fintype α] [Fintype β] (A : Matrix α β (L × Qbar × ℝ ⊕ E)) (y : E → ℕ → R) :
    Tendsto (fun i => stageRank (w i) (A.map (Sum.map id (y · i)))) l (𝓝 (mrank (A.map (Sum.elim x fun e => φ (ultraMk Qbar R l (y e))))))

attribute [instance] Limit.ring Limit.norm Limit.neumann

theorem Limit.lineRank {γ : Germs F R} (U : Limit R L γ.filter fun i => ⌈b * γ.n i⌉₊) (A : Matrix α β _) : mrank (A.map (Sum.elim U.x (U.φ <| γ.emb ·))) = γ.lineRank b A := by
  have := U.tendsto A γ.lift
  simp only [Germs.mk_lift, stageRank, map_apply, Sum.elim_map] at this
  exact this.limUnder_eq.symm

variable (R l) in
theorem exists_action (Θ : ℕ → Type) [∀ i, Fintype (Θ i)] [∀ i, DecidableEq (Θ i)] [∀ i, Nonempty (Θ i)] :
    ∃ (Λ : Type) (_ : Ring Λ) (_ : Norm Λ) (_ : Neumann Λ) (𝒜 : Action Qbar Λ l Θ) (φ : UltraPower R l →+* Λ),
      (∀ A y, Commute (𝒜.act A) (φ (ultraMk Qbar R l y))) ∧ (∀ c, φ (algebraMap Qbar _ c) = 𝒜.act fun _ => c • 1) ∧
      ∀ (Φ : ℕ → Type) [∀ i, Fintype (Φ i)] [∀ i, DecidableEq (Φ i)] [∀ i, Nonempty (Φ i)] (α β : Type) [Fintype α] [Fintype β],
        (∀ {Ψ : ℕ → Type} [∀ i, Fintype (Ψ i)] [∀ i, DecidableEq (Ψ i)] (e : ∀ i, Θ i ≃ Ψ i × Φ i) (A : α → β → ∀ i, Matrix (Φ i) (Φ i) Qbar) (y : α → β → ℕ → R),
          Tendsto (fun i => mrank (of fun (p : α × Φ i) (q : β × Φ i) => A p.1 q.1 i p.2 q.2 • y p.1 q.1 i) / card (Φ i)) l
            (𝓝 (mrank (of fun a b => (𝒜.act fun i => (1 ⊗ₖ A a b i).submatrix (e i) (e i)) * φ (ultraMk Qbar R l (y a b)))))) ∧
        ∀ (χ : ∀ i, Matrix (Φ i) (Φ i) Qbar →+* Matrix (Θ i) (Θ i) Qbar) (A : ∀ i, Matrix α β (Matrix (Φ i) (Φ i) Qbar)),
          Tendsto (fun i => ((comp _ _ _ _ _ (A i)).rank / card (Φ i) : ℝ)) l (𝓝 (mrank (of fun a b => 𝒜.act fun i => χ i (A i a b)))) := by
  let M (i) := Matrix (Θ i) (Θ i) R
  obtain ⟨φ, hφ⟩ : ∃ φ : UltraPower R l →+* Ultra l M, ∀ y, φ (ultraMk Qbar R l y) = Ultra.mk l (R := M) fun i => scalar _ (y i) :=
    ⟨(UltraPower.mk l).liftOfSurjective (UltraPower.mk_surjective l) ⟨(Ultra.mk l).comp (.pi fun i => (scalar _).comp (Pi.evalRingHom _ i)), fun y z =>
      ((Ultra.mk_eq_mk l (y := 0)).2 (((UltraPower.mk_eq_mk l (x := y) (y := 0)).1 (by simpa using z)).congr fun i => by simp [-scalar_apply, Neumann.norm_map])).trans (map_zero _)⟩,
      fun _ => RingHom.liftOfSurjective_comp_apply ..⟩
  obtain ⟨𝒜, act⟩ : ∃ 𝒜 : Action Qbar (Ultra l M) l Θ, ∀ A, 𝒜.act A = Ultra.mk l (R := M) fun i => (A i).map (algebraMap Qbar R) :=
    ⟨⟨(Ultra.mk l).comp (.pi fun i => (algebraMap Qbar R).mapMatrix.comp (Pi.evalRingHom _ i)),
      fun h => Ultra.mk_congr l (h.mono fun _ => congrArg (algebraMap Qbar R).mapMatrix)⟩, fun _ => rfl⟩
  refine ⟨_, _, _, inferInstance, 𝒜, φ, fun A y => ?_, fun c => ?_, fun Φ _ _ _ α β _ _ => ⟨fun {Ψ} _ _ e A y => ?_, fun χ A => ?_⟩⟩
  · rw [hφ, act]; exact Commute.map (funext fun i => by ext; simp [M, Algebra.commutes]) _
  · rw [← (ultraMk Qbar R l).commutes, hφ, act]; congr 1; ext i p q; by_cases e : p = q <;> simp [e]
  · obtain ⟨ψ, h⟩ : ∃ ψ : ∀ i, Matrix (Φ i) (Φ i) R →+* M i, ∀ i a p q, ψ i a p q = diagonal (fun _ => a) (e i p).1 (e i q).1 (e i p).2 (e i q).2 :=
      ⟨fun i => ((compRingEquiv ..).trans (reindexRingEquiv R (e i).symm)).toRingHom.comp (scalar _), fun _ _ _ _ => rfl⟩
    convert tendsto_mrank l (Ultra.mk l) (Ultra.tendsto_norm l) fun i => (of fun a b => (A a b i).map (· • y a b i)).map (ψ i) using 2
    · rw [mrank_map, mrank_comp]; rfl
    refine congrArg _ (ext fun a b => ?_)
    rw [of_apply, hφ, act, ← map_mul]
    exact congrArg _ (funext fun i => ext fun p q => by by_cases k : (e i p).1 = (e i q).1 <;> simp [h, k, M, Algebra.smul_def, one_apply])
  · simp only [act]
    exact (tendsto_mrank l (Ultra.mk l) (Ultra.tendsto_norm l) fun i => (A i).map ((algebraMap Qbar R).mapMatrix.comp (χ i))).congr fun _ => mrank_plain ..

theorem Course.exists_limit (C : Course m a l) {m' : ℕ → J → S.Mark} {u} (eq : ∀ i j, C.ideal i j = (m' i j).ideal ((u : ℕ → _) i)) (vol : ∀ i, 0 < S.vol (C.u · i)) {v}
    (hv : Tendsto (fun i => finrank Qbar (S.sections (C.g · i)) / S.vol (C.u · i)) l (𝓝 v)) {w : ℕ → ℕ} (pos : ∀ i, 0 < w i)
    (width : ∀ k : Moving S, Tendsto (fun i => w i / C.u k i) l (𝓝 b)) (f : J → α → ℕ → R) : ∃ (U : Limit R (Leg S) l w) (r : ℝ),
      Tendsto (fun i => rdim R (Problem.sol (.range fun j => (m' i j, (f j · i))) (u i) (C.g · i)) / S.vol (C.u · i)) l (𝓝 (card α * v - r)) ∧
      C.Reads Qbar b (fun s => U.x (s.1, C.σ s.1.1 s.2.1, s.2.2)) (U.φ <| algebraMap Qbar _ ·) (fun j p => U.φ (ultraMk Qbar R l (f j p))) r := by
  have big : ∀ᶠ i in l, 1 ≤ S.vol (C.u · i) := (eventually_all.2 fun k => if h : S.moving k then (C.moving k h).1.eventually_ge_atTop 1 else
    .of_forall fun i => (C.fixed k h i).1.ge).mono fun i h => Finset.one_le_prod₀ fun k _ => one_le_pow₀ (h k)
  let Ω (i) := Fin (finrank Qbar (S.sections (C.g · i))) ⊕ Fin ⌈S.vol (C.u · i)⌉₊
  obtain ⟨ρ, ⟨hρ, -⟩, size⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).ultrafilter_le_nhds' (l.map fun i => ⌈S.vol (C.u · i)⌉₊ / S.vol (C.u · i))
    (big.mono fun i h => ⟨(one_le_div (vol i)).2 (Nat.le_ceil _), (div_le_iff₀ (vol i)).2 (Nat.ceil_le_two_mul (by linarith))⟩)
  choose q hq using fun i => exists_presents_small (Ω := Ω i) (g := (C.g · i)) (m' i) (u i) (by simp [Ω])
  have (i : ℕ) : NeZero (w i) := .of_pos (pos i)
  have (i : ℕ) : Nonempty (Ω i) := ⟨.inr ⟨0, Nat.ceil_pos.2 (vol i)⟩⟩
  obtain ⟨Λ, _, _, _, 𝒜, φ, comm, scalar, lim⟩ := exists_action R l fun i => Ω i × (Leg S → Fin (w i))
  refine ⟨⟨fun s => 𝒜.act fun _ => 1 ⊗ₖ Line.jet _ s, φ, fun {α β E} _ _ A y => ?_⟩, _, ?_, .mk (ι := .id _) C.σ (.id _) (fun _ => rfl) C.same
    (q := q) (.of_forall fun i => Presents.like (fun _ _ => id) (funext (eq i) ▸ hq i : Presents _ _ (C.ideal i) _))
    (ρ := v + ρ) (by linarith [ge_of_tendsto' hv fun i => div_nonneg (by simp) (vol i).le])
    ((hv.add size).congr (by simp [Ω, add_div])) width 𝒜 (fun _ _ _ => comm ..) (fun _ => rfl) scalar (fun k α β _ _ A => ?_) rfl⟩
  · have := (lim _ α β).1 (fun _ => .refl _) (fun a b _ => (A a b).elim (Line.jet _) 1) fun a b => (A a b).elim 1 y
    rw [show A.map (Sum.elim _ _) = of fun a b => (𝒜.act fun _ => 1 ⊗ₖ (A a b).elim (Line.jet _) 1) * φ (ultraMk Qbar R l ((A a b).elim 1 y)) by
      ext a b; cases h : A a b <;> simp [h, show 𝒜.act (fun _ => 1) = 1 from map_one _]]
    simp only [Equiv.coe_refl, submatrix_id_id, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at this
    refine this.congr fun i => ?_
    rw [stageRank]; congr 2; ext p q
    exact (fun z => by cases z; exacts [(Algebra.algebraMap_eq_smul_one _).symm, (ite_smul ..).trans (by simp)] : ∀ z : _ ⊕ E, (z.elim (Line.jet _) 1 : Matrix _ _ Qbar) p.2 q.2 • (z.elim 1 y : ℕ → R) i =
      (z.map id (y · i)).elim (fun s => algebraMap Qbar R (Line.jet _ s p.2 q.2)) fun x => if p.2 = q.2 then x else 0) (A p.1 q.1)
  · have := (lim Ω α J).1 (fun _ => .prodComm ..) (fun _ j => (q · j)) fun a j => f j a
    have e (i j) : ((1 : Matrix (Leg S → Fin (w i)) (Leg S → Fin (w i)) Qbar) ⊗ₖ q i j).submatrix (Equiv.prodComm (Ω i) (Leg S → Fin (w i))) (Equiv.prodComm (Ω i) _) = q i j ⊗ₖ 1 := ext fun _ _ => mul_comm ..
    simp only [e] at this
    refine ((hv.const_mul _).sub ((hv.add size).mul this)).congr fun i => ?_
    rw [← add_div, show (_ + _ : ℝ) = card (Ω i) by simp [Ω], div_mul_div_cancel₀' (by positivity), (hq i).sol (f · · i)]; ring
  convert (lim _ α β).2 (fun i => ((uncurry (Ω i) _ fun _ => w i).comp (oneKroneckerHom _)).comp
    ((slot (fun k : Moving S => Spare (S.factor k).Var → Fin (w i)) k).comp (C.σ k).mapMatrix)) fun i => subst (Line.jet fun _ => w i) A using 2
  · rfl
  refine congrArg _ (ext fun a b => ?_)
  simp only [subst, of_apply, map_apply]
  obtain s | n := A a b
  · exact congrArg 𝒜.act (funext fun i => jet_sigma (L := fun k : Moving S => Spare (S.factor k).Var) (Ω i) (fun _ => w i) (C.σ k) k s)
  · simp only [Sum.elim_inr, map_intCast]; exact (map_intCast 𝒜.act n).symm

end GaussianVarieties.Transfer
