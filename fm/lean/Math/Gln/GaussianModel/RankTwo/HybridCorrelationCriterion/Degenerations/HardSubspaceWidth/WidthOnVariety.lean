import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.WidthBound
import Gln.GaussianModel.RankTwo.Algebraicity.NarrowDegeneration.IndependentPoints
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.ApproximateIsomorphism
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Degeneration
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored Displacement HardSubspace₂ Lin.Sub Finset Filter Topology
open Algebraicity₂.Narrow (Between Thick isChart_graph exists_tuples exists_position exists_still)
open Function (update)
open scoped BigOperators

variable {E k : Lin} [Tensor E] [Tensor k] {I : Type} {𝒰 : Ultrafilter I}

section
variable {m R : ℕ}

theorem thick {s} (h : s ∈ MultiSurfaceFunctions.tuples 𝒰 m) : Thick 𝒰 (· ∈ s) := by
  intro A a
  refine (Eventually.and (f := MultiSurfaceFunctions.tuples 𝒰 m) (p := (· ∈ s)) h ?_).exists
  clear h s
  induction m with
  | zero => simp
  | succ m h =>
    refine eventually_bind.2 (h.mono fun z h => eventually_map.2 (Eventually.mono (p := (· ∈ A)) a fun n m i => ?_))
    cases i using Fin.lastCases <;> simp [m, h]

theorem eventually_le {𝒱 : Ultrafilter (Fin R → I)} {w : (Fin R → I) → ℝ} {B ε : ℝ} {s : Set (Fin m → I)} {i} (p : 0 < m) (t : s ∈ MultiSurfaceFunctions.tuples 𝒰 m)
    (box : ∀ A ∈ 𝒱, ∃ L : Fin R → Fin m → I, (∀ i, L i ∈ s) ∧ ∀ c : Fin R → Fin m, (fun i => L i (c i)) ∈ A)
    (h : ∀ n, (∀ᶠ a in 𝒰, w (update n i a) ≤ B) ∧ ∀ z ∈ s, ∀ z' ∈ s, ∑ a, w (update n i (z a)) ≤ ∑ a, (w (update n i (z' a)) + ε)) :
    ∀ᶠ n in 𝒱, w n ≤ B + ε := by
  refine (𝒱.em _).resolve_right fun a => ?_
  obtain ⟨L, l, a⟩ := box _ a
  have : NeZero m := ⟨p.ne'⟩
  obtain ⟨b, h⟩ := h (L · 0)
  obtain ⟨z, m, b⟩ := thick t _ b
  obtain ⟨j, -, h⟩ := exists_le_of_sum_le univ_nonempty (h _ (l i) z m)
  refine a (update 0 i j) ?_
  simp only [Function.apply_update L]
  exact h.trans (add_le_add (b j) le_rfl)

end

variable [Countable I]

theorem exists_charts [Complete k] [IsRich k] (u : (Laurent.Op (FieldUltrapower 𝒰 k))ˣ) : ∃ v : I → Graph k, (∀ n, IsChart (v n)) ∧ ulim _ v = u.1.graph := by
  obtain ⟨X, -, e⟩ := exists_ultralimit_eq u.1.graph
  choose θ _ b d using fun n => (rich_top (Ω := k)).exists_bijective_near (R := X n) trivial
  refine ⟨fun n => (θ n).graph, fun n => IsChart.iff.2 ⟨by simp, fun x r => (b n).1 (by simpa using r)⟩, e ▸ ultralimit_eq_iff.2 (squeeze_zero (fun _ => dist_nonneg) d ?_)⟩
  have t := tendsto_rk_ultralimit (K := fun _ => k) (ι := Unit) 𝒰
  convert (((t fun n => (X n).comap .inl).add (t fun n => (X n).comap .inr)).const_mul 2).add ((tendsto_rk_ultralimit _ X).const_sub (Nat.card Unit : ℝ)) using 2
  simp [e, (isChart_graph u).injective]

theorem tendsto_width {J : Type} [Fintype J] (W : Maass.Partition k J) (X : I → k.Sub Unit) :
    Tendsto (fun n => width W (X n)) 𝒰 (𝓝 (width (W.image (udiag 𝒰 k).toEmb) (ulim _ X))) :=
  (tendsto_rk_ultralimit _ X).sub (tendsto_finsetSum _ fun j _ => by simpa using tendsto_rk_ultralimit 𝒰 fun n => X n ⊓ W j)

structure Position {J : Type} [Fintype J] (W : Maass.Partition k J) (S : J → Set Site) (U : Set Site) (σ : ℝ) where
  (low high : J → k.Sub Unit)
  middle : k.Sub Unit
  between : Between W (On U) σ low high middle
  «on» : On U middle
  idle (j) : On (S j)ᶜ (low j) ∧ On (S j)ᶜ (high j)

variable [Complete E] [IsRich E] [Complete k] {f : SitedFieldEmbedding E k} {R S : Set Site} {θ ε : ℝ} {F : SubField (FieldUltrapower 𝒰 E)}

theorem inv_le (𝓗 : HardSubspace E 2) (δ : Deg f f R) (isField : MultiSurfaceFunctions.IsFunctions F) {v : Fin 𝓗.R → I → Graph k} {g : Fin 𝓗.R → Equiv.Perm Site} (pos : 0 < θ) (cS : S.Countable)
    (hv : ∀ j n, IsChart (v j n) ∧ On S (v j n)) (field : ∀ j, MultiSurfaceFunctions.fieldOver F f (ulim 𝒰 (v j))) (off : ∀ j, Disjoint 𝓗.S₀ (g j '' S))
    (apart : Pairwise fun j j' => Disjoint (g j '' S) (g j' '' S)) (dR : Disjoint R (𝓗.S₀ ∪ ⋃ j, g j '' S)) (le : ε ≤ 1 / 𝓗.L)
    (close : ∃ s ∈ MultiSurfaceFunctions.tuples 𝒰 𝓗.m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables (.id k) ε (v · ∘ z) (v · ∘ z'))
    (generic : ∀ i p, ∀ P : Position ((𝓗.Q.map (· i)).image f.toEmb) (g · '' S) (𝓗.S₀ ∪ ⋃ j, g j '' S) 𝓗.σ, letI W := (𝓗.Q.map (· i)).image ((udiag 𝒰 k).comp f).toEmb
      width (W.map (𝓗.y · p)) (δ.upow 𝒰 (turn (W.mix fun j => perm (g j) (ulim 𝒰 (v j))) (udiag 𝒰 k P.middle))) < θ * 𝓗.σ) : 1 / 𝓗.L ≤ 𝓗.b ^ 2 * (4 * θ) := by
  have sub j : g j '' S ⊆ 𝓗.S₀ ∪ ⋃ j, g j '' S := fun s m => .inr (Set.mem_iUnion_of_mem j m)
  obtain ⟨𝒱, box⟩ := exists_tuples 𝒰 𝓗.R
  let φ j n := perm (g j) (v j n)
  have hφ j n : IsChart (φ j n) ∧ On (g j '' S) (φ j n) := ⟨(hv j n).1.map _, On.image (hv j n).2 _⟩
  let Y (n : Fin 𝓗.R → I) := turn (total (𝓗.Q.image f.toEmb) fun i j => φ j (n i)) (f 𝓗.U)
  have narrow i p : ∀ᶠ n in 𝒱, width ((𝓗.Q.image f.toEmb).map fun π => 𝓗.y (π i) p) (δ (Y n)) ≤ θ * 𝓗.σ + 3 * (θ * 𝓗.σ) := by
    let W := 𝓗.Q.map (· i)
    have w : W.In (On (𝓗.S₀ ∪ ⋃ j, g j '' S)) := (𝓗.Q_on.subset Set.subset_union_left).map _
    have eW : (𝓗.Q.image f.toEmb).map (· i) = W.image f.toEmb := Maass.Partition.ext fun _ => by simp [W, Partition.map_apply, Partition.image]
    have eW' : ((𝓗.Q.image f.toEmb).map fun π => 𝓗.y (π i) p) = (W.image f.toEmb).map (𝓗.y · p) :=
      Maass.Partition.ext fun _ => eq_of_forall_ge_iff fun _ => by simp [W, Partition.map_apply]; grind
    let Φ n := (W.image f.toEmb).mix (φ · n)
    replace field : MultiSurfaceFunctions.fieldOver F f (ulim 𝒰 Φ) := by
      simp only [Φ, φ, Partition.mix, ultralimit_finsetSup, ultralimit_inf, ulim_const_eq_ultrapowerDiagonal, ultralimit_perm]
      exact Class.finsetSup _ fun j _ => Class.inf _ (SubField.perm_mem _ _ (field j)) (MultiSurfaceFunctions.fieldOver_const _)
    obtain ⟨m, p0, s, hs, close⟩ := ((eventually_gt_atTop 0).and (isField.eventually_close (y := fun _ : Unit => Φ) (fun _ => field) (mul_pos pos 𝓗.σ_pos))).exists
    refine eventually_le (i := i) p0 hs (box _ _ fun _ => thick hs) fun n => ?_
    obtain ⟨B, B', X, bt, oX, idle, h⟩ := exists_position (𝓗.map f) off apart (θ := fun i j => φ j (n i)) (fun _ _ => hφ ..) i
    have h a : Y (update n i a) = turn (Φ a) X := by
      refine Eq.trans ?_ ((h (φ · a) fun _ => hφ ..).trans (congrArg (fun W : Maass.Partition _ (Fin 𝓗.R) => turn (W.mix (φ · a)) X) eW))
      exact congrArg (turn · _) (congrArg _ (Function.comp_update (fun a j => φ j a) n i a))
    simp only [h, eW']
    have oΦ n := (w.emb f).mix fun j => On.mono (hφ j n).2 (sub j)
    refine ⟨(tendsto_width ..).eventually_le_const (lt_of_eq_of_lt ?_ (generic i p ⟨B, B', X, eW ▸ bt, oX, idle⟩)), fun z m z' m' => ?_⟩
    · rw [← δ.degenerationUltrapower_ultralimit 𝒰 fun n => On.compl (turn_mem _ (oΦ n) oX) dR]
      exact congrArg₂ _ (Maass.Partition.ext fun _ => by simp [W, Partition.map_apply, Partition.image]) (congrArg _ (by simp [φ, W, Partition.mix]))
    have test z m z' m' := δ.sum_le (close z m z' m') δ.countable (fun _ => On.compl (oΦ _) dR) (fun _ => On.compl (oΦ _) dR) (On.compl oX dR)
    generalize (W.image f.toEmb).map (𝓗.y · p) = V
    have := add_le_add (test z m z' m' ⊤) (add_le_add (test z' m' z m (V true)) (test z' m' z m (V false)))
    simp only [width, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib, inf_top_eq, Function.comp, sum_const, nsmul_eq_mul] at this ⊢
    linarith
  obtain ⟨s, hs, close⟩ := close
  obtain ⟨z, m⟩ := Ultrafilter.nonempty_of_mem hs
  obtain ⟨Z, mZ, narrow⟩ := box _ _ (fun _ => thick hs) _ (eventually_all.2 fun i => eventually_all.2 (narrow i))
  obtain ⟨a, still⟩ := exists_still 𝓗 f (X := fun i j a => v j (Z i a)) (Y := fun j a => v j (z a)) le_rfl (fun i => by
    obtain ⟨T, Θ, u, t, p, o, h⟩ := close _ (mZ i) z m S cS
    exact ⟨T, Θ, by simp [u], t, p, o, fun j => (h j).trans le⟩) (Fintype.card_fin _) cS off apart (fun _ j _ => hv j _) fun j _ => hv j _
  have oU : On Rᶜ 𝓗.U := On.compl (On.inl 𝓗.U_on) dR
  have oY n : On Rᶜ (Y n) := turn_mem _ (On.compl (((𝓗.Q_on.subset Set.subset_union_left).emb _).mix fun _ =>
    composite_mem _ fun _ => On.mono (hφ ..).2 (sub _)) dR) (SitedFieldEmbedding.on _ oU)
  have wide := 𝓗.wide f (δ (Y fun i => Z i (a i)))
    ((congrArg _ (δ.base oU)).ge.trans ((δ.dist_le (oY _) (f.on oU)).trans still))
  have := wide.trans (expect_le ⟨⟨0, 𝓗.R_pos⟩, mem_univ _⟩ fun i _ => sum_le_sum fun p _ => narrow a i p)
  refine le_of_mul_le_mul_right ?_ 𝓗.σ_pos
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at this
  convert this using 1 <;> ring

end RankTwoForms.Hybrid.Narrow
