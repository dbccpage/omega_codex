import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Generation
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Subspaces.Lemmas

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory MulOpposite Submodule
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {τ : Twist K} {a : Bop K}

theorem Grove.smul_sec_mem {T₀ : Framing K} {I} {D E : Grove T₀ I} {𝔉 𝔊 F s} (l : (Bop.val a).image (D.test 𝔉) ≤ E.test 𝔊) (f : F ∈ 𝔉)
    (m : s ∈ D.T.label.lat D.T.cocycle (D.T.metric * D.woods.mono F)) : ∃ c : Bop K, op c • D.T.source.sec = s ∧
      op (a * c) • E.T.source.sec ∈ 𝔊.sup fun G => span (Bop K)ᵐᵒᵖ (E.T.label.lat E.T.cocycle (E.T.metric * E.woods.mono G) : Set E.T.label.Fun) := by
  replace m : s ∈ D.woods.sections D.T 𝔉 := Finset.le_sup (f := fun F => D.T.ideal (D.woods.mono F)) f ((D.T.label.span_lat ..).le (subset_span m))
  have n : s ∈ D.T.label.sections D.T.cocycle := (Finset.sup_le fun _ _ => inf_le_left : D.woods.sections D.T 𝔉 ≤ _) m
  simp only [Label.span_lat]
  refine ⟨_, D.T.source.code_smul_sec n, ((E.wide.full 𝔊).comap E.T.source.decode).mem_iff.2 (.trans ?_ (l.trans ((E.T.source.sub_eq _).trans_le inf_le_right)))⟩
  exact (Bop.range_mul ..).trans_le (Lin.Map.image_mono _ ((D.T.source.mem_iff (D.wide.full 𝔉) n).1 m))

section

variable {P Γ H P₁ Γ₁ H₁ P' Γ' H' I : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P'] [TopologicalSpace H'] [MeasureSpace H'] [Group Γ'] [MulAction Γ' P'] [MulAction Γ' H']
  {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L' : Label K P' Γ' H'}

theorem _root_.SteinbergRankThree.Lam.IsProduct.encode_eq {e} (h : IsProduct e L L₁ L') {j} {T : L'.Source j} (d : Disjoint T.sites L₁.allSites) (f : T.proj = 1)
    (o : a.On T.sitesᶜ) {r : L.Fun} {y} {b c : Bop K} (k : ∀ w, r (e.leaf.pair y w) = a * (T.sec w * b * c)) : h.encode T r y = a * (b * c) := by
  rw [h.encode_apply d, ← one_mul (b * c), ← (T.code_apply T.sec).symm.trans f, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [k, ((T.on_inv w).commute o disjoint_compl_right).left_comm, mul_assoc, mul_assoc]

theorem Pieces.Within.of_left {M : Curves.Weights} {φ : M.S →+* Module.End (UnitBallSubring₆ K) L.Fun} {A B : Pieces φ}
    (h : ∃ t, ∀ b, deep t ((A.obj b).map (restrictScalarsIntegral K _ (L.left 1))) ≤ B.obj b) : A.Within B := h.imp fun _ h b =>
  (deep_mono le_rfl fun x m => mem_map.2 ⟨x, m, Jets.Fun.ext fun z => ((Cuts.off (L := L.toCuts) .one).left_apply x z).trans (one_mul _)⟩).trans (h b)

variable [TatePeriod] [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁] [IsLamination P' Γ' H'] [Fintype I] {X : τ.Over L I} {X₁ : τ.Over L₁ I} {X' : τ.Over L' I}
  {U U' ι κ : Type} [AddCommGroup U] [Module (Bop K)ᵐᵒᵖ U] [AddCommGroup U'] [Module (Bop K)ᵐᵒᵖ U']

theorem Twist.Over.Coding.lattices_margin_le_fit_sup {j ρ j₁ ρ₁ j' ρ' θ} {θ' : κ → _} (C : X.Coding X₁ j ρ j₁ ρ₁) (C' : X'.Coding X₁ j' ρ' j₁ ρ₁) (o : L₁.Avoids a) {𝔊 : Finset κ}
    {g : ι → U →ₗ[(Bop K)ᵐᵒᵖ] L.Fun} {g' : ι → U' →ₗ[(Bop K)ᵐᵒᵖ] L'.Fun} {Λ : Submodule (UnitBallSubring₆ K) U} {Λ' : κ → Submodule (UnitBallSubring₆ K) U'}
    (e : twistLattice L j θ X.margin = ⨆ k, Λ.map ((g k).restrictScalars _)) (e' : ∀ G, twistLattice L' j' (θ' G) X'.margin = ⨆ k, (Λ' G).map ((g' k).restrictScalars _))
    (l : (𝔊.sup fun G => twistLattice L' j' (θ' G)) ≤ twistLattice L' j' ρ')
    (h : ∀ s ∈ Λ, ∃ s' ∈ 𝔊.sup fun G => span (Bop K)ᵐᵒᵖ (Λ' G : Set U'), ∀ k z, a * C.code (g k s) z = C'.code (g' k s') z) :
    twistLattice L j θ X.margin ≤ C.genericFibrePreimage C' a ((𝔊.sup fun G => twistLattice L' j' (θ' G)) X'.margin) := fun x m => C.mem_genericFibrePreimage_of_margin C' (l _) m <| by
  have u {G} (m : G ∈ 𝔊) := Finset.le_sup (f := fun G => twistLattice L' j' (θ' G)) m X'.margin
  generalize (𝔊.sup fun G => twistLattice L' j' (θ' G)) X'.margin = M at u
  suffices twistLattice L j θ X.margin ≤ ((span (Bop K)ᵐᵒᵖ (M.map C'.code : Set L₁.Fun)).restrictScalars (UnitBallSubring₆ K)).comap (restrictScalarsIntegral K _ (L₁.left a) ∘ₗ C.code) from this m
  refine e.trans_le (iSup_le fun k => map_le_iff_le_comap.2 fun s n => ?_)
  obtain ⟨s', n, v⟩ := h s n
  have : (𝔊.sup fun G => span (Bop K)ᵐᵒᵖ (Λ' G : Set U')) ≤ (span (Bop K)ᵐᵒᵖ (M : Set L'.Fun)).comap (g' k) := Finset.sup_le fun G m =>
    span_le.2 fun s n => mem_comap.2 (subset_span (u m ((e' G).ge (mem_iSup_of_mem k (mem_map_of_mem n)))))
  change L₁.left a (C.code (g k s)) ∈ span _ _
  rw [Jets.Fun.ext fun z => (o.off.left_apply ..).trans (v k z)]
  exact apply_mem_span C'.code (this n) fun _ => mem_map_of_mem

end

variable [TatePeriod]

theorem Map.nef_sub_pull {A A' : Type} [Fintype A] [Fintype A'] (B : Type) [Fintype B] (e : A' ↪ A) :
    ((polar A B).line (Tr A B) - (Map.pull e id).line ((polar A' B).line _)).Nef := by
  classical
  convert Line.Nef.sum (s := (Finset.univ.map e)ᶜ) fun a _ => (Map.x B a).nef (nef_line Lam.polarisation)
  simp only [Map.polar_line, map_add, map_sum, ← (Finset.univ.map e).sum_add_sum_compl, Finset.sum_map]
  exact (add_sub_add_right_eq_sub ..).trans (add_sub_cancel_left ..)

theorem exists_torus_gens {B : Type} [Fintype B] (Y : Label K (B → Clˣ) (B → Period) (B → Odometer)) {S : Set Site} (c : S.Countable) (d : Disjoint Y.allSites S)
    (m : ℝ) : ∃ (n : ℕ) (v : Fin n → Y.Fun), (∀ k, IsOff S (v k)) ∧ ∀ {A : Type} [Fintype A] [DecidableEq A] (T : DisjointFramings K A) {L}
      (h : IsProduct (Pt.kinds A B) L T.label Y) {r : Sheaf σ A}, T.source.sites ⊆ S → r.Wide (fun a => (T a).w) →
        L.lat (Sheaf.cocycle B (fun a => (T a).w) * ∏ b, (Character.y b).cocycle m) (Sheaf.weight B (fun a => (T a).w) r * ∏ b, (Character.y b).weight m) =
          ⨆ k, (T.label.lat T.cocycle (T.metric * r)).map ((h.tens (v k)).restrictScalars _) := by
  let y (b : B) : Character (B → Clˣ) (B → Period) := ⟨(· b), Pi.evalMonoidHom _ b, isFn_apply b, fun _ _ => rfl⟩
  have f := ((IsNef.pi (ρ := fun _ : B => Torus.polarisation.weight (σ := σ) (H := Odometer) 1) fun _ => Torus.polarisation.ample.isNef.power (.expo 1)).isNefApproximable_of_isNef
    (Cocycle.Keeps.pi fun _ => Torus.polarisation.keeps_weight 1)).mul (.prod (s := .univ) fun b _ => (y b).isFair_character m)
  obtain ⟨n, v, o, g⟩ := Y.exists_openLat f c d
  refine ⟨n, v, o, fun {A} _ _ T L h r s ⟨_, l, w⟩ => ?_⟩
  have k : IsNefApproximable T.cocycle (T.metric * r) := ((w.isWide l).isGood (w.keeps_mul _)).isNefApproximable_of_isGood
  replace k := h.kunneth k f (fun k y => (o k y).mono (Set.compl_subset_compl.2 ((Set.union_subset T.source.label_subset T.source.chart_subset).trans s))) g
  refine Eq.trans ?_ k
  refine congrArg₂ L.lat ?_ ?_
  · ext; simp only [Sheaf.cocycle, Cocycle.mul_apply, Factors.cocycle_apply, Cocycle.prod_apply, Character.cocycle_apply, mul_assoc]; rfl
  · funext i g z; simp only [Sheaf.weight, Factors.weight, Pi.mul_apply, Finset.prod_apply, Character.weight, mul_assoc]; rfl

theorem Twist.Stage.Row.lattices_margin_eq_lat [τ.Sound] {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] {Z : τ.Stage I} (R : Z.Row A) (j ρ) :
    twistLattice R.pi j ρ R.toOver.margin = R.pi.lat (j * ∏ b, (Character.y b).cocycle τ.margin) (ρ * ∏ b, (Character.y b).weight τ.margin) := rfl

end SteinbergRankThree.Bundles
