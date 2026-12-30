import Gln.GaussianModel.SteinbergForms.Canonical.Purity.RationalGenerators.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChartsOnLimitFibres

namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling
open Cover.Lengths (Reads)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {n : ℕ} [n.AtLeastTwo]

section
variable {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.Datum] {Y : Fibre n K} {X : Target Y} {ι a m : Type} [Fintype ι] [Fintype a] [Fintype m] {B : Y.Pt → K.Sub ι}
  {U V : Set Site} {w w' : Width} {η η' : ℝ}

theorem Generators.approx {Z} (r : Reads Y B Z) : HodgeMetricFramesVote.Approx Y {Y.gauss.mean} B := fun i ε p => by
  obtain ⟨Φ, l⟩ := r _ (half_pos p)
  replace l := le_of_add_le_of_nonneg_left l dist_nonneg
  obtain ⟨A, d, k⟩ := Cover.Lengths.approx_formula Φ (𝓕 := {Y.gauss.mean}) i _ (half_pos p)
  refine ⟨A, d, fun w e => e ▸ (Y.gauss.mean.mono fun y => dist_triangle (A y) (Φ.sub y) (B y)).trans ?_⟩
  rw [Weight.map_add]; exact (add_le_add (k Y.gauss.mean rfl) l).trans (add_halves ε).le

theorem Target.IsLine.tensor {N ψ} {φ : K.Map Unit Unit} (h : X.IsLine w η B) (oB : ∀ y, On U (B y)) (cU : U.Countable) (cV : V.Countable) (d : Disjoint V U) (fit : X.V.Fits N ψ)
    (sN : N.sites ⊆ V) (oφ : On V φ.graph) (eq : φ.range = N.space) (width : w + N.width ≤ w') (peak : ∀ i, η + X.V.bound * ψ.peak i ≤ η') (l : η ≤ η') (pη : 0 ≤ η)
    (one : Fintype.card m * (N.unit * ψ.area) ≤ 1) (G : K.Map a (m × ι)) : X.IsLine w' η' fun y => G.preimage ((B y ⊔ (φ.preimage (N.K (X.pt y) ψ)).pow ι).right m) := by
  obtain ⟨r, L, χ, κ, _, f, fits, apart, le, rank, range, near⟩ := h
  obtain ⟨T, t, o⟩ := exists_on f.graph
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint cU (t.union (Set.countable_iUnion fun j => (L j).countable)) cV d
  have sub j : ((L j).move g).sites ⊆ Vᶜ := (Set.image_mono fun _ m => .inr (Set.mem_iUnion_of_mem j m)).trans off.subset_compl_left
  have of : On Vᶜ ((perm g).onMap f).graph := by rw [← Hom.map_graph]; exact On.mono (On.image (On.inl o) g) off.subset_compl_left
  have pos : 0 ≤ N.unit * ψ.area := X.exc_K fit (X.pt Y.gauss.mean.nonempty.some) ▸ exc_nonneg ..
  replace range : ((perm g).onMap f).range ≤ (Finset.univ.inf fun j => ((L j).move g).space).pow _ := by simpa [Hom.map_finsetInf] using (perm g).mono range
  replace near : (Y.gauss.mean fun y => exc (((perm g).onMap f).preimage ((Finset.univ.sup fun j => ((L j).move g).K (X.pt y) (χ j)).pow _)) (B y)) ≤ η := by
    refine near.trans_eq' (congrArg _ (funext fun y => ?_))
    rw [← HodgeMetricFramesVote.excess_perm₃ g, On.fixed (oB y) fix]; simp [Hom.map_finsetSup]
  generalize (perm g).onMap f = f at of range near
  refine ⟨r + 1, Fin.cons N (L · |>.move g), Fin.cons ψ χ, m × κ, inferInstance, (((diag κ φ).comp f).right m).comp G, Fin.cases fit fun j => X.move (fits j) g, ?_,
    fun i => ?_, ?_, Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (mem_pow.2 fun ⟨i, k⟩ => ?_), ?_⟩
  · have k j := disjoint_compl_right.mono sN (sub j)
    exact Fin.cases (Fin.cases (by simp) fun j _ => k j) fun i => Fin.cases (fun _ => (k i).symm) fun j h => (Set.disjoint_image_iff g.injective).2 (apart (by simpa using h))
  · have := width i; simp [Fin.sum_univ_succ] at this ⊢; constructor <;> linarith [le i, peak i]
  · simp [Fin.prod_univ_succ]; linear_combination Fintype.card m * (N.unit * ψ.area) * rank + (1 + η) * one + l
  · have z := mem_pow.1 (range (Lin.Map.mem_image.2 ⟨fun j => G x (i, j), mem_top, rfl⟩)) k
    refine (show φ.image (Finset.univ.inf fun j => ((L j).move g).space) ≤ _ from Finset.le_inf fun j _ => ?_) (Lin.Map.mem_image.2 ⟨_, z, by ext; simp [diag_apply]⟩)
    refine j.cases ((φ.image_mono le_top).trans eq.le) fun j => (φ.image_mono (Finset.inf_le (Finset.mem_univ j))).trans ?_
    have o := On.mono ((L j).move g).on_space (sub j)
    simpa using span.mono (act_pow_le φ ((L j).move g).space)
  refine (Y.gauss.mean.mono fun y => ?_).trans (near.trans l)
  have o : On Vᶜ (Finset.univ.sup fun j => ((L j).move g).K (X.pt y) (χ j)) :=
    Finset.sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun j _ => On.mono (Stalk.on_K ..) (sub j)
  have oN := On.mono (N.on_K (X.pt y) ψ) sN; have oB := oB y
  have oA : On V (φ.preimage (N.K (X.pt y) ψ)) := Class.HasMap.preimage oφ oN
  have rA := X.exc_K fit (X.pt y)
  rw [← eq, excess_range₂, excess_of_ge₂ le_top] at rA
  rw [show (Finset.univ.sup fun j => (Fin.cons (α := fun _ => Stalk K X.G X.P) N (L · |>.move g) j).K (X.pt y) (Fin.cons (α := fun _ => Cell X.G) ψ χ j)) =
    (Finset.univ.sup fun j => ((L j).move g).K (X.pt y) (χ j)) ⊔ N.K (X.pt y) ψ from eq_of_forall_ge_iff fun _ => by simp [Fin.forall_fin_succ, and_comm]]
  generalize (Finset.univ.sup fun j => ((L j).move g).K (X.pt y) (χ j)) = Z at o ⊢
  have oZ : On Vᶜ (f.preimage (Z.pow κ)) := Class.HasMap.preimage of (by sites)
  have e (F : K.Map ι κ) (Z : K.Sub Unit) : (F.right m).preimage (Z.pow _) = (F.preimage (Z.pow _)).right m := by ext; simp
  grw [Lin.Map.preimage_comp, G.excess_preimage_le₄, e, excess_right₃, Lin.Map.preimage_comp, pow_sup, preimage_diag (U := Vᶜ) φ (eq ▸ N.K_le ..) (by sites) (by sites) (by sites),
    excess_mono₃ (preimage_sup_pow f _ _ oA) le_rfl, excess_sup_pow₂ (by sites) (by sites)]
  have := exc_nonneg (f.preimage (Z.pow κ)) (B y)
  simp [← rA] at one ⊢; linear_combination exc (f.preimage (Z.pow κ)) (B y) * one

end

variable {ι : Type} [Finite ι] {C : ι → Chart n} {Q : Common C}

def Twigs.Closed (X : Twigs Q) : Prop := ∀ {N w w' η η' δ U T} {B : Family C (Fin N)}, X.Line w η B → T ∈ X.frames δ → Set.Countable U → (∀ p y, On U (B p y)) →
  (w + fun _ => δ) ≤ w' → 0 ≤ η → η < η' → ∀ᶠ β in T.thin, ∀ {Θ e m k} (S : Stem Q Θ e) (g : ∀ p, (C p).K.Map (Fin k) (Fin m × Fin N)), S.IsRationalFormOf T β → Disjoint S.U U → m * S.μ ≤ 1 →
    letI A : Family C _ := fun p y => (g p).preimage ((B p y ⊔ (S.A p y).pow _).right _)
    Q.Mem A → (∀ p, (C p).Reads (A p)) → X.Line w' η' A

theorem Twigs.of_closed {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {v : S.Var} {Z : ∀ p, (C p).Twinned} (h : Q.Carries v Z) :
    (of h).Closed := by
  intro _ w w' η η' δ U T B line mT cU oB le pη lt
  choose N mN cell thin width sites space eq using mT
  filter_upwards [eventually_all.2 fun p => letI := (C p).datum; (eq p).and <| (thin p).eventually <|
    ((Z p).X.thin_fits (mN p)).and (PairedFactors.thin_peak (Z p).X (a := fun _ => η) (fun _ => lt)), T.exc_eq] with β thin μ Θ e m k S g ⟨eμ, sT, φ, _, oφ, range, eA⟩ d one mem reads
  refine ⟨mem, fun p => ?_⟩
  let := (C p).datum
  obtain ⟨eq, fit, peak⟩ := thin p
  refine ⟨Generators.approx (reads p), ?_⟩
  simp only [eA, ← eq]
  exact (line.2 p).2.tensor (oB p) cU (S.balanced p).countable d fit (sites p ▸ sT) (on_onMap _ oφ) (by simp [space, ← range, Hom.map_image]) (by rwa [width]) (by simpa using (peak ·)) lt.le pη
    (by rwa [← (Z p).X.exc_K fit ((Z p).X.pt (C p).mean.nonempty.some), space, eq, μ.2, ← eμ, Fintype.card_fin]) _

end SteinbergForms.Canonical
