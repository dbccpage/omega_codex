import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FaceValues.FaceKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.RoundComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.SolvedSubmodules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.Bracket
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.FaceMaps

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Grand Grand.Variety
open FormsAsCovers.Summit.Fibres.Finer (IsTiedTo)
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (DensityRay faceCostConst IsPencilRay AllFit)
open FormsAsCovers.Summit.Prime.Inner.Folding (AdaptedToRay eventually_bracket)
local notation "Cvx" => Grand.Limit.IsConvex

theorem mem_allPoles {P : Type} [Limit.Divisors P] {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H} {B : Ground} {A : B.Tame tripleUltrafilter} {R : Inner Y H A} {h : B.SplitsAt tripleUltrafilter}
    (p : R.Poles h) {u y} (k : p.Mem u y) : (R.allPoles h).Mem u y := by
  refine ⟨p.isConvex k, p.sec k, ?_⟩
  intro _ q; exact p.inv k q

set_option maxHeartbeats 1200000 in
theorem eventually_roundFaceValue (d : ℕ) [NeZero d] : ∀ᶠ N : ℕ in atTop, ∃ (rows : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ [NeZero N] {P ι : Type} [Limit.Divisors P] {X : Summit.Model P d}
    {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F} {S : Products.Generic.Site W} {n : ι} {V : View S n} [Summit.Generic.HasStandard ((W.Y n).all.axes H)]
    {A' : V.B.Tame tripleUltrafilter} [Algebra ℚ (Op V.A.L)] [Algebra ℚ (Op A'.L)] [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {o b g z z' : Deg H} {U} {J : Face o (M := V.M) U V.Z}
    {𝒱 θ a} {ω : DensityRay X 𝒱 g z z' θ a} {γ y δ : ℝ} {α β : ℕ} (cv : Cvx b.1),
    V.Labels J ω b γ y δ → (∀ i, ∃ p q : ℕ, ω.u i + ω.p i = (β + 1) * 2 ^ p ∧ ω.u i = (α + 1) * 2 ^ q) →
    ∀ {Θ : Strong.Ray (W.Y n) H N} {c : V.B.Cell tripleUltrafilter} {φ : Op A'.L →ₒ Op V.A.L}, Θ.D.𝒰 = 𝒱 → Θ.𝔹.h = g → IsTiedTo V.Z A' c Θ.D g z z' θ → (∀ x, V.A.ι (φ x) = A'.ι x) →
    IsPencilRay V.T Θ z z' → AllFit o V.T →
    ∀ {E : (W.Y n).Sheaf H} {L : Model.Over.Flat fun _ => E.M} {k : Deg H → ℕ} {R : ∀ a : Deg H, Cvx a.1 → V.Z.Row L (a + o) (k a)} {j} (f : E.M ⟶ V.M), Yoneda.Sites.IsBaseLattice R →
    Model.Over.IsTaut E.M → (∀ a, Function.Surjective (f.app a)) → (Yoneda.Sites.inner R).IsReady V.Z.splits j Θ → (∀ x, j x ∈ V.B.consts) →
    (∀ {u y}, ((Yoneda.Sites.inner R).allPoles V.Z.splits).Mem u y → (J.inner.allPoles V.Z.splits).Mem u y) →
    ∀ {ρ κ : ℝ}, 0 < ρ → 0 < κ → (∀ m, Lift.IsUnitTest ((W.Y n).all.rich H) (Θ.D.κ m) (Θ.D.h m) fun _ _ _ _ E => Θ.D.t E / κ) → (∀ t ∈ Finset.Icc 1 rows, IsRound J.inner g (t • g + b) (ρ / C)) →
    letI e := C * (1 + κ + a) * ρ + (3 * faceCostConst X * (a * max ρ γ) + δ)
    ∀ᶠ m in 𝒱, Lift.RoundingTestNear (Θ.D.κ m) (Θ.D.h m) ((J.inner.twist cv).module V.Z.splits c m) (Θ.D.t ·) ρ y e ∧
      Lift.HasRounding (Θ.D.κ m) (Θ.D.h m) ((J.inner.twist cv).cone V.Z.splits c m) Θ.D.t ρ y e := by
  filter_upwards [eventually_bracket d, Summit.Generic.eventually_nonempty_reading d (Summit.Generic.reach d + 2 * d + 2), eventually_gt_atTop 0] with N ⟨rows, e, bracket⟩ reads N0
  obtain ⟨D, eD⟩ : ∃ D : ℝ, D = N * 2 := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by rw [eD]; exact one_le_mul_of_one_le_of_one_le (mod_cast N0) one_le_two
  obtain ⟨C, one, wide, large⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((eventually_ge_atTop (D * (d + 2))).and
    (eventually_ge_atTop (|Summit.Generic.Scale.slack d + 1| + (5 * Summit.Generic.reach d ^ 2 * N + 1) + |e|)))).exists
  have total {ρ κ a γ δ x : ℝ} (ρ0 : 0 < ρ) (κ0 : 0 < κ) (a0 : 0 < a) (x0 : 0 < x) :
      κ * ((Summit.Generic.Scale.slack d + 1) * ρ) + (5 * Summit.Generic.reach d ^ 2 * N + 1) * (2 * (ρ / D)) + (e * (1 + |a|) * (ρ / D) + (3 * x * (a * max (ρ / D) γ) + δ)) ≤
        C * (1 + κ + a) * ρ + (3 * x * (a * max ρ γ) + δ) := by
    have two : 2 * (ρ / D) ≤ ρ := le_of_eq_of_le (b := ρ / N) (by rw [eD]; ring) (div_le_self ρ0.le (mod_cast N0))
    have D0 := one_pos.trans_le D1
    grw [two, le_abs_self e, div_le_self ρ0.le D1, le_abs_self (Summit.Generic.Scale.slack d + 1), ← large, abs_of_pos a0]
    have p := abs_nonneg (Summit.Generic.Scale.slack d + 1); have q : (0 : ℝ) ≤ 5 * Summit.Generic.reach d ^ 2 * N + 1 := by positivity
    generalize |Summit.Generic.Scale.slack d + 1| = s, (5 * Summit.Generic.reach d ^ 2 * N + 1 : ℝ) = t at p q
    linarith only [show 0 ≤ (s * (1 + a) + t * (κ + a) + |e| * κ) * ρ by positivity]
  refine ⟨rows + N, C, one, ?_⟩
  rintro _ P ι _ X H F W S n V _ A' _ _ _ o b g z z' U J 𝒱 θ a ω γ y δ α β cv labels dyadic Θ c φ rfl rfl ⟨Ω, _, ψ, Γ, 𝓢, loc, cost, cost', pencils, ⟨within, Φ, emb, x₁, x₂, x₃, x₄⟩, tied, -⟩
    val ray fit E L k R j f bed taut onto ready consts poles ρ κ ρ0 κ0 unit round
  have D0 := one_pos.trans_le D1
  have start : Cvx o.1 := sub_add_cancel o _ ▸ bed.base.add (V.T.isConvex zero_le_one)
  have fits : AllFit (b + o) V.T := fun E L tidy => (fit E L tidy).imp_right fun k a p => add_assoc a b o ▸ k (a + b) (p.add cv)
  have all (a) : Function.Surjective ((f ≫ J.π).app a) := (J.onto a).comp (onto a)
  obtain ⟨π, spec⟩ := Yoneda.Sites.exists_matrices J.big taut J.taut (f ≫ J.π) R J.R
  have full := Lift.isFull_of (R := R) (Q := J.R) (π := π) bed.deep (fun a k => (spec a k).2 k) taut J.taut all
  have entries (a : Deg H) (p : Cvx a.1) (r s) : π.app a r s ∈ Set.range φ := let ⟨_, m, e⟩ := (spec a p).2 p
    (Inner.Folding.map_within within m taut J.taut e r s).imp fun _ e => V.A.ι.injective ((val _).trans e)
  let T : AdaptedToRay (Yoneda.Sites.inner R) V.Z.splits j Θ := ⟨ready, b, cv⟩
  obtain ⟨Λ⟩ := Prime.Strong.nonempty_sheafLayout (N := V.B.rows ∪ ∅) (U := ∅) ((Yoneda.Sites.inner R).twist T.cv) ((V.B.countable.mono Set.subset_union_left).union Set.countable_empty)
    Set.countable_empty (Set.disjoint_empty _) Set.subset_union_left
  obtain ⟨Δ, good⟩ := Strong.exists_descent (φ := φ.toRingHom) (ready.twist T.cv) Λ.J φ.injective fun m r s =>
    (Inner.Folding.act_within within R (m.twist cv) r s).imp fun _ e => V.A.ι.injective ((val _).trans e)
  obtain ⟨O⟩ := CellChoice.nonempty (c := c) consts
  obtain ⟨read⟩ := reads (T.weak O)
  replace poles (r : (Yoneda.Sites.inner R).Poles V.Z.splits) {u y} (m : r.Mem u y) := poles (mem_allPoles r m)
  have keeps := T.keeps_ker π @poles Δ
  have flaws (t) (i : t ∈ Finset.Icc 1 (rows + N)) := (T.koszul_ker π Δ entries (fun a k => (Yoneda.Sites.rk_one J.R k).trans_le <|
    le_of_tendsto_of_tendsto' ((J.R a k).generates.tendsto_dim (J.R a k).1.1) (spec a k).1 fun _ => by rw [LinearMap.range_eq_top.2 (all _)]; rfl) (Finset.mem_Icc.1 i).1 (round t i)).trans
      (ENNReal.ofReal_le_ofReal (show (d + 2) * (ρ / C) ≤ ρ / D by grw [← wide]; exact le_of_eq (by field_simp)))
  replace bracket := bracket T read Δ ω π (η := ρ / D) (tied (b + o) (cv.add start) fits) (whole_of dyadic) ray ⟨within, x₁, x₂, x₃, x₄, pencils, J.clears⟩ fits start taut E.regular val good
    entries keeps (div_pos ρ0 D0) fun t i => flaws t (Finset.Icc_subset_Icc_right le_self_add i)
  have near := labels.bracket dyadic ray pencils fit start taut bed.tidy onto (fun a k => (spec a k).2 k) bracket
  have worth := T.value_of_eventually_bracket O π rfl (full c) Δ read (by omega) (div_pos ρ0 D0) κ0 good entries (T.steady_cut O π @poles rfl (full c)) unit keeps
    (fun t i => flaws t (Finset.Icc_subset_Icc_right le_add_self i)) near
  rw [show N * (2 * (ρ / D)) = ρ by rw [← mul_assoc, ← eD]; field_simp] at worth
  refine worth.mono fun m => .imp (fun k _ _ p q => (k p q).trans ?_) fun ⟨_, _, _, ψ, M, E, p, q, k⟩ => ⟨_, _, _, ψ, M, E, p, q, k.trans ?_⟩
  all_goals exact total ρ0 κ0 ω.pos (Fibres.Finer.FibreRefinement.faceCostConst_pos X)

end FormsAsCovers.Summit.Prime.Interior
