import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.TightEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Densities.SubquotientMeans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.LineOfAnotherBase

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open FormsAsCovers.Summit.Cover (IsTight)

variable {P P' F E K : Type} [OpField F] [OpField E] [Divisors P] [Divisors P'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' n : ℕ} [Grand.HasField n] [NeZero n] {X : Summit.Model P d}
  {X' : Summit.Model P' d'} {Y : X.Over} {H : (convex P).Convex} {H' : (convex P').Convex} {side : Prime.Yoneda.Beside Y.K X'} {J : Site ↪ Site} {o z z' y y' : Deg H} {l l' : ℝ}
  {𝓔 : Y.Sheaf H} {L : Flat fun _ => 𝓔.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {T' : NearSectionPair (Y := side.toOver) H' S} {line : side.toOver.Mod H'}
  {flat : Flat fun _ => line} (R : T'.Trivial flat) {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {c' : P' → Grand.Chain n}
  (α : Acts side.toOver.all (Finer.fast c') (Finer.slow c') O (Y.all.cox H) y y') (φ : O.B' →+* ℕ → Y.flat.Fn) (𝒥 : Finer.Jets side.toOver.Ring Y.flat.Fn Y.all)

variable (T z z' l l') in
structure ActsBy : Prop where
  legs : (0 < l ∧ 0 < l') ∧ y = l • z ∧ y' = l' • z'
  left : ∀ g : Deg H, ∀ s ∈ Y.all.sec g, φ (O.hom (Y.all.of g s)) = fun _ => left Y J s
  right : ∀ g ≥ 0, ∀ s ∈ side.toOver.all.sec (plane (Finer.fast c') (Finer.slow c') g), s ∈ 𝒥.ring ∧ 𝒥.right s ∈ 𝒥.near (plane y y' g).1 ∧ φ (α.of g s) = fun _ => 𝒥.right s
  jets {u : ℝ × ℝ} {s : Subring.center side.toOver.Ring} {x : Up F} : s.1 ∈ side.toOver.all.sec (T'.deg u) → R.Jets u (act flat · · (side.toOver.steady s)) x →
    𝒥.right s = Prime.Yoneda.up T.ι x
  half (t : ℚ × ℚ) : letI u := (T'.deg (t.1, t.2)).1 - plane (Finer.fast c') (Finer.slow c') (t.1 / l, t.2 / l'); letI v := (T.deg (t.1, t.2) - plane z z' (t.1, t.2)).1
    u ∈ Grand.Limit.units P' ∧ 𝒥.Matches side.toOver.all v u ∧ 𝒥.Matches side.toOver.all (-v) (-u)

variable {R α φ 𝒥} in
theorem actsBy [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [FormsAsCovers.Graph.RankOne n] {P₀ : Type} [Divisors P₀] {c₀ : P₀ → Grand.Chain n} {c : P → _} {ℓ ℓ'}
    {𝓤 : Submodule ℚ (P₀ → ℝ)} (σ : Second line) (above : IsAbove c₀ c ℓ) (above' : IsAbove c₀ c' ℓ') (legs : (0 < l ∧ 0 < l') ∧ y = l • z ∧ y' = l' • z')
    (poles : y.1 = Finer.fast c ∧ y'.1 = Finer.slow c) (m : ∀ D, ∀ g ≥ 0, D - plane (Finer.fast c₀) (Finer.slow c₀) g ∈ 𝓤 → 𝒥.Matches side.toOver.all (ℓ D) (ℓ' D))
    (left : ∀ g : Deg H, ∀ s ∈ Y.all.sec g, φ (O.hom (Y.all.of g s)) = fun _ => left Y J s)
    (right : ∀ g ≥ 0, ∀ s ∈ side.toOver.all.sec (plane (Finer.fast c') (Finer.slow c') g), φ (α.of g s) = fun _ => 𝒥.right s)
    (jets : ∀ {u s x}, σ.HasJets R u s x → s ∈ 𝒥.ring ∧ 𝒥.right s = Prime.Yoneda.up T.ι x)
    (halves : ∀ t : ℚ × ℚ, ∃ u ∈ 𝓤, u ∈ Grand.Limit.units P₀ ∧ ℓ u = (T.deg (t.1, t.2) - plane z z' (t.1, t.2)).1 ∧
      ℓ' u = (T'.deg (t.1, t.2)).1 - plane (Finer.fast c') (Finer.slow c') (t.1 / l, t.2 / l')) : ActsBy (J := J) z z' l l' T R α φ 𝒥 := by
  refine ⟨legs, left, fun g p s k => ?_, fun k j => (jets ((Second.hasJets_central (σ := σ) (R := R) _ k).2 j)).2, fun t => ?_⟩
  · have e : ℓ (plane (Finer.fast c₀) (Finer.slow c₀) g) = (plane y y' g).1 ∧ ℓ' (plane (Finer.fast c₀) (Finer.slow c₀) g) = plane (Finer.fast c') (Finer.slow c') g :=
      show ℓ (g.1 • _ + g.2 • _) = g.1 • y.1 + g.2 • y'.1 ∧ ℓ' (g.1 • _ + g.2 • _) = g.1 • _ + g.2 • _ by simp [above.poles, above'.poles, poles]
    have := m _ g p (sub_self (plane (Finer.fast c₀) (Finer.slow c₀) g) ▸ zero_mem 𝓤)
    rw [e.1, e.2] at this; exact ⟨(this k).1, (this k).2, right g p s k⟩
  obtain ⟨u, mem, unit, a, b⟩ := halves t
  rw [← a, ← b, ← map_neg, ← map_neg]
  exact ⟨above'.unit unit, m _ 0 le_rfl (by simpa), m _ 0 le_rfl (by simpa)⟩

variable {R α φ 𝒥} {even : T'.IsEven flat} {sites : T'.reserved = T.reserved} {j : F →ₒ E} {ψ : E →ₒ side.toOver.Fn} {comp : ∀ x, ψ (j x) = T'.ι x}

local notation "𝚪" => NearSectionPair.Trivial.wider R even sites j ψ comp

set_option maxHeartbeats 1000000 in
theorem ActsBy.isTile (h : ActsBy (J := J) z z' l l' T R α φ 𝒥) {near} {Q : Subquotient L J near} (same : 𝒥.near = near) (mod : Q.IsModule O φ V) (le : Q.K ≤ Q.N) (legs : AreLegs z z' T)
    (rich : HasUnits X) (fine : HasUnits X') (pure : Q.IsPure (T := T) 𝚪) {W : Set (Deg H)} (good : ∀ c ∈ W, c + o ∈ Q.good) {B : Prime.Ground} {A : B.Tame tripleUltrafilter} {N : Link A S.toTwin}
    {C : Reduction (Up E)} (reduces : N.Reduces (T := T) 𝚪 C) {ι κ : Query (Y.all.deg H) W → Type} [∀ q, Fintype (ι q)] [∀ q, Fintype (κ q)] {x : ∀ q, Matrix (ι q) (κ q) C.ring}
    (boxes : ∀ q, Q.Boxes (T := T) 𝚪 N o q (x q)) {Z : GaussianFoundations.Flow} {χ : Z → ℝ} (pos : 0 < ∫ v, χ v) {order}
    (thetas : ∀ ε > 0, ∃ u ∈ Grand.Limit.units P', ∃ a b, IsTight c' order χ ε u a b ∧ ∀ θ ≥ 0, ∀ s : Subring.center side.toOver.Ring, IsUnit s →
      s.1 ∈ side.toOver.all.sec ((T'.deg θ).1 - fun p => u p + (a * (c' p).z + b * (c' p).mirror.z)) →
        ∀ δ > 2 * |θ.2 - l' * ∫ v, χ v|, Plane.MatchesCellLattice (T := T) 𝚪 C (side.toOver.steady s) θ (l' * ∫ v, χ v) δ) (𝓕) :
    letI σ (q) := l' * (∫ v, χ v) * Mx.rk ((x q).map C.ρ) * l; α.IsTile χ ((GrMod.twistF O.deg _ o).obj V) l l' 𝓕 σ (σ <| targets ·) order := fun δ δ0 => by
  obtain ⟨⟨l0, l1⟩, rfl, rfl⟩ := h.legs
  subst same
  have each (q) := boxes q (ρ := C.ρ) (proj := C.proj) reduces _ (mul_pos l1 pos) (δ / l / 3) (by positivity)
  obtain ⟨η, η0, means⟩ := Metric.eventually_nhds_iff.1 (𝓕.eventually_all.2 fun q _ => (each q).and (each (targets q)))
  refine ⟨η / 4 / l', by positivity, fun ε ε0 => (thetas ε ε0).imp fun u => .imp_right <| .imp fun a => .imp fun b => .imp_right fun ties e t deg close above => ?_⟩
  obtain ⟨unit, up, down⟩ := h.half t
  obtain ⟨w, minus, plus⟩ := (fine.isModel (Y := side.toOver)).scalar unit
  obtain ⟨ring, mem, val⟩ := h.right _ e.2.1.1 _ (Acts.mem_sec e)
  specialize up plus; specialize down minus
  have θ0 : 0 ≤ ((t.1, t.2) : ℝ × ℝ) := have k : 0 ≤ degrees e := e.2.1.1; by
    rw [deg] at k; exact ⟨by simpa using (le_div_iff₀ l0).1 k.1, by simpa using (le_div_iff₀ l1).1 k.2⟩
  have g : (α.form e).g = plane z z' (t.1, t.2) := show (degrees e).1 • l • z + (degrees e).2 • l' • z' = _ by
    rw [deg, smul_smul, smul_smul, div_mul_cancel₀ _ l0.ne', div_mul_cancel₀ _ l1.ne']; rfl
  have sec : (e.1.2.2.toMul * w⁻¹).1.1 ∈ side.toOver.all.sec ((T'.deg (t.1, t.2)).1 - zeros e) :=
    side.toOver.sec_le (show plane _ _ (degrees e) - zeros e + _ ≤ _ by rw [deg, sub_add_sub_cancel']) (side.toOver.all.mul e.2.2.2.1 plus)
  have low := side.toOver.sec_le (sub_le_self _ e.2.1.2) sec
  obtain ⟨v, jets, scalar, comm⟩ := R.exists_wider even sites j ψ comp θ0 (Units.isUnit _) low
  have eq : 𝒥.right e.1.2.2.toMul.1 * 𝒥.right w⁻¹.1 = Prime.Yoneda.up T.ι v := (𝒥.map_mul ring up.1).symm.trans (h.jets low jets)
  replace close : |t.2 - l' * ∫ v, χ v| < η / 4 := by rwa [div_sub' l1.ne', abs_div, abs_of_pos l1, div_lt_div_iff_of_pos_right l1] at close
  specialize ties _ θ0 _ (Units.isUnit _) (side.toOver.sec_le (sub_le_sub_left above _) sec) (η / 2) (by dsimp only; linarith)
  replace means := means (y := (t.2, η / 2)) (max_lt (close.trans (by linarith)) (by simpa [abs_of_pos η0] using η0))
  refine mod.hasRanks (u := ⟨𝒥.right w⁻¹.1, 𝒥.right w.1, (𝒥.map_mul up.1 down.1).symm.trans ((congrArg (𝒥.right ·.1) w.inv_mul).trans 𝒥.map_one),
    (𝒥.map_mul down.1 up.1).symm.trans ((congrArg (𝒥.right ·.1) w.mul_inv).trans 𝒥.map_one)⟩) (f := α.form e) (ε := δ / l / 3) le legs rich h.left θ0 l0 l1 val g mem (by rw [g]; exact up.2)
    (by rw [g, ← neg_sub]; exact Q.wide down.2) ((𝒥.map_mul ring up.1).symm.trans ((congrArg (𝒥.right ·.1) (mul_comm e.1.2.2.toMul.1 w⁻¹.1)).trans (𝒥.map_mul up.1 ring)))
    (eq ▸ pure comm scalar.unit) good (fun q m => ?_) (by field_simp; linarith)
  exact eq ▸ List.forall_mem_cons.2 ⟨(means q m).1 rfl scalar comm ties, List.forall_mem_singleton.2 ((means q m).2 rfl scalar comm ties)⟩

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
