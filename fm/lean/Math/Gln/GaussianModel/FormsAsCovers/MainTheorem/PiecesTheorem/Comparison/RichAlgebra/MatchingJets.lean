import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Tilings.BoxIsTile
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetAlgebra

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
open Transport (Dom IsAmple)
open FormsAsCovers.Summit.Cover (IsTight)
open scoped FormsAsCovers.Summit.Fibres.Finer

variable {P P' P₀ F : Type} [OpField F] [Divisors P] [Divisors P'] [Divisors P₀] {d d' n : ℕ} [Grand.HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))]
  [FormsAsCovers.Graph.IsGauss (Grand.Fld n)] [FormsAsCovers.Graph.RankOne n] {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {H : (convex P).Convex} {H' : (convex P').Convex}
  {side : Prime.Yoneda.Beside Y.K X'} {J : Site ↪ Site} {a o y y' : Deg H} {l l' : ℝ} {𝓔 : Y.Sheaf H} {L : Flat fun _ => 𝓔.M} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F}
  {T : NearSectionPair H S} {T' : NearSectionPair (Y := side.toOver) H' S} {line : side.toOver.Mod H'} {flat : Flat fun _ => line} {R : T'.Trivial flat} {c₀ : P₀ → Grand.Chain n} {c : P → Grand.Chain n}
  {c' : P' → Grand.Chain n} {ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {ℓ' : (P₀ → ℝ) →ₗ[ℝ] P' → ℝ} {𝓤 : Submodule ℚ (P₀ → ℝ)}

variable (T T' c₀ c c' ℓ ℓ' 𝓤) in
structure IsTwo (g v : ℝ × ℝ) (u : P₀ → ℝ) : Prop where
  mem : u ∈ 𝓤
  unit : u ∈ Grand.Limit.units P₀
  le : u ≤ plane (Finer.fast c₀) (Finer.slow c₀) g
  poles : ∃ n χ, (X.val n · χ) = ℓ u ∧ ℓ u ⊔ 0 = plane (Finer.fast c) (Finer.slow c) g
  top : ℓ u = plane (Finer.fast c) (Finer.slow c) g - T.deg v
  fine : ℓ' u = plane (Finer.fast c') (Finer.slow c') g - T'.deg v

set_option maxHeartbeats 800000 in
theorem exists_richAlgebra_of_matching_jets (𝒥 : Finer.Jets side.toOver.Ring Y.flat.Fn Y.all) (σ : Second line) (even : T'.IsEven flat) (rich : HasUnits X) (fine : HasUnits X') (H0 : 0 ≤ H.1) {near}
    {Q : Subquotient L J near} {Z ρ} (t : Q.IsTrue a o T Z ρ) (same : 𝒥.near = near) (lefts : 𝒥.left = left Y J)
    (jets : ∀ {u s x}, σ.HasJets R u s x → (s ∈ 𝒥.ring ∧ 𝒥.right s = Prime.Yoneda.up T.ι x) ∧ Prime.Yoneda.up T.ι x ∈ Z) (above : IsAbove c₀ c ℓ) (above' : IsAbove c₀ c' ℓ')
    (m : ∀ D, ∀ g ≥ 0, D - plane (Finer.fast c₀) (Finer.slow c₀) g ∈ 𝓤 → 𝒥.Matches side.toOver.all (ℓ D) (ℓ' D)) {u v} (pencil : ArePencils c₀ u v) (mem : u.1 ∈ 𝓤 ∧ v.1 ∈ 𝓤)
    (pos : 0 < l ∧ 0 < l') (poles : y.1 = Finer.fast c ∧ y'.1 = Finer.slow c) {u₁ u₂} (one : IsTwo T T' c₀ c c' ℓ ℓ' 𝓤 (l⁻¹ • (1, 0)) (1, 0) u₁)
    (two : IsTwo T T' c₀ c c' ℓ ℓ' 𝓤 (l'⁻¹ • (0, 1)) (0, 1) u₂) :
    ∃ (O : Finer.Over (Y.all.deg H)) (A : Language.Rich (O.axes (Y.all.axes H))) (α : Acts side.toOver.all (Finer.fast c') (Finer.slow c') O (Y.all.cox H) y y') (φ : _) (K : Type)
      (_ : Ring K) (_ : Algebra ℚ K) (_ : BigLength K) (V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)), A.nef = (Y.all.cox H).nef ∧ Nonempty (Rate.Moves O.deg .univ) ∧ Q.IsModule O φ V ∧
      ActsBy (J := J) (l⁻¹ • y) (l'⁻¹ • y') l l' T R α φ 𝒥 ∧ ∀ h, IsAmple A h → Q.Feeds (l⁻¹ • y) (l'⁻¹ • y') l l' α φ ∧ Both c c' c₀ 𝓤 ℓ ℓ' α {ρ | φ ρ.x = 0 ∧ Dom A h ρ.g} := by
  have := (rich.isModel (Y := Y)).toIsWhole
  obtain ⟨O, A, α, φ, nef, moves, wide, left, right, both⟩ := 𝒥.exists_both (rich.isModel (Y := Y)) (fine.isModel (Y := side.toOver)) above above' pencil mem m poles
  rw [lefts] at left
  obtain ⟨K, _, _, _, V, mod⟩ := Q.exists_module (O := O) (φ := φ) (same ▸ wide) H0
  have e {G : Type} [AddCommGroup G] [Module ℝ G] (z z' : G) (v : ℝ × ℝ) : plane z z' v = v.1 • z + v.2 • z' := rfl
  have split {G : Type} [AddCommGroup G] [Module ℝ G] (f : ℝ × ℝ →ₗ[ℝ] G) (s t) : f (s, t) = s • f (1, 0) + t • f (0, 1) := by rw [← map_smul, ← map_smul, ← map_add]; simp
  have nonneg (g : ℝ × ℝ) (p : 0 ≤ g) : 0 ≤ plane (Finer.fast c) (Finer.slow c) g := fun _ =>
    add_nonneg (mul_nonneg p.1 (div_nonneg (Grand.Chain.z_nonneg _) (Nat.cast_nonneg _))) (mul_nonneg p.2 (Grand.Chain.z_nonneg _))
  have acts : ActsBy (J := J) (l⁻¹ • y) (l'⁻¹ • y') l l' T R α φ 𝒥 := actsBy σ above above' ⟨pos, (smul_inv_smul₀ pos.1.ne' _).symm, (smul_inv_smul₀ pos.2.ne' _).symm⟩ poles m left right
    (jets · |>.1) fun t => ⟨-((t.1 : ℝ) • u₁ + (t.2 : ℝ) • u₂), by simpa only [Rat.cast_smul_eq_qsmul] using neg_mem (add_mem (𝓤.smul_mem t.1 one.mem) (𝓤.smul_mem t.2 two.mem)),
      neg_mem (add_mem (Submodule.smul_mem _ _ one.unit) (Submodule.smul_mem _ _ two.unit)),
      by rw [split T.deg t.1]; simp [one.top, two.top, e, poles]; module, by rw [split T'.deg t.1]; simp [one.fine, two.fine, e]; module⟩
  refine ⟨O, A, α, φ, K, _, inferInstance, inferInstance, V, nef, moves, mod, acts, fun h ample => ⟨feeds 𝒥 same t above above' pos poles m ?_ left right
    (List.forall_mem_cons.2 ⟨⟨_, one.mem, one.unit, one.le, one.poles⟩, List.forall_mem_singleton.2 ⟨_, two.mem, two.unit, two.le, two.poles⟩⟩) (fun E => ?_) (both h ample) pencil, both h ample⟩⟩
  · exact nonneg
  have := pos.1; have := pos.2
  obtain ⟨k, large⟩ := exists_nat_ge (max ((degrees E).1 * l) ((degrees E).2 * l'))
  replace large : degrees E ≤ (k / l, k / l') := ⟨(le_div_iff₀ pos.1).2 (le_of_max_le_left large), (le_div_iff₀ pos.2).2 (le_of_max_le_right large)⟩
  obtain ⟨unit, up, -⟩ := acts.half (k, k)
  simp only [Rat.cast_natCast] at unit up
  obtain ⟨w, -, plus⟩ := (fine.isModel (Y := side.toOver)).scalar unit
  have sec : (w⁻¹ * E.1.2.2.toMul).1.1 ∈ side.toOver.all.sec (T'.deg (k, k)) := side.toOver.sec_le
    (le_sub_iff_add_le.1 (sub_le_sub_left (sub_nonneg.1 ((α.nef (sub_nonneg.2 large)).2.trans_eq (map_sub ..))) _)) (side.toOver.all.mul plus (Acts.mem_sec E))
  obtain ⟨x, j, -⟩ := R.exists_scalar even (u := (k, k)) ⟨k.cast_nonneg, k.cast_nonneg⟩ sec
  obtain ⟨⟨-, val⟩, inside⟩ := jets ((Second.hasJets_central (σ := σ) (R := R) _ sec).2 j)
  replace val := (𝒥.map_mul (up plus).1 (acts.right _ E.2.1.1 _ (Acts.mem_sec E)).1).symm.trans val
  refine ⟨k, _, val ▸ inside, val ▸ (j.isUnit even sec (Units.isUnit _)).map _, Model.Over.wideSec_mono (sub_le_sub (le_of_eq (congrArg Subtype.val ?_)) ?_) (Q.wide (same ▸ (up plus).2))⟩
  · rw [← map_nsmul]; exact congrArg _ (by ext <;> simp)
  simpa [e, poles, α.form_g, smul_smul, div_eq_mul_inv] using sub_nonneg.1 ((nonneg _ (sub_nonneg.2 large)).trans_eq (map_sub ..))

end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
