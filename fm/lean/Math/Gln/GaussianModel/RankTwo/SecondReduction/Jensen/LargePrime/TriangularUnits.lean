import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.StaircaseLattice
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.BlockSplitting

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Polynomial Leaf
open GaussianFoundations.Motives (Qbar)
open Lattices (G)

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (V : Place 𝓛.toFunctions K) {m : ℕ} {Q : Width τ}
  {S S' T : Set Site} {κ : Type} [Finite κ]

theorem dilate_mul {L : Lin} [Ranked L] {R} [PolyClosed R] [Q.Linear] (ℬ : Acts Q R L) {a b} (h : Powers R a) (k : Powers R b) :
    ℬ.affine κ a 0 * ℬ.affine κ b 0 = ℬ.affine κ (b * a) 0 := DFunLike.ext _ _ fun x => by simpa using ℬ.affine_affine h .zero k .zero x

structure Triangular (S : Set Site) (t : K.Map Unit (Fin m)) (Y : K.Sub Unit) (u : K.Map Unit Unit) : Prop where
  lies : On S u.graph
  bijective : Function.Bijective u
  ball : u.submodulePreimage (ball 0) = ball 0
  step : u.preimage Y = Y
  polys : ∀ s ∈ Set.Icc (0 : ℚ) 1, u.preimage (t.preimage (V.polys.cut _ (m * s)).ker) = t.preimage (V.polys.cut _ (m * s)).ker

variable {V} {t : K.Map Unit (Fin m)} {ρ : ℚ}

theorem on_deep (s : ℝ) : On V.polys.sites (V.polys.cut κ s).ker := Class.relPreimage _ ((isAdic V).on_oper (.jet (by simp) _)) (Class.bot _)

theorem Triangular.preact_eq {Y u} (h : Triangular V S t Y u) (sp : Splits T t) (d : Disjoint T V.polys.sites) (int : t.submodulePreimage (ValuedField.ball 0) = ValuedField.ball 0)
    (pos : 0 ≤ ρ) : u.submodulePreimage (t.submodulePreimage (V.polyLat m ρ)) = t.submodulePreimage (V.polyLat m ρ) := eq_of_forall_le_iff fun L => by
  simp only [← act_le_iff, le_polyLat_iff V pos]
  refine forall₂_congr fun s mem => ?_
  have sup (X Y) : u.submodulePreimage (X ⊔ Y) = u.submodulePreimage X ⊔ u.submodulePreimage Y := by
    simp only [Lin.Map.submodulePreimage, ← Lin.Map.image_inv _ _ (sub.onMap_bijective h.bijective), Lin.Map.image_sup]
  rw [← add_zero (_ * _), ← twist_ball]
  simp only [act_le_iff, sp.preact_sup (X := twist _ (ValuedField.ball 0)) (by simp) (lies_sub.2 (On.compl (on_deep _) d)), sup, preact_twist, int, h.ball, preact_sub, h.polys s mem]

theorem absorbs_factor [Q.Linear] {ℬ : Acts Q Adm K} {ε v l R σ} (pair : ∀ σ : Equiv.Perm Site, Disjoint S (σ '' V.polys.sites) → Paired ℬ (V.polys.map (perm σ).toHom))
    (c : S.Countable) (pos : 0 < Q.scale) (ε0 : 0 ≤ ε) (fit : v < Q.scale) (f : V.factors l R) (off : ∀ a, On Sᶜ (perm σ (R a))) :
    Absorbs S ε v (fun w => ℬ.polys Unit (w / Q.scale)) (fun a => ℬ.kernel Unit 1 (datum.emb a) (ε / Q.scale)) l fun a => perm σ (R a) := by
  obtain ⟨rfl, θ, mem, rfl⟩ := f
  have k := V.polys.countable.image σ
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint (S := σ '' V.polys.sites \ S) (k.mono Set.sdiff_subset) k c Set.disjoint_sdiff_right
  rw [← Set.image_comp, ← Equiv.Perm.coe_mul] at d
  have eq (a) : (V.polys.map (perm (g * σ)).toHom).kernel Unit 1 (datum.emb a) θ = perm σ (V.polys.kernel Unit 1 (datum.emb a) θ) :=
    .trans (by rw [Acts.map_kernel]) ((perm_mul ..).trans (On.fixed (On.inter (On.image ((isAdic V).on_kernel ..) σ) (off a)) fix))
  convert (pair _ d).absorbs (S := S) pos (by simp) ε0 (Set.Ioo_subset_Icc_self mem) fit fun w =>
    by simpa [Acts.map_polys] using On.compl (On.image ((isAdic V).on_polys (κ := Unit) w) _) d using 1
  exacts [by simp, (funext eq).symm]

theorem exists_evaluation [Q.Linear] {ℬ : Acts Q Adm K} (X : Marked 𝓛) {ε v : ℝ} {u : G → K.Map Unit Unit} {l : G → Qbar} (adic : IsAdic ℬ V.p V.abs S')
    (pair : ∀ σ : Equiv.Perm Site, Disjoint S' (σ '' V.polys.sites) → Paired ℬ (V.polys.map (perm σ).toHom)) (sp : Splits T t) (int : t.submodulePreimage (ball 0) = ball 0)
    (c : S.Countable) (le : S' ∪ (T ∪ V.polys.sites) ⊆ S) (dX : Disjoint X.sites S) (dT : Disjoint T V.polys.sites) (dS : Disjoint S' (T ∪ V.polys.sites))
    (ρ0 : 0 ≤ ρ) (small : ε ∈ Set.Ioc 0 Q.scale) (fit : v < Q.scale) (unit : ∀ g, Affine V.p g → V.abs (l g) = 1)
    (tri : ∀ g, Affine V.p g → Triangular V S t (ℬ.kernel Unit 1 (datum.emb (Congruence.Rows.slope g)) (ε / Q.scale)) (u g)) :
    ∃ E : Evaluation V.p V.factors X.sites (V.meanJets X m ρ) v ε, E.unit = Q.scale⁻¹ ∧ E.P v = ℬ.polys Unit (v / Q.scale) ∧ E.Z = fun g =>
      (u g).preimage (ℬ.kernel Unit 1 (datum.emb (Congruence.Rows.slope g)) (ε / Q.scale) ⊔ t.preimage ((V.polys.affine _ (l g) 0).preimage (V.emb (X.jet g m)))) := by
  have ε0 := small.1
  have pos := ε0.trans_le small.2
  obtain ⟨lS, lT, lV⟩ : S' ⊆ S ∧ T ⊆ S ∧ V.polys.sites ⊆ S := by simpa using le
  have lP : Lies V.polys.sites (V.polyLat m ρ) := V.models.sites ▸ V.lies_polyLat m ρ
  have lC : Lies (T ∪ V.polys.sites) (t.submodulePreimage (V.polyLat m ρ)) := preact_eq_relPreimage t _ ▸ Class.relPreimage _ (lies_sub.2 (On.inl sp.lies)) (Lies.inr lP)
  have onA (g) : On V.polys.sites (V.polys.affine (Fin m) (l g) 0).graph := (isAdic V).on_oper (.affine (by simp) (by simp))
  have onJ (g) : On (V.polys.sites ∪ X.sites) ((V.polys.affine _ (l g) 0).preimage (V.emb (X.jet g m))) :=
    Class.relPreimage _ (On.inl (onA g)) (V.emb.on (V.models.sites ▸ Class.comap _ (X.on_jets ..)))
  have onK (g) : On (T ∪ (V.polys.sites ∪ X.sites)) (t.preimage _) := Class.relPreimage _ (On.inl sp.lies) (On.inr (onJ g))
  have lC' := Lies.mono lC (Set.union_subset lT lV)
  refine ⟨{
    sites := S, countable := c, disjoint := dX, C := t.submodulePreimage (V.polyLat m ρ), P w := ℬ.polys Unit (w / Q.scale), V a := ℬ.kernel Unit 1 (datum.emb a) (ε / Q.scale)
    Z := _, unit := _, pos := inv_pos.2 pos, lies := lC'
    lattice := int ▸ ⟨(V.polyLat_within m ρ).1.submodulePreimage_mono t, (V.polyLat_within m ρ).2.submodulePreimage_mono t⟩
    on_P _ := On.mono (adic.on_polys _) lS
    on_V _ := On.mono (adic.on_kernel ..) lS
    on_Z := ?_, le := ?_, len_eq := ?_
    interpolates {w} h := .mul (by simpa using adic.interpolates V.abs_emb (κ := Unit) (v := w) pos ε0 (by simpa using div_le_one_of_le₀ (h.trans fit.le) pos.le))
      (fun _ => adic.on_kernel ..) (Lies.compl lC dS) lC' lS
    absorbs _ := absorbs_factor (fun σ d => pair σ (d.mono_left lS)) c pos ε0.le fit }, rfl, rfl, rfl⟩
  · exact fun {g} aff => Class.relPreimage _ (On.inl (tri g aff).lies) (Class.sup _ (On.inl (On.mono (adic.on_kernel ..) lS)) (On.mono (onK g) (by clear * - lT lV; grind)))
  · exact fun {g} aff => (tri g aff).step.ge.trans (Lin.Map.preimage_mono _ le_sup_left)
  intro g M M' aff o o' w
  have off {M : K.Mod Unit} (o : Lies Sᶜ M) : Lies S'ᶜ (M • t.submodulePreimage (V.polyLat m ρ)) := by generalize t.submodulePreimage _ = C at lC; clear * - lC o dS lS; sites
  have one := unit g aff
  have l0 : l g ≠ 0 := fun z => by simp [z] at one
  obtain ⟨π, abs⟩ := V.exists_abs_eq ρ
  have w' : M • t.submodulePreimage (V.polyLat m ρ) ≲ M' • t.submodulePreimage (V.polyLat m ρ) := by generalize t.submodulePreimage (V.polyLat m ρ) = C at lC'; clear * - w o o' lC'; exact w.smul .rfl
  have bij : Function.Bijective (V.polys.affine (Fin m) (l g) 0) :=
    bijective_unit ⟨V.polys.affine _ (l g) 0, V.polys.affine _ (l g)⁻¹ 0, by simp [dilate_mul, l0, Acts.affine_one], by simp [dilate_mul, l0, Acts.affine_one]⟩
  have step := Tube.len_sup_pow (R := ℬ.kernel Unit 1 (datum.emb (Congruence.Rows.slope g)) (ε / Q.scale))
    (w'.trans_le le_sup_left) (off o)
    (Class.sup _ (off o') (lies_sub.2 (On.compl (onK g) (by clear * - dS dX lS; grind)))) (by simpa using adic.on_kernel ..)
  rw [pow_unit, sup_assoc, sup_comm (sub _), ← Hom.map_sup, ℬ.rk_kernel (by simp) (by positivity) (div_le_one_of_le₀ small.2 pos.le) (by simp),
    sp.len_eq lT (Lies.mono lP lV) (Lies.compl lP dT) (On.compl (onJ g) (dT.union_right (dX.mono_right lT).symm)) o o' w,
    len_sup_preimage bij (On.mono (onA g) lV) (Lies.mono lP lV)
      (by conv_lhs => rw [V.polyLat_eq abs]
          rw [V.polyLat_eq (π := l g * π) (by simp [one, abs]), ← dilate_mul _ (by simp) (by simp)]; simp [Lin.Map.submodulePreimage, Lin.Map.mul_eq_comp]) o o' w] at step
  refine (len_sup_preimage (tri g aff).bijective (tri g aff).lies lC' ((tri g aff).preact_eq sp dT int ρ0) o o' w _).trans (step.trans ?_)
  simp [Place.meanJets, div_eq_mul_inv]

end RankTwoForms.Integers.Jensen.Far
