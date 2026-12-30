import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.UpperBoundCost
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.FramesAtPlace
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Statement
import Gln.GaussianModel.RankTwo.Congruence.Rows.MarkedPoints.SlopeClasses
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.ExplicitKernels

noncomputable section
namespace RankTwoForms.Integers.Jensen.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Finset Congruence Leaf
open Lattices (G coord)
open Series (ground fibre)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L E K : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] {F : Points.Far W} [F.Principal] [Countable F.I] {P : F.Chart} {Λ : Levels W} {S : Set Site}
  {A : F.Pt → F.K.Sub Unit} [Tensor E] [Tensor K] [ValuedField K] {𝒜 : Line τ E} {𝓛 : Leaf 𝒜} {V : Place 𝓛.toFunctions K} {X : Marked 𝓛} {B : SubField F.K}
  {c : F.I → ℤ} {emb : PartialFieldEmb (ground P.toPolys B c) K} {x : GaussianFoundations.Galois.Point L K}

theorem exists_of_derivatives (h : Through V x P.frame) {m M n : ℕ+} {r : Rig P.frame Λ S m M n} {k} (D : Series.Derivatives emb x V.p r.shape k) (le : X.sites ⊆ S)
    {ρ : ℚ} {v : ℝ} (pos : 0 ≤ ρ) (fit : v < M) :
    ∃ E : Evaluation V.p V.factors X.sites (V.meanJets X m ρ) v (M / n), E.unit = (M : ℝ)⁻¹ ∧ E.P v = x (r.P.polys Unit (v / M)) ∧ E.Z = fun g =>
      (D.U (Rows.slope g)).1.preimage (x (r.shape.step (Rows.slope g)) ⊔
        (x r.wide.split.graph).relPreimage ((x (P.frame.affine (Fin m) (datum.emb ((coord g).stretch : Fld)) 0).graph).relPreimage (V.emb (X.jet g m)))) := by
  obtain ⟨ℬ, _, carries, adic⟩ := h.acts r.P
  obtain ⟨t, graph, splits, int, flag⟩ := h.exists_split r.wide
  obtain ⟨T, off, cT, lies⟩ := On.exists_countable_family D.off
  obtain ⟨PC, PS, CS⟩ : Disjoint r.P.sites r.C.sites ∧ Disjoint r.P.sites S ∧ Disjoint r.C.sites S := by have := r.apart; simp at this; simp [this]
  have sites : ↑r.wide.digits.sites ∪ V.polys.sites = r.C.sites := by rw [h.sites, r.wide.sites_eq]
  have scale : (Λ.width M).scale = M := Λ.scale_width (by simp)
  have order : (M / n / M : ℝ) = (n : ℝ)⁻¹ := by field_simp
  have fixed (a) {Y} (e : (D.U a).1.image Y = Y) : (D.U a).1.preimage Y = Y := by
    conv_lhs => rw [← e, Lin.Map.preimage_image, (D.U a).1.injective_iff.1 (bijective_unit _).1, sup_bot_eq]
  have := exists_evaluation X (ε := M / n) (v := v) (u := fun g => (D.U (Rows.slope g)).1) (l := fun g => (datum.emb ((coord g).stretch : Fld))) adic
    (fun σ d => h.paired (Ψ' := P.frame.move σ) carries (fun a adm => by
      simp only [Planes.Frame.move, Acts.map_act, ← Hom.map_graph, h.polys adm]; exact (x.map_perm ..).symm) (by simpa [h.sites] using d)) splits int
    ((r.P.finite.union r.C.finite).countable.union cT) (by simp [sites]) (((PS.union_left CS).union_left (Set.subset_compl_iff_disjoint_right.1 off)).symm.mono_left le)
    (h.sites ▸ Finset.disjoint_coe.2 r.wide.disjoint) (sites ▸ PC) pos ⟨by simp, by rw [scale]; exact div_le_self (by simp) (Nat.one_le_cast.2 n.pos)⟩ (by rwa [scale])
    (fun g aff => by rw [V.abs_emb, Lattices.IntMat.stretch]; split <;> simp [Rows.abv_eq_one _ aff, Rows.abv_eq_one _ V.p.mu_notMem])
    fun g _ => ⟨On.inr (lies _), bijective_unit _, by
      conv_lhs => rw [← D.act_ball (Rows.slope g), ValuedField.preact_act, (D.U _).1.injective_iff.1 (bijective_unit _).1]
      simp, by simpa only [scale, order, carries.kernel] using fixed _ (D.image_step (Rows.slope g)),
      fun s ⟨a, b⟩ => by rify at a b; exact flag s ⟨a, b⟩ ▸ fixed _ (D.image_polys _ (sub_nonneg.2 b))⟩
  have aff (l : Qbar) : x (P.frame.affine (Fin m) l 0).graph = (V.polys.affine (Fin m) l 0).graph := h.polys.oper (.affine (by simp) (by simp))
  simpa only [scale, order, carries.kernel, carries.polys, graph, aff, Lin.Map.preimage] using this

set_option maxHeartbeats 400000 in
theorem algebraic (h : Through V x P.frame) {shapes old} (named : ShapesDefinedOverSubfield P.frame Λ S shapes old)
    (derivatives : ∀ D ∈ shapes, ∀ k > 0, Nonempty (Series.Derivatives emb x V.p D k))
    (emb_compatibility : ∀ {ι : Type} [Finite ι] {Y : L.Sub ι}, old Y → B (F.limit.lim fun _ => Y) ∧ emb (fibre F fun _ => Y) = x Y)
    (smooth : Smooth P S A) (le : X.sites ⊆ S) (unit : ∀ᶠ i in F.𝒰, ¬((F.q i : ℕ) : ℤ) ∣ c i) (J : ∀ m, G → F.K.Res.Sub (Fin m))
    (dilate : ∀ m g, (P.low.res.oper _ _ fun i f => f.comp (.C (c i.1 : Qbar) * .X)).preimage (J m g) = P.jets A m g)
    (mem : ∀ m g, ground P.toPolys B 1 (P.jets A m g) ∧ ground P.toPolys B c (J m g)) (jet : ∀ m g, emb (J m g) = V.emb (X.jet g m))
    (d : Disjoint P.low.sites Λ.sites) {σ : ℝ} {D : ℕ → ℝ}
    (line : ∀ m > 0, Dense.LineBezout P.toPolys d (fun i => Points.Grid.LocalRingAtPrime.gen (F.p i)) (Dense.longJets P A 1 m) σ (D m - 2 * m)) : V.Algebraic X σ D := by
  intro m m0 ρ ρ0 𝒰 u
  refine (show Tendsto (· - (2 * m : ℝ)) atTop atTop from tendsto_atTop_add_const_right _ _ tendsto_id).frequently
    (((line m m0).and_eventually (eventually_ge_atTop (2 * m : ℝ))).mono ?_)
  rintro v ⟨line, large⟩ δ δ0
  lift m to ℕ+ using m0
  have m0 : (0 : ℝ) < m := by simp
  obtain ⟨M, line, wide⟩ := (tendsto_PNat_val_atTop_atTop.eventually ((line (δ / 4) (by positivity)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * v)))).exists
  obtain ⟨N, cost⟩ := (smooth.cost_eventually_upper_bound d m M (η := δ / 4) (by positivity)).exists_forall_of_atTop
  refine (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat (M : ℝ), (eventually_gt_atTop 0).mono (by simp)⟩).frequently
    ((line.and_eventually (eventually_gt_atTop (N : ℕ))).mono ?_)
  rintro n ⟨⟨k, β, sk, sβ, bound⟩, big⟩
  lift n to ℕ+ using N.pos.trans big
  obtain ⟨r, shape, split, affine⟩ := named m M n (by have := N.pos; omega)
  obtain ⟨β', sβ', cost⟩ := cost n big.le r
  obtain ⟨U⟩ := derivatives _ shape n n.pos
  obtain ⟨E, e₁, e₂, e₃⟩ := exists_of_derivatives h U le ρ0 (v := v - 2 * m) (by linarith)
  refine ⟨E, (k · + 2 * m), fun g => β g + β' g, u ?_, fun l T good inj => ?_⟩
  · filter_upwards [sk.le, sβ.le, sβ'] with R a b e
    exact ⟨(Rows.Small.add ⟨sk.1, sk.2, sk.3, a⟩ (.const R (by positivity))).mono (by simp), (Rows.Small.add ⟨sβ.1, sβ.2, sβ.3, b⟩ e).mono (by linarith)⟩
  have base {ι : Type} [Finite ι] {Y : L.Sub ι} (o : old Y) (c) : ground P.toPolys B c (fibre F fun _ => Y) :=
    SubField.fibres_red (Gauss.le_adjoin _ _ _ (emb_compatibility o).1)
  have eq (l Y) : (r.wide.far F).preimage ((P.low.res.affine (Fin m) l 0).preimage Y) =
      (fibre F fun _ => r.wide.split.graph).relPreimage ((fibre F fun _ => (P.frame.affine (Fin m) l 0).graph).relPreimage Y) :=
    congr(Lin.Sub.relPreimage $(r.wide.val_far F) (.relPreimage $(val_affine P.toPolys m l) Y)).symm
  have inv := inj.leftInvOn_invFunOn
  generalize Function.invFunOn Rows.slope T = γ at inv
  have main := (U.bound (T.image Rows.slope) (v := (v - 2 * m) / M) (w := v / M)
    (J' := fun a => (r.wide.far F).preimage ((P.low.res.affine (Fin m) (datum.emb ((coord (γ a)).stretch : Fld)) 0).preimage (J m (γ a))))
    (forall_mem_image.2 fun g k => ⟨Rows.padicNorm_slope _ (good g k).2,
      by rw [r.wide.sites_eq, P.sites_frame, Set.union_assoc]; exact Class.relPreimage _ (On.inl (r.wide.splits_far F).lies) (On.inr (smooth.on_longJets ..)),
      by rw [longJets_eq, eq]; exact Class.relPreimage _ (base split _) (Class.relPreimage _ (base (affine _) _) (mem ..).1),
      by rw [eq]; exact Class.relPreimage _ (base split _) (Class.relPreimage _ (base (affine _) _) (mem ..).2),
      by rw [longJets_eq, ← dilate, preimage_comm]; exact r.wide.preimage_scaling unit _⟩)
    (div_nonneg (by linarith) (by simp)) (by rw [← add_div]; gcongr; linarith) (by rw [div_le_iff₀ (by simp)]; linarith)).trans
    (cost T γ v (by linarith) fun g k => ⟨fun z => (good g k).2 (z ▸ zero_mem _), inv k⟩)
  grw [bound l T fun g k => (good g k).1, inf_image] at main
  rw [e₁, e₂, e₃, sum_add_distrib]
  refine (congrArg _ (inf_congr rfl fun g k => ?_)).trans_le (main.trans_eq (by field))
  simp only [Function.comp, inv k, eq]
  rw [emb.map_relPreimage (base split _) (Class.relPreimage _ (base (affine _) _) (mem ..).2), emb.map_relPreimage (base (affine _) _) (mem ..).2,
    (emb_compatibility split).2, (emb_compatibility (affine _)).2, jet]

end RankTwoForms.Integers.Jensen.Far
