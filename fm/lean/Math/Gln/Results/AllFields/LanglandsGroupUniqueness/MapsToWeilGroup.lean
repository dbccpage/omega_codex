import Gln.Results.AllFields.LanglandsGroupUniqueness.FrobeniusClassesCriterion
import Gln.Results.AllFields.LanglandsGroupUniqueness.CentralLines

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Function Complex
open GeneralLinearForms.Unique (Cpt IsUnitaryRepCharacter tr incl proj componentMapKernel isCh_tr_rep isClosed_continuousHomKer)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)
open Multiplicative (ofAdd)

namespace SectionsAndComplements.Close.Gr.Two.Tied
open AutomorphicRepresentationsGL WeilDeligneTheory LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open Lift (U)
open Transfer (Grp)
open WeilForm (Weil IsTied logNorm inputs)

variable {𝒲 : Candidate} {D₀ D : Datum} {k : Fld} [NumberField k]

theorem isNorm (W : 𝒲.IsWeil) {w : Grp D k →* Weil 𝒲 k} (t : IsTied D w) : IsNorm 1 fun z => exp (1 * logNorm (w z)) := by
  obtain ⟨-, c, ad, fin, -⟩ := WeilForm.s_norm inputs 𝒲 W k
  refine ⟨WeilForm.cont_exp 1 (c.comp t.cont), fun z z' => by simp only [map_mul, ad, ofReal_add, mul_add, exp_add], fun p x a z g m e => ?_⟩
  obtain ⟨ι, i, q⟩ := t.fin p x
  exact (congrArg (fun b : Weil 𝒲 k => exp (1 * logNorm b)) (q ⟨g, m⟩ a z e)).trans (fin _ (WeilAux.prime_max D p x).1 ι i ⟨g, m⟩ 1)

theorem norm_frobenius (l : D.IsLanglands) {ν : Grp D k → ℂ} (n : IsNorm 1 ν) {v z} (f : Joint.IsFrobenius v z) : ν z = ((AutomorphicTensorProduct.satI {normPower k 1} v).map (· ^ 1)).sum :=
  have B := Pairs.base l
  have ⟨p, x, σ, c, wl, e⟩ := f
  (n.2.2 p x c z σ ((((B.bridge k).2 D).2 p x (B.weil.max p x).1 _ σ _).1 wl).2.1 e).trans ((Transfer.Global.sat_power B 1 v).2 p x σ 1 wl).symm

theorem comm (W : 𝒲.IsWeil) {a b : Weil 𝒲 k} (g : 𝒲.gal a = 1) (g' : 𝒲.gal b = 1) : a * b = b * a := by
  have one {a b : Weil 𝒲 k} (g : 𝒲.gal a = 1) (g' : 𝒲.gal b = 1) : 𝒲.gal (a * b : Weil 𝒲 k) = 1 := by rw [Subgroup.coe_mul, map_mul, g, g', mul_one]
  refine WeilForm.Same.eq W _ _ ⟨(one g g').trans (one g' g).symm, fun K _ _ _ => ?_⟩ (one g g')
  have m : (a : 𝒲.W) ∈ 𝒲.sub (inc K) := WeilForm.Same.mem_sub (g ▸ one_mem _)
  have m' : (b : 𝒲.W) ∈ 𝒲.sub (inc K) := WeilForm.Same.mem_sub (g' ▸ one_mem _)
  exact ((W.abelian K _).mul _ m _ m').trans ((mul_comm _ _).trans ((W.abelian K _).mul _ m' _ m).symm)

theorem normal_map {Z : Type} [Group Z] {A : Cpt} {u : Z →* A} (du : DenseRange u) {M : Subgroup Z} (n : M.Normal) (cl : IsClosed (M.map u : Set A)) : (M.map u).Normal :=
  ⟨fun _ ⟨z, m, e⟩ b => du.induction_on b (cl.preimage ((continuous_id.mul continuous_const).mul continuous_inv)) fun y =>
    ⟨y * z * y⁻¹, n.conj_mem z m y, by rw [map_mul, map_mul, map_inv, e]⟩⟩

theorem core (Q : St_quotient) (W : 𝒲.IsWeil) (l : D.IsLanglands) (ℓ : Grp D k →ₜ* Multiplicative ℝ) {ν : Grp D k → ℂ} (n : IsNorm 1 ν) (eν : ∀ z, (ℓ z).toAdd = Real.log ‖ν z‖) :
    ∃ w : Grp D k →* Weil 𝒲 k, IsTied D w ∧ (IsCompact (componentMapKernel ℓ : Set (Grp D k)) → ∀ c : Multiplicative ℝ →ₜ* Grp D k, (∀ t, ℓ (c t) = t) → Surjective w) := by
  obtain ⟨D₀, G, p, q, w₀, l₀, sp, ab, pq, sq, sw, t₀⟩ := world W k
  obtain ⟨Γ, β, gen, inj, P⟩ := exists_pairs k
  obtain ⟨-, cN, ad, -⟩ := WeilForm.s_norm inputs 𝒲 W k
  have := gen.td
  let L : Weil 𝒲 k →ₜ* Multiplicative ℝ := ⟨.mk' (fun a => ofAdd (logNorm a)) ad, continuous_ofAdd.comp cN⟩
  let w₁ : Grp D₀ k →ₜ* Weil 𝒲 k := ⟨w₀, t₀.cont⟩
  obtain ⟨one, ζ, Lζ, cen, dec⟩ := line (w₁.comp q) (sw.comp sq) L ((WeilForm.Pieces.central inputs (WeilForm.s_norm inputs) W).elim fun z h => ⟨z 1, fun e => one_ne_zero ((h.2.2 1).2.1.symm.trans e)⟩)
  let π : G →ₜ* componentMapKernel L := ⟨.codRestrict (w₁.comp (q.comp (.inr _ _))).toMonoidHom _ one, (w₁.comp (q.comp (.inr _ _))).continuous.subtype_mk _⟩
  have dec (z) : w₀ z = ζ (L (w₀ z)) * π (p z) := by
    obtain ⟨x, rfl⟩ := sq z
    rw [pq]
    exact dec x
  have sπ : Surjective π := fun a => (sw a).elim fun z e => ⟨p z, Subtype.ext (by rw [← e, dec z, e, show L a = 1 from a.2, map_one, one_mul])⟩
  have : CompactSpace (componentMapKernel L) := sπ.compactSpace π.continuous
  have : SecondCountableTopology (componentMapKernel L) := Topology.IsOpenQuotientMap.secondCountableTopology ⟨sπ, π.continuous, π.toMonoidHom.isOpenMap_of_sigmaCompact sπ π.continuous⟩
  let A : Cpt := ⟨componentMapKernel L⟩
  let δ : Weil 𝒲 k →ₜ* Γ := β.comp ⟨WeilForm.toGal 𝒲 k, (𝒲.gal.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have δζ (t) : δ (ζ t) = 1 := (TotallyDisconnectedSpace.eq_of_continuous _ ((δ.comp ζ).continuous.comp continuous_ofAdd) t.toAdd 0).trans (map_one (δ.comp ζ))
  have g0 {g} (m : g ∈ Subgroup.connectedComponentOfOne G) : 𝒲.gal (π g).1 = 1 := by
    let ε : G →ₜ* Γ := δ.comp ((GeneralLinearForms.Unique.incl _).comp π)
    have : ε g ∈ ({ε 1} : Set Γ) := ε.continuous.image_connectedComponent_eq_singleton 1 ▸ Set.mem_image_of_mem _ m
    exact congrArg Subtype.val (inj (this.trans ((map_one ε).trans (map_one β).symm)))
  obtain ⟨u, du, gu, tw⟩ := Q _ Γ G A (system β D₀) (system β D) p π (δ.comp (incl _)) gen (P _ _ l₀ l) sp ab sπ
    (fun g m => Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a x b y => (map_commutatorElement π a b).trans
      (commutatorElement_eq_one_iff_mul_comm.2 (Subtype.ext (comm W (g0 x) (g0 y))))) (isClosed_continuousHomKer π) m.1.2) fun z => by
    refine Eq.trans ?_ (show δ (w₀ z) = β ⟨D₀.gal z, z.2⟩ from congrArg β (Subtype.ext (t₀.gal z)))
    rw [dec z, map_mul, δζ, one_mul]
    rfl
  have tw {d} (r : A →ₜ* U d) : ∀ᶠ v in cofinite, ∀ z₀ z, Joint.IsFrobenius v z₀ → Joint.IsFrobenius v z → tr r (π (p z₀)) = tr r (u z) :=
    (tw d r).mono fun v e z₀ z f₀ f => (trace_eig _).trans ((congrArg Multiset.sum (e z₀ z f₀ f)).trans (trace_eig _).symm)
  have same {v z₀ z} (f₀ : Joint.IsFrobenius v z₀) (f : Joint.IsFrobenius v z) : L (w₀ z₀) = ℓ z := Multiplicative.toAdd.injective (by
    rw [eν, norm_frobenius l n f, ← norm_frobenius l₀ (isNorm W t₀) f₀, one_mul, norm_exp_ofReal, Real.log_exp]
    rfl)
  let w : Grp D k →* Weil 𝒲 k := .mk' (fun z => ζ (ℓ z) * (u z).1) fun a b => by
    rw [map_mul, map_mul, map_mul, Subgroup.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (ζ (ℓ b)), cen (ℓ b), mul_assoc]
  refine ⟨w, isTied_of_frobenius_traces_eq W l₀ l t₀ ((ζ.comp ℓ).continuous.mul (continuous_subtype_val.comp u.continuous)) (fun z => ?_) fun f h => ?_, fun cpt c hc a => ?_⟩
  · refine congrArg Subtype.val (inj (Eq.trans (show δ (ζ (ℓ z) * (u z).1) = _ from ?_) (gu z)))
    rw [map_mul, δζ, one_mul]
    rfl
  · obtain ⟨κ, _, m, σ, e⟩ := central_sum h
    refine (eventually_all.2 fun i => tw ((σ i).comp (incl _))).mono fun v r z₀ z f₀ f => ?_
    obtain ⟨c, e⟩ := e _ (cen (ℓ z))
    rw [dec z₀, same f₀ f]
    exact (e _).trans ((Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (r i z₀ z f₀ f)).trans (e _).symm)
  let N : Subgroup A := (componentMapKernel ℓ).map u.toMonoidHom
  have cl : IsClosed (N : Set A) := (cpt.image u.continuous).isClosed
  have : N.Normal := normal_map du inferInstance cl
  have all (g) : π g ∈ N := (QuotientGroup.eq_one_iff _).1 (faithful (Γ := A.quot N cl) _ fun d r => ?_)
  · obtain ⟨g, e⟩ := sπ ⟨(w (c (L a)))⁻¹ * a, by
      show L ((ζ (ℓ (c (L a))) * (u (c (L a))).1)⁻¹ * a) = 1
      rw [map_mul, map_inv, map_mul, Lζ, hc, show L (u _).1 = 1 from (u _).2, mul_one, inv_mul_cancel]⟩
    obtain ⟨z, m, e'⟩ := all g
    refine ⟨c (L a) * z, (map_mul ..).trans (eq_inv_mul_iff_mul_eq.1 (Eq.trans ?_ (congrArg Subtype.val (e'.trans e))))⟩
    show ζ (ℓ z) * _ = _
    rw [show ℓ z = 1 from m, map_one, one_mul]
    rfl
  let R : A →ₜ* U d := r.comp (proj N)
  have key := char_eq l₀ (isCh_tr_rep (R.comp (π.comp p))) (isCh_tr_rep (R.comp (u.comp (c.comp (L.comp w₁))))) ((tw R).mono fun v e z₀ f₀ => by
    obtain ⟨z, f⟩ := (P _ _ l l).left.ex v
    refine (e z₀ z f₀ f).trans (congrArg (fun b => (r b).1.trace) (QuotientGroup.eq.2 ⟨z⁻¹ * c (L (w₀ z₀)), ?_, by rw [map_mul, map_inv]; rfl⟩))
    show ℓ _ = 1
    rw [map_mul, map_inv, hc, same f₀ f, inv_mul_cancel]) (q (1, g))
  refine (GeneralLinearForms.Unique.mem_ker_iff_trace_eq_dim R (π g)).2 ((congrArg (fun b => tr R (π b)) (pq (1, g))).symm.trans (key.trans ?_))
  exact (congrArg (tr (R.comp (u.comp c))) (one g)).trans (GeneralLinearForms.Unique.tr_one _)

theorem compact (l : D.IsLanglands) (h : GeneralLinearForms.Langlands.Compact D) : ∃ (ℓ : Grp D k →ₜ* Multiplicative ℝ) (c : Multiplicative ℝ →ₜ* Grp D k),
    IsNorm 1 (fun z => exp (1 * (ℓ z).toAdd)) ∧ IsCompact (componentMapKernel ℓ : Set (Grp D k)) ∧ ∀ t, ℓ (c t) = t := by
  obtain ⟨G, _, _, _, _, _, _, f, hw, -⟩ := h
  have B := Pairs.base l
  let pos : D.Z →ₜ* Multiplicative ℝ := (ContinuousMonoidHom.fst _ G).comp ⟨f.toMulEquiv.toMonoidHom, f.continuous⟩
  let c : Multiplicative ℝ →ₜ* D.Z := .comp ⟨f.symm.toMulEquiv.toMonoidHom, f.symm.continuous⟩ (.inl _ G)
  have op : IsOpen ((Gal k).comap D.gal : Set D.Z) := k.fixingSubgroup_isOpen.preimage B.weil.galCont
  have cl := Subgroup.isClosed_of_isOpen _ op
  have mem (t : ℝ) : c (ofAdd t) ∈ (Gal k).comap D.gal := Set.eq_univ_iff_forall.1 ((IsClopen.preimage ⟨cl, op⟩ (c.continuous.comp continuous_ofAdd)).eq_univ
    ⟨0, Set.mem_preimage.2 (Set.mem_of_eq_of_mem (y := 1) (map_one c) (one_mem ((Gal k).comap D.gal)))⟩) t
  refine ⟨pos.comp (incl _), ⟨c.toMonoidHom.codRestrict _ mem, c.continuous.subtype_mk _⟩, ⟨WeilForm.cont_exp 1 (continuous_toAdd.comp (pos.comp (incl _)).continuous),
    fun z z' => by simp only [map_mul, toAdd_mul, ofReal_add, mul_add, exp_add], fun p x a z σ m e => ?_⟩, ?_, fun t => congrArg Prod.fst (f.apply_symm_apply _)⟩
  · have w := Transfer.Global.weilAt B m
    obtain ⟨j, hj⟩ := WeilAux.absNorm_eq _ p.2 ((w.1 _).2 (by rw [map_natCast]; exact (B.weil.max p x).2))
    have q : GaloisComparison.qq k (D.prime p x) = (p : ℕ) ^ j := (weil.phi (PolarisedDeformation.pt k _ (B.weil.max p x).1)).2.2.2.trans hj
    have d : Deg (D.prime p x) ((p : ℕ) ^ j) σ _ := hj ▸ w.2.2
    have v : (pos z).toAdd = _ := (by rw [e, Datum.loc, map_mul pos, map_mul pos, map_inv pos, inv_mul_cancel_comm]; rfl : (pos z).toAdd = _).trans
      (hw p _ _ a (WeilAux.deg_conj _ (WeilAux.deg_of_pow d)))
    show exp (1 * (pos z).toAdd) = _
    rw [v, nrm, q, cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ p.2.ne_zero)), ← natCast_log, Nat.cast_pow, Real.log_pow]
    congr 1
    push_cast
    ring
  · convert cl.isClosedEmbedding_subtypeVal.isCompact_preimage (f.toHomeomorph.isCompact_preimage.2 ((isCompact_singleton (x := 1)).prod isCompact_univ)) using 1
    exact Set.ext fun z => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

theorem maps (Q : St_quotient) : St_maps := fun D l 𝒲 W k _ => by
  refine ⟨⟨fun ⟨w, t⟩ => ⟨_, isNorm W t⟩, fun ⟨ν, n⟩ => ?_⟩, fun h => ?_⟩
  · have B := Pairs.base l
    have ne (z) : ‖ν z‖ ≠ 0 := norm_ne_zero_iff.2 (left_ne_zero_of_mul (b := ν z⁻¹) (by
      obtain ⟨⟨ι, i⟩, e⟩ := ((WeilForm.result.1.2 𝒲 W).2 k).2.2.2.1 _ (B.weil.max ⟨2, Nat.prime_two⟩ 1).1
      rw [← n.2.1, mul_inv_cancel, n.2.2 _ 1 1 1 1 (one_mem _) (B.weil.one ⟨2, Nat.prime_two⟩ 1).symm]
      exact (e ι i 1 1).symm.trans_ne (exp_ne_zero _)))
    exact (core Q W l ⟨.mk' (fun z => ofAdd (Real.log ‖ν z‖)) fun a b => by rw [n.2.1, norm_mul, Real.log_mul (ne a) (ne b), ofAdd_add],
      continuous_ofAdd.comp (n.1.norm.log ne)⟩ n fun _ => rfl).imp fun _ => And.left
  · obtain ⟨ℓ, c, n, cpt, e⟩ := compact (k := k) l h
    exact (core Q W l ℓ n fun z => by rw [one_mul, norm_exp_ofReal, Real.log_exp]).imp fun _ => And.imp_right fun s => s cpt c e

theorem _root_.SectionsAndComplements.Close.Gr.Two.s_maps (Q : St_quotient) (_ : FrobeniusClassesCriterion) : St_maps := maps Q

end SectionsAndComplements.Close.Gr.Two.Tied
