import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.WeilGroupAction
import Gln.GaussianModel.SteinbergForms.Crossing.LevelPairs
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.RationalDirections

noncomputable section
namespace SteinbergForms.CM
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology Matrix Legs Legs.Central NumberField
open GaussianFoundations.Ideles (Idele pnorm)
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {T : Finset (Ideles.Place F)} {v : Ideles.Place F}

def torusBound : ℕ := exists_subfield.choose

theorem exists_torus (T : Finset (Ideles.Place F)) : ∃ x : Special, IsGalois ℚ x.K ∧
    ∀ v ∈ T, (pnorm v).Prime → torusBound < pnorm v → Hasse.IsFrobenius (pnorm v) (1 : Gal(x.K/x.K)) := by
  obtain ⟨I, h⟩ := exists_subfield.choose_spec {v ∈ T | (pnorm v).Prime ∧ torusBound < pnorm v} fun _ m => (Finset.mem_filter.1 m).2
  obtain ⟨f⟩ := I.nonempty_algHom D
  let := baseFieldEmbedding₂.toAlgebra
  let i : I.M →ₐ[F] Qbar := IsAlgClosed.lift
  obtain ⟨B, b⟩ := Special.exists_frame I.generates.1 f i.comp_algebraMap
  exact ⟨⟨I.M, I.generates.1, f, i, B, (b · |>.1), (b · |>.2)⟩, inferInstanceAs (IsGalois ℚ I.M), fun v m a b => h v (by simp [*])⟩

@[irreducible] def torus (T : Finset (Ideles.Place F)) : Special := (exists_torus T).choose

instance : IsGalois ℚ (torus T).K := by rw [torus]; exact (exists_torus T).choose_spec.1

theorem isFrobenius_torus {p} (m : v ∈ T) (e : pnorm v = p) : p.Prime → torusBound < p → Hasse.IsFrobenius p (1 : Gal((torus T).K/(torus T).K)) := by
  rw [torus, ← e]; exact (exists_torus T).choose_spec.2 v m

theorem splits_torus {p} [prime : Fact p.Prime] {P : SplitPrime D p} (m : P.place ∈ T) (l : torusBound < p) : (torus T).Splits P := by
  obtain ⟨e, k⟩ := (isFrobenius_torus m (pnorm_place P) prime.1 l).exists_extension P.emb
  have := IsGalois.tower_top_of_isGalois ℚ F (torus T).K
  let g := (Finite.equivFinOfCardEq ((IsGalois.card_aut_eq_finrank F (torus T).K).trans (torus T).finrank_eq)).symm
  exact ⟨fun j => e.comp (g j : (torus T).K →+* _), fun _ _ h => g.injective (AlgEquiv.ext fun a => e.injective congr($h a)),
    fun j => RingHom.ext fun a => (congrArg e ((g j).commutes a)).trans congr($k a)⟩

theorem frob_torus {P : Legs.Prime} {σ} (f : P.IsFrob σ) (m : v ∈ T) (e : pnorm v = P.p) (l : torusBound < P.p) (a) : σ ((torus T).emb a) = (torus T).emb a := by
  have := Fact.mk P.p.2
  have h := isFrobenius_torus m e P.p.2 l
  let := (torus T).emb.toAlgebra
  have k := σ.restrictNormal_commutes (torus T).K
  refine (k a).symm.trans (congrArg _ congr($(h.noInertia (P.under (torus T).emb).asIdeal inferInstance (by simpa using P.mem) _ fun x => ?_) a))
  rw [← sub_sub_sub_cancel_right _ _ (x ^ P.p.1)]
  refine sub_mem ?_ (Ideal.mem_of_dvd _ (Hasse.isIntegral_div_iff.1 (h x x.2)) (by simpa using P.mem))
  rw [Legs.Prime.mem_under, map_sub, map_pow]
  convert f _ using 2; exact RingOfIntegers.ext (k x)

theorem exists_tori [C.Large] (v) {γ} (h : γ ∈ Crossing.weil C) :
    ∃ T, v ∈ T ∧ ∃ u, C.Z.pos u = 0 ∧ u ∈ (C.W.artin (torus T).emb).group ∧ u⁻¹ * γ ∈ (C.W.artin (torus {v}).emb).group := by
  classical
  have away : Tendsto (γ * C.Z.real ·) atTop (remote C.Z) := by simpa [Function.comp_def] using (tendsto_mul_remote γ 1).comp (tendsto_real_remote C.Z)
  obtain ⟨s, t, ⟨e, l⟩, m⟩ := (away.eventually (dense_twisted ((Twist.gal_eq_on (C := C) (torus {v}).emb).and (Twist.eventually_le (torusBound + 1)))
    (((by fun_prop : Continuous (γ⁻¹ * · * γ)).tendsto' 1 1 (by simp)) ((C.W.artin (torus {v}).emb).isOpen_group.mem_nhds (one_mem _))))).exists
  obtain ⟨u, eq⟩ := C.W.surjective t.σ
  replace m : t.u⁻¹ * γ ∈ (C.W.artin (torus {v}).emb).group := (mul_mem_cancel_left (C.real_mem_group _ s)).1 (by simpa [mul_assoc] using m)
  replace e (a) : t.σ ((torus {v}).emb a) = C.W.gal γ ((torus {v}).emb a) := (e a).trans (Eq.symm (by simpa [AlgEquiv.symm_apply_eq] using C.W.mem_group.1 m a))
  refine ⟨{v, t.P.under baseFieldEmbedding₂}, by simp, C.Z.phase u, by simp, C.W.mem_group.2 fun a => ?_, C.W.mem_group.2 fun a => by simp [C.Z.phase_apply, eq, ← e]⟩
  simpa [C.Z.phase_apply, eq] using frob_torus t.isFrob (by simp) (t.isFrob.pnorm_eq (i := baseFieldEmbedding₂) fun a =>
    .trans (by rw [← Heights.emb_algebraMap (torus {v})]; exact e _) (C.W.mem_group.1 h a)) (mod_cast l) a

namespace Special
variable (x : Special) (δ : Dˣ)

abbrev conj : Special :=
  { x with
    incl := (MulSemiringAction.toAlgHom F D (ConjAct.toConjAct δ)).comp x.incl, frame := x.frame * glQ δ⁻¹
    eigen a := by
      change (x.frame.1 0 ᵥ* algebraicMatrixRep δ⁻¹.1) ᵥ* algebraicMatrixRep (δ.1 * x.incl a * δ⁻¹.1) = _ • (x.frame.1 0 ᵥ* algebraicMatrixRep δ⁻¹.1)
      rw [← smul_vecMul, ← x.eigen]; simp [← map_mul, ← mul_assoc]
    isDiag a := by
      convert x.isDiag a using 1
      change _ * algebraicMatrixRep (δ.1 * x.incl a * δ⁻¹.1) * _ = _
      rw [map_mul, map_mul, show algebraicMatrixRep δ.1 = (glQ δ).1 from rfl, show algebraicMatrixRep δ⁻¹.1 = (glQ δ)⁻¹.1 from rfl]
      simp only [map_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left] }

theorem idele_conj (u) : (x.conj δ).idele u * Alg.unitOf FullAdeleRing δ = Alg.unitOf FullAdeleRing δ * x.idele u := by
  refine eq_mul_inv_iff_mul_eq.1 (Units.ext (Maass.Legs.ReciprocityClassField.ClassField.ext_both (f := adele (x.conj δ).incl.toRingHom)
    (g := fun r => (Alg.unitOf FullAdeleRing δ).1 * adele x.incl.toRingHom r * (Alg.unitOf FullAdeleRing δ)⁻¹.1) (fun a b => ?_) (by fun_prop) (by fun_prop) u.1))
  simp [adele_both, ofBoth, ConjAct.units_smul_def, mul_add, add_mul, mul_sub, sub_mul, ← map_inv]

theorem far_conj (u g) {w} (p : 0 < w) (t) : (family O.W ∅ ((x.conj δ).idele u * (Alg.unitOf FullAdeleRing δ * g)) (x.conj δ).frame 1 t w).Equiv
    (family O.W ∅ (x.idele u * g) x.frame 1 t w) := by rw [← mul_assoc, idele_conj, mul_assoc]; exact family_unitOf _ p ..

theorem cmValue_conj (p g t) : C.cmValue (x.conj δ) p (Alg.unitOf FullAdeleRing δ * g, t) = C.cmValue x p (g, t) :=
  congrArg (Classical.epsilon <| Tends (C.along x.emb) Prod.fst ·) (funext fun _ => Theta.Pattern.value_congr _ fun _ p => x.far_conj δ _ _ p _)

theorem tendsto_conj : Tendsto (Alg.unitOf FullAdeleRing δ * ·) (C.genericAt x) (C.genericAt (x.conj δ)) := tendsto_iInf.2 fun T => tendsto_comap_iff.2 <|
  (tendsto_comap.mono_left (iInf_le _ T)).congr fun g => congrArg (liminf · (C.along x.emb)) <| funext fun y => by
    simp only [Theta.Test.countAt, Theta.Test.config, far, mul_assoc]
    exact (Theta.Config.Equiv.tensor (fun b => x.far_conj δ y.2 _ (T.degree_pos b) _) _ _).symm

end Special

abbrev quad := algebraMap (IntermediateField.adjoin ℚ {imag}) F

variable (C) in
def conjugations : Subgroup (C.Z × (Full D)ˣ) where
  carrier := {s | C.Z.pos s.1 = 0 ∧ s ∈ (Crossing.weil C).prod units ∧
    ∃ v, (s.1, QuotientGroup.mk v) ∈ (C.W.artin (baseFieldEmbedding₂.comp quad)).rel ∧ cent quad v = s.2}
  one_mem' := ⟨by simp, one_mem _, 1, one_mem _, map_one _⟩
  mul_mem' := fun ⟨a, b, u, c, d⟩ ⟨e, f, v, g, h⟩ => ⟨by simp [a, e], mul_mem b f, u * v, mul_mem c g, by simp [d, h]⟩
  inv_mem' := fun ⟨a, b, u, c, d⟩ => ⟨by simpa, inv_mem b, u⁻¹, inv_mem c, by simp [d]⟩

variable {s : C.Z × (Full D)ˣ}

theorem conjugations.central (h : s ∈ conjugations C) : ∃ z, central z = s.2 := let ⟨_, _, e⟩ := h.2.2; ⟨_, (subfieldIdeleHom_eq_central ..).symm.trans e⟩

theorem exists_conjugation {γ} (mem : γ ∈ Crossing.weil C) (zero : C.Z.pos γ = 0) : ∃ h, (γ, h) ∈ conjugations C := by
  obtain ⟨c, rel⟩ := (SteinbergRankThree.Artin.mem_group (C.W.artin (baseFieldEmbedding₂.comp quad))).1 (C.W.mem_group.2 fun _ => C.W.mem_group.1 mem _)
  obtain ⟨v, rfl, one⟩ := exists_units (fun w : Option primesOverEll => Maass.Legs.ReciprocityClassField.ClassField.below quad (w.elim (lam 0) (·.1))) c
  exact ⟨_, zero, ⟨mem, fun w m => by simp [subfieldIdeleHom_eq_central, (Maass.Legs.ReciprocityClassField.ClassField.norm_ev_adeleMap_eq_one_iff _ (v := w)).2 (one (some ⟨w, m⟩))]⟩, v, rel, rfl⟩

variable [C.Large]

theorem act_far {K : Type} [Field K] [NumberField K] {f : K →+* F} (q : IsQuad f) {x : Special} {γ} {v : Idele K} (zero : C.Z.pos γ = 0) (mem : γ ∈ (C.W.artin x.emb).group)
    (rel : (γ, (v : Ideles.Class K)) ∈ (C.W.artin (baseFieldEmbedding₂.comp f)).rel) (p : NeutralPattern O) {g} {l : Label} (big : 1 ≤ modulus (g * l.1)) :
    p.val (far O.W ((cent f v)⁻¹ * g) x.frame l) = C.N.act γ (p.val (far O.W g x.frame l)) := by
  let j := (C.N.act γ).after C.N.field.incl fun _ _ => C.N.field.incl_mem
  obtain ⟨i, e⟩ := C.N.field.incl.exists_lift (constants O.L).incl fun _ _ X => C.N.field.range_incl.ge (C.N.act.constants_le ((constants O.L).incl_mem X))
  have a : C.N.field.incl.comp i = (constants O.L).incl := SitedFieldEmbedding.ext fun _ _ => e
  have b : j.comp i = (constants O.L).incl := SitedFieldEmbedding.ext fun _ _ X => (congrArg (C.N.act γ ·) (e X)).trans (C.N.act.const _ ((constants O.L).incl_mem X))
  have same : Theta.HaveSameType C.N.field.incl j (fun _ : Unit => far O.W g x.frame l) fun _ => far O.W ((cent f v)⁻¹ * g) x.frame l := fun T => by
    obtain ⟨N, label, degree, pos, k, factor, site, order, mark⟩ := T
    have m (a) := C.N.field.incl_mem (mark a)
    have x := fun γ v g Y a b c => q.count_conj (C := C) ⟨N, fun _ => l, degree, pos, k, factor, site, order, fun _ => ⊥⟩ x (γ := γ) (v := v) (g := g) (Y := Y) a b c
    simp only [Theta.Test.count, Theta.Test.config] at x ⊢
    refine (x _ _ _ _ zero mem rel (fun _ => big) m).antisymm' ?_
    have := x γ⁻¹ v⁻¹ ((cent f v)⁻¹ * g) _ (by simpa) (inv_mem mem) (inv_mem rel)
      (fun _ => by simpa [q.modulus_centralElement, ((C.W.artin (baseFieldEmbedding₂.comp f)).pos_eq rel).symm.trans zero] using big) fun a => C.N.act.mem γ (m a)
    simpa [m] using this
  have : IsRich C.N.field.lin := (Integers.rich C.N.act.constants_le).isRich_lin
  obtain ⟨d, κ, reg⟩ := exists_regular_point O.W (s := ∅) (g := g * l.1) (B := x.frame) (.inl rfl) (by simp)
  have := (same.sameType (fun _ : Unit => p.map i) id fun _ => ⟨d, κ, reg _ 1 l.2⟩).eq_of_mem ()
  simp only [Theta.Pattern.map_map, a, b] at this
  obtain ⟨X, k⟩ := C.N.field.exists_incl (X := p.val (far O.W g x.frame l)) (C.act_val p (.inl rfl) (by simp) _ _).1
  simp only [NeutralPattern.val] at k ⊢
  rw [← k] at this ⊢
  exact (this (SitedFieldEmbedding.range_self _ X)).trans (SitedFieldEmbedding.transfer_apply ..)

theorem conjugations.act_cmValue (h : s ∈ conjugations C) {x : Special} (mem : s.1 ∈ (C.W.artin x.emb).group) (p g t) :
    (legs C.N).act (s.1, s.1) (C.cmValue x p (g, t)) = C.cmValue x p (s.2⁻¹ * g, t) := by
  obtain ⟨zero, -, v, rel, e⟩ := h
  obtain ⟨c, r⟩ := (SteinbergRankThree.Artin.mem_group _).1 mem
  have move : Tendsto (fun y => (s.1⁻¹ * y.1 * s.1, y.2)) (C.along x.emb) (C.along x.emb) := .inf
    (tendsto_comap_iff.2 ((tendsto_mul_remote s.1⁻¹ s.1).comp tendsto_comap)) (tendsto_principal_principal.2 fun y m => by simpa using mul_mem (mul_mem (inv_mem r) m) r)
  refine Tends.unique ((C.along_le _).comp move) (((C.tends_cmValue x p (g, t)).act (s.1, s.1) (.of_forall fun _ => (C.act_val p (.inl rfl) (by simp) _ _).1)).congr_dist
    (tendsto_const_nhds.congr' ((C.along_ratio x g).mono fun y l => (dist_eq_zero.2 ?_).symm))) ((C.tends_cmValue x p _).comp move)
  refine .trans ?_ (act_far isQuad zero mem rel p (l := (g, t)) l)
  rw [← e, ← map_inv, subfieldIdeleHom_mul_comm _ _ (x.idele _)]; simp only [Function.comp, far, mul_assoc]

variable {E : Lin} [Tensor E] [Complete E] (𝔰 : Scope C E)

theorem conjugations.factor (h : s ∈ conjugations C) (v) : ∃ T, v ∈ T ∧ ∃ a ∈ conjugations C, ∃ b ∈ conjugations C,
    a.1 ∈ (C.W.artin (torus T).emb).group ∧ b.1 ∈ (C.W.artin (torus {v}).emb).group ∧ a * b = s :=
  let ⟨T, m, _, z, a, b⟩ := exists_tori v h.2.1.1
  let ⟨_, k⟩ := exists_conjugation (C.W.mem_group.2 (fixes_base a)) z
  ⟨T, m, _, k, _, mul_mem (inv_mem k) h, a, b, mul_inv_cancel_left ..⟩

theorem conjugations.mem_sym (h : s ∈ conjugations C) : ((s.1, s.1), s.2) ∈ 𝔰.Sym := by
  have key {x : Special} {s} (h : s ∈ conjugations C) (mem : s.1 ∈ (C.W.artin x.emb).group) : ((s.1, s.1), s.2) ∈ 𝔰.Sym := by
    obtain ⟨zero, u, v, rel, e⟩ := h
    refine 𝔰.mem_of_sameType u.2 (by simp [← e, isQuad.modulus_centralElement, ((C.W.artin _).pos_eq rel).symm.trans zero]) ?_
    simpa only [TrueCover.Triple.label, zero, add_zero, e] using (isQuad.sameType x zero mem rel).comp fun q : 𝔰.Coord => (q.1.1, q.2.1.1, q.2.2)
  obtain ⟨_, -, _, a, _, b, c, d, rfl⟩ := conjugations.factor h (lam 0)
  exact mul_mem (key a c) (key b d)

end SteinbergForms.CM
