import Gln.GaussianModel.SteinbergRankThree.Line.Theta.Rationality
import Gln.GaussianModel.SteinbergRankThree.Line.Theta.ClassField
import Gln.GaussianModel.SteinbergRankThree.Line.Rationality.Descent
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Statement

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Legs Maass.Descent Filter Topology
open GaussianFoundations.Integers (Cover)
open GaussianFoundations.Ideles (pnorm primeClass)

variable {τ σ : Scale} {F E : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
  {L L' k : Lin} [World L] [World L'] [Tensor k] [Complete k] [IsRich k] {𝒱 : Ultrafilter ℕ} {Q : Embedding 𝔩 E} {𝓦 : Wide τ F L'} {hat : Point (FieldUltrapower 𝒱 L') k}
  {const : PartialFieldEmb (Integers.constants L') k} {C : Curve k (Shift 𝔩) (Away 𝔩)} {𝒜 : Adic σ E k} {r : σ → ℤ} {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z}
  {A : Artin Z F} {z : Z} {t : (Away 𝔩)ˣ}

variable (𝔩 A) in
def acts : Subgroup (Z × (Away 𝔩)ˣ) where
  carrier := {p | ∃ x : Ideles.Idele F, (p.1, (x : Cl F)⁻¹) ∈ A.rel ∧ ‖Ideles.ev 𝔩 x.1‖ = 1 ∧ toGL 𝔩 x = p.2}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨x, a, b, c⟩ ⟨y, a', b', c'⟩ => ⟨x * y, by simpa only [QuotientGroup.mk_mul, mul_inv, Prod.mk_mul_mk, Prod.fst_mul] using mul_mem a a', by simp [*]⟩
  inv_mem' := fun ⟨x, a, b, c⟩ => ⟨x⁻¹, inv_mem a, by simp [*]⟩

theorem mem_acts (h : A.ActsAs z t) : (z, t⁻¹) ∈ acts 𝔩 A :=
  let ⟨x, a, b, c⟩ := h; ⟨x⁻¹, a, by simpa, by rw [map_inv, show toGL 𝔩 x = t from Units.ext c]⟩

variable (A) in
theorem exists_acts (t) : ∃ z, (z, t) ∈ acts 𝔩 A := (A.surjective _).imp fun _ h => ⟨idele t, h, by simp⟩

theorem exp_acts (h : (z, t) ∈ acts 𝔩 A) : Z.exp z = modulus t := by
  obtain ⟨x, a, b, rfl⟩ := h
  simp [Flow.exp, A.pos_eq a, Ideles.pos_mk, inorm_eq (v := 𝔩), b, Real.exp_log (modulus_pos _)]

theorem hasSections_congr {B B' : Away 𝔩 → k.Sub Unit} {a b m} (h : HasSections C .univ B a b m) (e : ∀ᶠ v in cocompact _, B v = B' v) :
    HasSections C .univ B' a b m := by
  replace e : B =ᶠ[farIn (Shift 𝔩) .univ] B' := mem_inf_of_left (far_plane (v := 𝔩) ▸ e)
  refine ⟨e.rw (fun _ Y => rk Y = a) h.rk_eq, h.on.imp fun R => .imp_right (e.rw fun _ Y => On R Y), h.sections.mono fun w h η p => ?_⟩
  obtain ⟨T, t, w, o, S, l, r, f⟩ := h η p
  exact ⟨T, t, w, e.rw (fun _ Y => On _ Y) o, S, l, r, fun ε q α i => e.rw (fun _ Y => exc S (_ ⊔ Y) ≤ _) (f ε q α i)⟩

theorem Setting.law [Boxes] (S : Setting 𝓦 hat const C) (line : IsLine Q 𝒜 r C) (full : C.IsFull) {𝔽 : SmallField N} {emb : PartialFieldEmb 𝔽.field k}
    (h : ∀ v ∈ S.B, ∃ X, 𝔽.field X ∧ ∀ z c, (z, c) ∈ A.rel → emb (N.act z X) = S.Θ v c⁻¹ (Z.exp z)) : LawOver C 𝔽 emb A := by
  let K := part (acts 𝔩 A) 𝔽
  replace h (v) (b : v ∈ S.B) : ∃ X, ∀ z t, (z, t) ∈ acts 𝔩 A → emb (N.act z (K.incl X)) = S.Θ v (idele t) (modulus t) := by
    obtain ⟨X, m, h⟩ := h v b
    replace h (z t) (i : (z, t) ∈ acts 𝔩 A) : emb (N.act z X) = S.Θ v (idele t) (modulus t) := by
      rw [← exp_acts i]
      obtain ⟨x, a, u, rfl⟩ := i
      rw [h _ _ a, inv_inv, ← S.Θ_unit b (Z.exp_pos z) (x := Ideles.fin 𝔩 x) u (idele (toGL 𝔩 x)), ← QuotientGroup.mk_mul, idele_mul_atFin]
    refine ⟨K.toLin X, by rwa [show K.incl (K.toLin X) = X from K.incl_retract ⟨m, mem_idelic.2 ⟨𝔽.le m, fun g r =>
      (emb.eq_iff (𝔽.act_mem g m) m).1 (by rw [h g 1 r, ← h 1 1 (one_mem _), N.act.one_apply (𝔽.le m)])⟩⟩]⟩
  choose! X h using h
  choose lift mem using exists_acts (𝔩 := 𝔩) A
  have field {ι : Type} [Finite ι] (X : K.lin.Sub ι) := 𝔽.le (K.incl_mem X).1
  obtain ⟨f, ell⟩ : ∃ f : (Away 𝔩)ˣ, (idele f : Cl F) = (primeClass 𝔩)⁻¹ :=
    ⟨_, (class_principal (.mk0 (Ideles.uniformiser 𝔩 : F) fun z => by simpa [z] using (valuation_uniformiser 𝔩).symm)).trans
      (congrArg (fun x => (Ideles.atFin 𝔩 x : Cl F)⁻¹) (Units.ext (Ideles.fin_diag _)))⟩
  let co : Coordinates C (emb.restrict (show K ≤ _ from inf_le_left)).toSitedFieldEmbedding :=
    { act t := act 𝔽 (mem t)
      act_one := SitedFieldEmbedding.ext fun _ _ X => K.incl.eq_iff.1 <| (incl_act ..).trans <| (act_congr (K.incl_mem X).2 (mem 1) (one_mem _)).trans (N.act.one_apply (field X))
      act_mul t t' := SitedFieldEmbedding.ext fun _ _ X => K.incl.eq_iff.1 <| by
        rw [SitedFieldEmbedding.comp_apply, incl_act, incl_act, incl_act, N.act.apply_apply _ _ (field X)]
        exact act_congr (K.incl_mem X).2 (mem _) (mul_comm t' t ▸ mul_mem (mem t') (mem t))
      frob := f
      A := X
      rank := 1 / 2
      bound := height 𝔩 S.real
      sections t := by
        obtain ⟨O, θ⟩ := S.exists_isTheta t
        have p := modulus_pos t
        refine ⟨modulusOf (θ 0 1 one_pos).nhds p, fun n => ?_⟩
        have q := zpow_pos (Ideles.pnorm_pos 𝔩) n
        have s := (θ (-n) _ (mul_pos q p)).hasSections (S.marking.pull _).pos (lt_min p (mul_pos q p)) (min_le_right ..)
        rw [show _ * modulus t * (height 𝔩 S.real / _) = height 𝔩 S.real * (pnorm 𝔩 : ℝ) ^ n by field_simp] at s
        refine ⟨_, fun z => ?_, hasSections_congr s (Eventually.mono (θ 0 1 one_pos).far fun v b => ?_)⟩
        · congr 1; exact min_eq_left (le_mul_of_one_le_left p.le (one_le_zpow₀ (Ideles.one_lt_pnorm' 𝔩).le z))
        have : modulus f = pnorm 𝔩 := by rw [← inorm_idele, Ideles.inorm_eq_exp, ell]; simp [Real.exp_log (Ideles.pnorm_pos 𝔩)]
        rw [PartialFieldEmb.toFEmb_apply, PartialFieldEmb.restrict_apply, incl_act, h _ b _ _ (mem _)]
        simp [ell, this, mul_comm]
      no_limit Y t := S.exists_isTheta_one.elim fun _ θ => (θ 0).no_limit S.marking S.lt Y <| t.congr' <| mem_of_superset S.far fun v b => by
        simpa [N.act.one_apply (field _)] using h v b 1 1 (one_mem _) }
  intro w p R cR
  obtain ⟨U, e, d, h⟩ := co.exists_frame line full p cR
  refine ⟨U.map K.incl, e, d, fun _ => (K.incl_mem _).1, fun z t a => ?_⟩
  obtain ⟨T, m, w, s, k⟩ := h t⁻¹
  refine ⟨T, m, w, s, fun B => ?_⟩
  rw [exp_acts (mem_acts a), k]
  exact congrArg (emb ·) ((incl_act 𝔽 (mem t⁻¹) (U.K B)).trans (act_congr (K.incl_mem _).2 (mem _) (mem_acts a)))

end SteinbergRankThree.Line.Theta
