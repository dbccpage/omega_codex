import Gln.GaussianModel.MaassForms.TwoLegs.Theta.Rationality

noncomputable section
namespace Maass.Legs
open GaussianFoundations GaussianFoundations.Galois Filter Topology Line Adelic Descent
open GaussianFoundations.Integers (Cover constants)

variable {ℓ : ℕ} [Fact ℓ.Prime] {τ σ : Scale} {F E : Type} [Field F] [NumberField F] [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E]
  {L k : Lin} [World L] [Tensor k] [Complete k] [IsRich k] {𝒱 : Ultrafilter ℕ} {Q : Quadratic ℓ E} {𝓦 : Wide τ F L} {hat : Point (FieldUltrapower 𝒱 L) k}
  {emb : SitedFieldEmbedding L k} {C : Curve k (Shift ℓ) (Plane ℓ)} {𝒜 : Adic σ E k} {r : σ → ℤ} {c : ℝ} {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}

variable (emb C N) in
def HasReciprocity (R : Subgroup (Z × Q.ideles)) : Prop := ∀ (J : Type) [Finite J] (A : J → Div ℓ) (Y : J → L.Sub Unit), (∀ j, Neutral (Y j)) → ∀ D u,
  ∃ X, N.field X ∧ Line.step C (.range fun j => (A j, emb (Y j))) D u = emb X ∧
    ∀ z t, (z, t) ∈ R → Line.step C (.range fun j => (modulus t.1 • pull t.1 (A j), emb (Y j))) D (t.1⁻¹ • u) = emb (N.act z X)

namespace Theta

theorem exists_scalar (Q : Quadratic ℓ E) {n : ℕ} (h : n ≠ 0) : ∃ t : Q.ideles, t.1.1 = n :=
  have u : IsUnit (n : Matrix (Fin 2) (Fin 2) (𝔸 ℓ)) := by simpa using (Nat.cast_ne_zero.2 h).isUnit.map (algebraMap ℚ (Matrix (Fin 2) (Fin 2) (𝔸 ℓ)))
  ⟨⟨u.unit, Nat.cast_commute n _⟩, rfl⟩

variable [Sheaves L] [Places L] (A : Artin F N ℓ) {ι : Type} [Finite ι] {X : L.Sub ι} {z z' : Z} {u u' : Cl F}

def idelic : SubField L := ⨅ g : {g // (g, 1) ∈ A.rel}, Integers.agree (N.act g) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)

variable {A}

theorem mem_idelic : idelic A X ↔ N.field X ∧ ∀ g, (g, 1) ∈ A.rel → N.act g X = X := by
  have : idelic A X ↔ ∀ g, (g, 1) ∈ A.rel → N.field X ∧ N.act g X = X := by simp [idelic]
  exact this.trans ⟨fun h => ⟨(h 1 (one_mem _)).1, fun g m => (h g m).2⟩, fun h g m => ⟨h.1, h.2 g m⟩⟩

theorem idelic_const (h : Neutral X) : idelic A X := mem_idelic.2 ⟨N.act.constants_le h, fun _ _ => N.act.const _ h⟩

theorem act_congr (h : idelic A X) (a : (z, u) ∈ A.rel) (b : (z', u) ∈ A.rel) : N.act z X = N.act z' X := by
  obtain ⟨m, f⟩ := mem_idelic.1 h
  rw [← inv_mul_cancel_right z z', ← N.act.apply_apply _ _ m, f _ (by simpa using mul_mem a (inv_mem b))]

theorem idelic_act (h : idelic A X) (a : (z, u) ∈ A.rel) : idelic A (N.act z X) := mem_idelic.2 ⟨N.act.mem _ (mem_idelic.1 h).1, fun g m =>
  (N.act.apply_apply _ _ (mem_idelic.1 h).1).trans (act_congr h (by simpa using mul_mem a m) a)⟩

def act (a : (z, u) ∈ A.rel) : SitedFieldEmbedding (idelic A).lin (idelic A).lin :=
  ((idelic A).toLin.comp ((N.act z).restrict (show idelic A ≤ _ from fun _ _ _ h => (mem_idelic.1 h).1)) fun _ _ _ h => idelic_act h a).toSitedFieldEmbedding

theorem incl_act (a : (z, u) ∈ A.rel) (X : (idelic A).lin.Sub ι) : (idelic A).incl (act a X) = N.act z ((idelic A).incl X) :=
  (idelic A).incl_retract (idelic_act ((idelic A).incl_mem X) a)

theorem act_comm (h : idelic A X) (a : (z, u) ∈ A.rel) (b : (z', u') ∈ A.rel) : N.act (z * z') X = N.act (z' * z) X :=
  act_congr (u := u * u') h (mul_mem a b) (by rw [mul_comm u]; exact mul_mem b a)

theorem hasSections_congr {B B' : Plane ℓ → k.Sub Unit} {a b m} (h : HasSections C .univ B a b m) (e : ∀ᶠ v in cocompact _, B v = B' v) :
    HasSections C .univ B' a b m := by
  replace e : B =ᶠ[farIn (Shift ℓ) .univ] B' := mem_inf_of_left (far_plane (ℓ := ℓ) ▸ e)
  refine ⟨e.rw (fun _ Y => rk Y = a) h.rk_eq, h.on.imp fun R => .imp_right (e.rw fun _ Y => On R Y), h.sections.mono fun w h η p => ?_⟩
  obtain ⟨T, t, w, o, S, l, r, f⟩ := h η p
  exact ⟨T, t, w, e.rw (fun _ Y => On _ Y) o, S, l, r, fun ε q α i => e.rw (fun _ Y => exc S (_ ⊔ Y) ≤ _) (f ε q α i)⟩

variable [ExactLines] [Boxes] [TwoLines] [Reciprocity] [Integers.Large L]

theorem Setting.hasReciprocity (S : Setting Q 𝓦 hat emb C) (line : IsLine Q 𝒜 r C) (c0 : 0 ≤ c) (big : S.Big c) (lt : S.δ < c ^ 2)
    (h : ∀ v ∈ S.B, ∃ X, N.field X ∧ ∀ z c, (z, c) ∈ A.rel → emb (N.act z X) = S.Θ v c⁻¹ (Z.exp z))
    {R : Subgroup (Z × Q.ideles)} (mem : ∀ {z t}, (z, t) ∈ R ↔ (z, (S.idele t : Cl F)⁻¹) ∈ A.rel) : HasReciprocity emb C N R := by
  have : IsRich (idelic A).lin := (Integers.rich (F := idelic A) fun _ _ _ => idelic_const).isRich_lin
  replace h (v) (b : v ∈ S.B) : ∃ X, ∀ z c, (z, c) ∈ A.rel → emb (N.act z ((idelic A).incl X)) = S.Θ v c⁻¹ (Z.exp z) := by
    obtain ⟨X, m, h⟩ := h v b
    refine ⟨(idelic A).toLin X, by rwa [show (idelic A).incl ((idelic A).toLin X) = X from (idelic A).incl_retract <| mem_idelic.2 ⟨m, fun g r => emb.eq_iff.1 <| by
      conv_rhs => rw [← N.act.one_apply m]
      exact (h g 1 r).trans (.trans (by simp [Flow.exp, A.pos_eq r]) (h 1 1 (one_mem _)).symm)⟩]⟩
  choose! X h using h
  have field {ι : Type} [Finite ι] (X : (idelic A).lin.Sub ι) := (mem_idelic.1 ((idelic A).incl_mem X)).1
  have lift {n : ℕ} (p : n.Prime) : ∃ t : R, t.1.2.1.1 = n :=
    let ⟨t, e⟩ := exists_scalar Q p.ne_zero; let ⟨z, r⟩ := A.surjective (S.idele t : Cl F)⁻¹; ⟨⟨(z, t), mem.2 r⟩, e⟩
  obtain ⟨f, ell⟩ := lift (Fact.out : ℓ.Prime)
  have size (t : R) : Z.exp t.1.1 = modulus t.1.2.1 := by simp [Flow.exp, A.pos_eq (mem.1 t.2), Real.exp_log (modulus_pos _)]
  let co : Coordinates Q C (emb.comp (idelic A).incl) R :=
    { act t := act (mem.1 t.2)
      act_one := SitedFieldEmbedding.ext fun _ _ X => (idelic A).incl.eq_iff.1 ((incl_act ..).trans (N.act.one_apply (field X)))
      act_mul t t' := SitedFieldEmbedding.ext fun _ _ X => (idelic A).incl.eq_iff.1 <| by
        rw [SitedFieldEmbedding.comp_apply, incl_act, incl_act, incl_act, N.act.apply_apply _ _ (field X)]
        exact act_comm ((idelic A).incl_mem X) (mem.1 t.2) (mem.1 t'.2)
      act_comm t := SitedFieldEmbedding.ext fun _ _ X => (idelic A).incl.eq_iff.1 <| by
        rw [incl_act, incl_act]; exact act_comm ((idelic A).incl_mem X) (mem.1 t.2) (mem.1 f.2)
      idele := Q.ideles.subtype.comp ((MonoidHom.snd _ _).comp R.subtype)
      idele_mem t := t.1.2.2
      exists_scalar p := lift p.2.1
      frob := f
      A := X
      rank := 1 / 2
      bound := height S.integral
      sections t := by
        obtain ⟨O, θ⟩ := S.exists_isTheta c0 big t.1.2
        have p := modulus_pos t.1.2.1
        refine ⟨modulusOf (θ 0 1 one_pos).nhds p, fun n => ?_⟩
        have q := zpow_pos (prime_pos (ℓ := ℓ)) (2 * n)
        have s := (θ (-n) _ (mul_pos q p)).hasSections (S.marking.pull _).pos (lt_min p (mul_pos q p)) (min_le_right ..)
        rw [show _ * modulus t.1.2.1 * (height S.integral / _) = height S.integral * (ℓ : ℝ) ^ (2 * n) by field_simp] at s
        refine ⟨_, fun z => ?_, hasSections_congr s (Eventually.mono (θ 0 1 one_pos).far fun v b => ?_)⟩
        · congr 1; exact min_eq_left (le_mul_of_one_le_left p.le (one_le_zpow₀ one_lt_prime.le (by omega)))
        have : modulus f.1.2.1 = (ℓ : ℝ) ^ (2 : ℤ) := by
          rw [← S.inorm_idele, Ideles.inorm_eq_exp, S.class_ell ell]; simp [two_mul, Real.exp_add, Real.exp_log prime_pos, sq]
        simp only [SitedFieldEmbedding.comp_apply, incl_act]
        refine ((h _ b (f ^ n * t).1.1 _ (mem.1 (f ^ n * t).2)).trans ?_).symm
        rw [size]; congr 1 <;> simp [S.class_ell ell, this, zpow_mul]
        exact mul_comm ..
      no_limit Y t := (S.exists_isTheta_one c0 big).elim fun _ θ => (θ 0).no_limit S.marking lt Y <| t.congr' <| mem_of_superset S.far fun v b => by
        simpa [N.act.one_apply (field _)] using h v b 1 1 (one_mem _) }
  intro J _ B Y n D u
  have e (j) : (idelic A).incl ((idelic A).toLin (Y j)) = Y j := (idelic A).incl_retract (idelic_const (n j))
  obtain ⟨X, a, b⟩ := Reciprocity.out co (.range fun j => (B j, (idelic A).toLin (Y j))) D u line
  simp only [← Set.range_comp', Prod.map_apply, SitedFieldEmbedding.comp_apply, co, incl_act, e, N.act.const _ (n _)] at a b
  exact ⟨_, field X, a, fun z t m => b ⟨_, m⟩⟩

end Theta
end Maass.Legs
