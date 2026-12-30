import Gln.GaussianModel.SteinbergForms.Legs.Places.PrimeOfPlace
import Gln.GaussianModel.SteinbergForms.Legs.Places.FrobeniusCrossing
import Gln.GaussianModel.SteinbergForms.Legs.WeilGroups
import Gln.GaussianModel.MaassForms.TwoLegs.Square.Interpolation
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Main

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Maass Filter Topology SteinbergForms.Legs
open GaussianFoundations.Ideles (pnorm primeClass)
open SteinbergRankThree (Origin)

variable {O : Origin} [Sheaves O.L] [Places O.L] (C : TrueCover O)

class TrueCover.Usual : Prop where
  out (a) : ∀ᶠ x in likely O.codes.Θ.primes, ∀ P : Legs.Prime, P.Selects O.codes x → ∀ σ, P.IsFrob σ →
    ∀ u ∈ C.N.act.periods x.2, C.Z.pos u = Real.log x.1 → C.W.gal u a = σ a

theorem Legs.gal_real {Z : Flow} (f : Z →* GalQ) (t) : f (Z.real t) = 1 := AlgEquiv.ext fun a => by
  obtain ⟨n, m⟩ := Fields.exists_mem_layer a
  refine (GalQ.res_eq_one (Fields.layer n)).1 ?_ ⟨a, m⟩
  rw [← mul_div_cancel₀ t (Nat.cast_ne_zero.2 (Nat.card_pos (α := Gal(Fields.layer n/ℚ))).ne'), Z.real_nat_mul, map_pow, map_pow, pow_card_eq_one']

@[simp] theorem TrueCover.gal_real (t) : C.W.gal (C.Z.real t) = 1 := Legs.gal_real C.W.gal.1 t

open GaussianFoundations.Motives.Fields Splitting in
theorem eventually_usual : ∀ᶠ C in trueCovers O, C.Usual := by
  obtain ⟨θ, s⟩ := O.W.splitting.exists_selects
  choose A code moves using fun j : Σ n, {g : Gal(layer n/ℚ) // g ≠ 1} => O.codes.fieldCode j.1 j.2 j.2.2
  obtain ⟨θ, full, frob, code, sharp, cls⟩ : ∃ θ : Classes O.codes.Θ.primes (.prod GalQ), θ.Full ∧ (∀ x, IsFrobenius x.1 (Flow.snd GalQ (θ.cls x))) ∧
      (∀ j, θ.IsCode (inflate (A j))) ∧ (∀ j, Sharp θ (inflate (A j))) ∧ ∀ a, ∀ᶠ x in likely O.codes.Θ.primes, ∀ P : Legs.Prime, P.Selects O.codes x →
        ∀ σ, P.IsFrob σ → Flow.snd GalQ (θ.cls x) a = σ a := by
    have := likely_cls O.codes s
    rw [O.codes.primes_eq] at this ⊢
    exact ⟨θ, s.full, s.isFrobenius, fun j => s.isCode (code j), fun j => s.sharp (code j), this⟩
  obtain ⟨Z, M, f, pos, near⟩ := exists_hom full code (fun g p h => Flow.prod_ext (by simpa) <| AlgEquiv.ext fun a => by
    obtain ⟨n, m⟩ := exists_mem_layer a
    exact (GalQ.res_eq_one (layer n)).1 (by_contra fun k => moves ⟨n, _, k⟩ (by simpa [inflate, p] using h ⟨n, _, k⟩)) ⟨a, m⟩) fun j => (sharp j).tendsto
  replace near U (h : U ∈ 𝓝 (1 : GalQ)) := near _ ((map_continuous (Flow.snd GalQ)).tendsto' 1 1 (map_one _) h)
  have onto := surjective_of_frobenius f pos fun U h => (exists_of_likely ((near U h).and M.exists_period)).mono fun p ⟨v, h, u, a, b⟩ =>
    ⟨_, u, frob (p, v), by simpa using h u a b⟩
  filter_upwards [eventually_trueCovers (Maass.Legs.eventually_le_covers M)] with C l
  obtain ⟨q, r⟩ := Maass.Legs.exists_restricts C.N M l
  let g : C.Z →ₜ* GalQ := (Flow.snd GalQ).comp (f.comp q)
  have key a : ∀ᶠ x in likely O.codes.Θ.primes, ∀ P : Legs.Prime, P.Selects O.codes x → ∀ σ, P.IsFrob σ →
      ∀ u ∈ C.N.act.periods x.2, C.Z.pos u = Real.log x.1 → g u a = σ a := by
    filter_upwards [cls a, near _ ((GalQ.isOpen_apply a a).mem_nhds rfl)] with x h k P s σ f u m p
    have := k _ (r.periods m) ((r.pos_eq u).trans p)
    simp only [Set.mem_preimage, Set.mem_ofPred, map_mul, map_inv, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq] at this
    exact this.trans (h P s σ f)
  suffices g.1 = C.W.gal.1 from ⟨fun a => (key a).mono fun x h P s σ f u m p => congr($this u a).symm.trans (h P s σ f u m p)⟩
  refine eq_of_stabilisers C.W.surjective fun z a => ?_
  let S := MulAction.stabilizer GalQ a
  have o : IsOpen (S : Set GalQ) := GalQ.isOpen_apply a a
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {a}) := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have : NumberField (IntermediateField.adjoin ℚ {a}) := {}
  let i := algebraMap (IntermediateField.adjoin ℚ {a}) Qbar
  have le : S.comap C.W.gal.1 ≤ S.comap g.1 := fun z h => by
    refine group_le (C.isTrue i) ((S.isClosed_of_isOpen o).preimage (map_continuous g)) (fun t => by simp only [Subgroup.mem_comap, gal_real, one_mem])
      (most_le_likely ?_) (C.W.mem_group.2 fun b => ?_)
    · filter_upwards [key a, likely_selects O.codes, likely_under O.codes i, likely_large O.codes (Legs.Prime.eventually_frob_fixes i)]
        with x k ⟨P, s⟩ under fix 𝔭 t u m p
      obtain ⟨σ, f⟩ := P.exists_isFrob
      exact (k P s σ f u m p).trans (fix P s (by rw [(under P s).unique t.2, s.p_eq, t.1]) σ f (IntermediateField.AdjoinSimple.gen ℚ a))
    · exact (IntermediateField.forall_mem_adjoin_smul_eq_self_iff (E := Qbar) (S := {a}) ℚ (C.W.gal z)).2 (by simpa) b.1 b.2
  have := S.quotient_finite_of_isOpen o
  have e := Subgroup.relIndex_mul_index le
  rw [S.index_comap_of_surjective (f := C.W.gal.1) C.W.surjective, S.index_comap_of_surjective (f := g.1)
    (Function.Surjective.comp (g := Flow.snd GalQ) (fun g => ⟨_, Flow.snd_inr g⟩) (onto.comp r.surjective)), mul_eq_right₀ S.index_ne_zero_of_finite] at e
  exact ⟨@le z, @Subgroup.relIndex_eq_one.1 e z⟩

namespace Legs

structure Twist where
  h : ℝ
  h_pos : 0 < h
  x : PrimePlace O.L
  γ : C.Z
  pos_γ : C.Z.pos γ = 0
  P : Prime
  selects : ((C.W.gal γ)⁻¹ • P).Selects O.codes x
  σ : GalQ
  isFrob : P.IsFrob σ
  u : C.Z
  period : γ⁻¹ * u * γ ∈ C.N.act.periods x.2
  pos_u : C.Z.pos u = Real.log P.p

def twisted : Filter (Twist C) := ⨆ γ, (thin O.codes.Θ.primes).comap (fun t => (t.h, t.x)) ⊓ 𝓟 {t | t.γ = γ}

variable {C} {ι : Type} [Finite ι] {X : O.L.Sub ι} {ε : ℝ} {F : Type} [Field F] [NumberField F]

theorem twisted_iff {Q : Twist C → Prop} : (∀ᶠ t in twisted C, Q t) ↔ ∀ γ, ∀ᶠ y in thin O.codes.Θ.primes, ∀ t : Twist C, (t.h, t.x) = y → t.γ = γ → Q t := by
  simp only [twisted, eventually_iSup, eventually_inf_principal, eventually_comap, Set.mem_ofPred]

theorem twisted_of_thin {Q : ℝ × PrimePlace O.L → Prop} (h : ∀ᶠ y in thin O.codes.Θ.primes, Q y) : ∀ᶠ t in twisted C, Q (t.h, t.x) :=
  twisted_iff.2 fun _ => h.mono fun _ q _ e _ => e ▸ q

theorem twisted_fix {Q : Twist C → Prop} (h : ∀ γ, ∀ᶠ t in twisted C, t.γ = γ → Q t) : ∀ᶠ t in twisted C, Q t :=
  twisted_iff.2 fun γ => (twisted_iff.1 (h γ) γ).mono fun _ q t e g => q t e g g

theorem twisted_of_most {Q : ℝ → PrimePlace O.L → Prop} (h : ∀ᶠ h in 𝓝[>] 0, ∀ᶠ x in most O.codes.Θ.primes, Q h x) : ∀ᶠ t in twisted C, Q t.h t.x :=
  twisted_of_thin (thin_of_most (Q := Q.uncurry) h)

theorem twisted_of_likely {Q : PrimePlace O.L → Prop} (h : ∀ᶠ x in likely O.codes.Θ.primes, Q x) : ∀ᶠ t in twisted C, Q t.x :=
  twisted_of_most (Q := fun _ => Q) (.of_forall fun _ => most_le_likely h)

theorem twisted_small (e : 0 < ε) : ∀ᶠ t in twisted C, t.h ≤ ε :=
  twisted_of_most (Q := fun h _ => h ≤ ε) (by filter_upwards [Ioo_mem_nhdsGT e] with h m using .of_forall fun _ => m.2.le)

theorem most_of_twisted {Q : Twist C → Prop} (h : ∀ᶠ t in twisted C, Q t) {γ} (z : C.Z.pos γ = 0) : ∀ᶠ x in most O.codes.Θ.primes,
    ∀ u ∈ C.N.act.periods x.2, C.Z.pos u = Real.log x.1 → ∃ t, Q t ∧ t.γ = γ ∧ t.u = γ * u * γ⁻¹ ∧ t.x = x := by
  filter_upwards [most_of_thin ((twisted_iff.1 h γ).and (thin_of_most (Q := (0 < ·.1)) (eventually_nhdsWithin_of_forall fun _ p => .of_forall fun _ => p))),
    most_le_likely (likely_selects O.codes)] with x ⟨h, k, p⟩ ⟨P, s⟩ u a b
  obtain ⟨σ, f⟩ := (C.W.gal γ • P).exists_isFrob
  exact ⟨⟨h, p, x, γ, z, _, by rwa [inv_smul_smul], σ, f, γ * u * γ⁻¹, by simpa [mul_assoc], by simp [b, s.p_eq]⟩, k _ rfl rfl, rfl, rfl, rfl⟩

theorem dense_twisted {Q : Twist C → Prop} (h : ∀ᶠ t in twisted C, Q t) {V : Set C.Z} (v : V ∈ 𝓝 1) : ∀ᶠ z in remote C.Z, ∃ t, Q t ∧ z * t.u⁻¹ ∈ V := by
  obtain ⟨r, p, ball⟩ := Metric.mem_nhds_iff.1 v
  replace p : 0 < r / 3 := by positivity
  obtain ⟨T, zero, cover⟩ := C.Z.isCompact_ker.elim_nhds_subcover _ fun z _ => Metric.ball_mem_nhds z p
  refine (dense_most C.N (Q := fun u => ∃ t, Q t ∧ dist u t.u < 2 * (r / 3)) ?_ p).mono fun z ⟨u, ⟨t, q, e⟩, d⟩ =>
    ⟨t, q, ball (by rw [Metric.mem_ball, ← dist_mul_right _ _ t.u, inv_mul_cancel_right, one_mul]; linarith [dist_triangle_left z t.u u])⟩
  filter_upwards [T.eventually_all.2 fun γ m => most_of_twisted h (zero γ m)] with x h u a b g
  obtain ⟨γ, m, d : dist _ _ < _⟩ := Set.mem_iUnion₂.1 (cover (C.Z.pos_phase g))
  obtain ⟨t, q, -, e, -⟩ := h γ m u a b
  refine ⟨t, q, ?_⟩
  grw [e, ← Maass.Legs.Square.conj_phase, C.Z.dist_mul_mul_le, dist_mul_right, dist_inv_inv]; linarith

namespace Twist
variable (t : Twist C)
attribute [simp] pos_γ pos_u

theorem p_eq : t.x.1 = t.P.p := t.selects.p_eq.symm

def low : C.Z := t.γ * C.Z.real (-Real.log t.P.p)

@[simp] theorem pos_low : C.Z.pos t.low = -Real.log t.P.p := by simp [low]
@[simp] theorem gal_low : C.W.gal t.low = C.W.gal t.γ := by simp [low]
@[simp] theorem exp_low : C.Z.exp t.low = (t.P.p : ℝ)⁻¹ := by simp [Flow.exp, Real.exp_neg, Real.exp_log (prime_pos _)]

def ord : ℝ := t.h * (Real.log t.x.1 / t.x.1 * order (O.codes.Θ.primes.div t.x.1) t.x.2)

theorem ord_pos : 0 < t.ord := mul_pos t.h_pos (mul_pos (weight_pos _) t.selects.pos)

theorem tendsto_prime : Tendsto P (twisted C) Prime.large := tendsto_comap_iff.2 fun S h =>
  (twisted_of_likely (Q := (·.1 ∈ S)) (likely_of_ae (Eventually.mono h fun _ m => .of_forall fun _ => m))).mono fun t m => by rwa [t.p_eq] at m

theorem eventually_le (c : ℝ) : ∀ᶠ t in twisted C, c ≤ t.P.p := (Prime.tendsto_large.comp tendsto_prime).eventually_ge_atTop c

theorem crossing (m : C.N.field X) (e : 0 < ε) :
    ∀ᶠ t in twisted C, dist (redAt t.x.2 t.ord (C.N.act (t.u * t.low) X)) (redAt t.x.2 t.ord (C.N.act t.low X)) ≤ ε :=
  (twisted_of_thin (Legs.crossing C.N m e)).mono fun t h => by
    rw [← t.selects.regular.locDist_eq t.ord_pos]
    convert h (t.u * t.low) (by simp) _ t.period (by simp [t.p_eq]) using 1
    rw [thickDist]; congr 4; simp only [low, ← mul_assoc, ← C.Z.real_comm]; group

variable [C.Usual]

theorem gal_eq (a) : ∀ᶠ t in twisted C, C.W.gal t.u a = t.σ a := by
  obtain ⟨n, m⟩ := Fields.exists_mem_layer a
  filter_upwards [twisted_of_likely (eventually_all.2 fun i : Fields.layer n →+* Qbar => TrueCover.Usual.out (C := C) (i ⟨a, m⟩))] with t h
  simpa using h (turn (C.W.gal t.γ)⁻¹ (algebraMap ..)) _ t.selects _ (t.isFrob.conj _) _ t.period (by simp [t.p_eq])

theorem tendsto_gal : Tendsto (fun t : Twist C => (C.W.gal t.u)⁻¹ * t.σ) (twisted C) (𝓝 1) := fun U h => by
  obtain ⟨E, _, -, s⟩ := GalQ.exists_field h
  let b := Module.finBasis ℚ E
  refine (eventually_all.2 fun k => gal_eq (C := C) (b k)).mono fun t h => s fun a => (AlgEquiv.symm_apply_eq _).2 ?_
  exact LinearMap.congr_fun (b.ext (f₁ := t.σ.toLinearMap ∘ₗ E.val.toLinearMap) (f₂ := (C.W.gal t.u).toLinearMap ∘ₗ E.val.toLinearMap) fun k => (h k).symm) a

theorem gal_eq_on (i : F →+* Qbar) : ∀ᶠ t in twisted C, ∀ a, t.σ (i a) = C.W.gal t.u (i a) :=
  (tendsto_gal.eventually (eventually_fixes i)).mono fun _ h a => (AlgEquiv.symm_apply_eq _).1 (h a)

theorem artin (i : F →+* Qbar) {V : Set (Ideles.Class F)} (v : V ∈ 𝓝 1) : ∀ᶠ t in twisted C, ∀ c, (t.u, c) ∈ (C.W.artin i).rel →
    pnorm (t.P.under i) = t.P.p ∧ c / primeClass (t.P.under i) ∈ V := by
  obtain ⟨M, n, s⟩ := Ideles.exists_U_subset v
  filter_upwards [gal_eq_on i, twisted_of_likely (eventually_all.2 fun j : F →+* Qbar => ((C.isTrue j).frobenius n).and (likely_under O.codes j))] with t g h c r
  have one := t.isFrob.pnorm_eq i fun a => (g a).trans (C.W.mem_group.1 ((SteinbergRankThree.Artin.mem_group _).2 ⟨c, r⟩) a)
  obtain ⟨h, k⟩ := h (turn (C.W.gal t.γ)⁻¹ i)
  obtain ⟨w, m, e⟩ := h _ (t.P.smul_under i _ ▸ k _ t.selects) _ t.period (by simp [one])
  have := C.W.conj t.γ⁻¹ r
  rw [inv_inv, map_inv] at this
  exact ⟨one, s (by rwa [SteinbergRankThree.Artin.unique _ this e, mul_div_cancel_left])⟩

end Twist
end Legs
end SteinbergForms
