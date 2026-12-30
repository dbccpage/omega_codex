import Gln.Results.AllFields.LHomomorphisms.ChartLemmas

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts FinitePlaceParameters
open CharactersWithLocalConditions (Gal mem_Gal)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (deg)
open AutomorphicRepresentationsGL (plE)
open WeilDeligneTheory (weil)

namespace SatakeElements
section
variable {n : ℕ} {P Q : LocalCorrespondence.Mat n}

theorem similar {X : GL (Fin n) ℂ} (h : P * X.val = X.val * Q) : Q.charpoly = P.charpoly := by
  rw [(Units.eq_mul_inv_iff_mul_eq X).2 h, charpoly_mul_comm, Units.inv_mul_cancel_left]

theorem of_traces (h : ∀ j, (P ^ j).trace = (Q ^ j).trace) : P.charpoly = Q.charpoly :=
  (Projector.Image.exists_charpoly ℂ fun j => (Q ^ j).trace).elim fun _ e => (e ℂ (.id ℂ) n P h).trans (e ℂ (.id ℂ) n Q fun _ => rfl).symm

theorem traces (h : P.charpoly.roots = Q.charpoly.roots) (j : ℕ) : (P ^ j).trace = (Q ^ j).trace := by
  rw [trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, Projector.Image.roots_pow, Projector.Image.roots_pow, h]
end

variable {F : Type} [Field F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {m : ℕ}

theorem act_inv {K : Type} [Field K] [Algebra F K] {g : Γ F} {t : Emb F K} (h : act g t = t) : act g⁻¹ t = t :=
  AlgHom.ext fun y => g.symm_apply_eq.2 (DFunLike.congr_fun h y).symm

theorem right_pow (a : LGroup ℂ F E n) (j : ℕ) : (a ^ j).right = a.right ^ j := map_pow SemidirectProduct.rightHom a j

theorem left_succ (a : LGroup ℂ F E n) (j : ℕ) (i t) : (a ^ (j + 1)).left i t = a.left i t * (a ^ j).left i (act a.right⁻¹ t) := by
  rw [pow_succ']
  rfl

theorem left_pow {a : LGroup ℂ F E n} {i t} (h : act a.right t = t) (j : ℕ) : (a ^ j).left i t = a.left i t ^ j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [left_succ, act_inv h, ih, pow_succ']

theorem continuous_pow {X : Type} [TopologicalSpace X] {c : X → LGroup ℂ F E n} {γ} (r : ∀ x, (c x).right = γ) (h : Continuous fun x => (c x).left) (j : ℕ) (i t) :
    Continuous fun x => (c x ^ j).left i t := by
  induction j generalizing t with
  | zero => exact continuous_const
  | succ j ih =>
    simp only [left_succ, r]
    exact ((continuous_apply t).comp ((continuous_apply i).comp h)).mul (ih _)

def IsClass (γ : Γ F) (φ : LGroup ℂ F E n → GL (Fin m) ℂ) : Prop :=
  (Continuous fun b : Dual ℂ F E n => φ ⟨b, γ⟩) ∧ ∀ b c, b.right = γ → c.right = 1 → ∃ X, φ (c * b * c⁻¹) = X * φ b * X⁻¹

variable (C : Chart F E n)
include C

theorem classes {φ : LGroup ℂ F E n → GL (Fin m) ℂ} {a a'} (h : IsClass a.right φ) (e : a'.right = a.right)
    (tr : ∀ i t (j : ℕ), act (a ^ j).right t = t → ((a ^ j).left i t).val.trace = ((a' ^ j).left i t).val.trace) : (φ a).val.charpoly = (φ a').val.charpoly := by
  obtain ⟨a, rfl⟩ := C.Φ.surjective a
  obtain ⟨a', rfl⟩ := C.Φ.surjective a'
  rw [C.Φ_right] at h
  refine of_traces fun j => LawsOfLifts.st_class C.k s C.K C.le n a.right (fun b => ((φ (C.Φ b)).val ^ j).trace) ?_ (fun b c p q => ?_) a a' rfl
    (C.gal.injective ((C.Φ_right _).symm.trans (e.trans (C.Φ_right _)))) fun i t j fix => ?_
  · simp only [C.Φ_eq]
    exact (LawsOfLifts.continuous_trace_pow j).comp (h.1.comp (continuous_pi fun i => continuous_pi fun t => (continuous_apply _).comp (continuous_apply i)))
  · obtain ⟨X, hX⟩ := h.2 (C.Φ b) (C.Φ c) (by rw [C.Φ_right, p]) (by rw [C.Φ_right, q, map_one])
    rw [map_mul, map_mul, map_inv, hX, Units.val_mul, Units.val_mul, Units.conj_pow, trace_units_conj]
  · have := tr i (C.emb i t) j (by rw [← map_pow, C.Φ_right, C.act_emb, LawsOfLifts.right_pow, fix])
    rwa [← map_pow, ← map_pow, C.Φ_left, C.Φ_left] at this

variable [NumberField F] [∀ i, NumberField (E i)]

theorem frobenius (i) : ∀ᶠ v : Pl F in cofinite, ∀ ι, IsOver v ι → ∀ (t : Emb F (E i)) u (e : LocalCorrespondence.Ext (lf v) (lf u)), Through ι t e → ∃ f : ℕ, ∀ Φ, deg Φ = -1 →
    (∃ Φ', e.Im Φ' (Φ ^ f) ∧ deg Φ' = -1) ∧ ∀ j : ℕ, (∀ y, (Φ ^ j).1.1 (ι (t y)) = ι (t y)) → f ∣ j := by
  filter_upwards [(plE C.σ).injective.tendsto_cofinite.eventually (LawsOfLifts.frobenius_pow (C.le i))] with v H ι o t u e th
  obtain ⟨c, ι₀, h, -, alg⟩ := pre C.σ v
  obtain ⟨c', ι', h', -, alg'⟩ := pre (C.τ i) u
  obtain ⟨s', hs⟩ := LocalCorrespondence.emb (lf u) (e.up ι₀) ι'
  obtain ⟨g₀, rfl⟩ := inv_surjective s'
  replace hs (z) : e.b (ι₀ z) = ι' (g₀⁻¹ z) := hs z
  have key (y : C.K i) : ι (t (C.τ i y)) = ι₀ (g₀ y) := e.b.injective (by
    rw [th, hs, ← alg']
    exact congrArg ι' (g₀.symm_apply_apply y).symm)
  lift g₀ to Gal C.k using mem_Gal.2 fun a ha => ι₀.injective ((key (AutomorphicRepresentationsGL.incl (C.le i) ⟨a, ha⟩)).symm.trans (by rw [C.comm, t.commutes, o, alg ⟨a, ha⟩])) with g
  let M := h.toModel₂ LocalCorrespondence.Fin0.dw3
  let M' := h'.toModel₂ LocalCorrespondence.Fin0.dw3
  obtain ⟨ov, -, im⟩ := WeilDeligneDictionary.Fin1.ovFact _ _ e M M' _ ⟨C.le i, inv_mem g.2, hs⟩
  refine ⟨AutomorphicTensorProduct.fd (C.le i) (plE (C.τ i) u), fun Φ d => ⟨?_, fun j fix => ?_⟩⟩
  · obtain ⟨p, q⟩ := H ⟨M.θ Φ, ((weil.le _).2 (M.θ Φ).2).2⟩ (M.θ Φ).2 ((M.deg Φ).trans d) g _ ov.eq
    have back := congrArg Subtype.val (M'.θ.apply_symm_apply ⟨_, p⟩)
    exact ⟨_, (im _ _).2 (back.trans (by rw [map_pow]; rfl)), (M'.deg _).symm.trans ((congrArg _ back).trans q)⟩
  · obtain ⟨p, q⟩ := LawsOfLifts.degree_pow ov (M.θ Φ).2 ((M.deg Φ).trans d) j
    have mem := (ov.eqW weil).ge ⟨p, mem_Gal.2 fun y hy => g.1.symm_apply_eq.2 (ι₀.injective (by
      have := M.eq (Φ ^ j) (g.1 y)
      rw [map_pow] at this
      exact this.trans ((congrArg _ (key ⟨y, hy⟩).symm).trans ((fix _).trans (key ⟨y, hy⟩)))))⟩
    exact Int.natCast_dvd_natCast.1 (dvd_neg.1 (Dvd.intro _ (((LawsOfLifts.degree (C.le i) ov).2.2 _ mem).symm.trans q)))

theorem through (i) (u : Pl (E i)) {ι} (o : IsOver (u.under (𝓞 F)) ι) : ∃ (t : Emb F (E i)) (e : LocalCorrespondence.Ext _ (lf u)), Through ι t e := by
  obtain ⟨e, he⟩ := WeilDeligneDictionary.WeilDeligneExtensionRestriction.ex_ext (F := F) u
  obtain ⟨_, ι', -, -, alg⟩ := pre (C.τ i) u
  obtain ⟨g, hg⟩ := LocalCorrespondence.emb (lf u) ι' (e.up (ι.comp C.J.toRingHom))
  have th (y : E i) : e.b (ι (C.J (g ((C.τ i).symm y : C.K i)))) = algebraMap (lf u).K _ (algebraMap (E i) _ y) :=
    (hg _).symm.trans (by rw [alg, RingEquiv.apply_symm_apply])
  exact ⟨{ C.J.toRingHom.comp (g.toRingEquiv.toRingHom.comp ((algebraMap (C.K i) _).comp (C.τ i).symm.toRingHom)) with
    commutes' a := ι.injective (e.b.injective ((th _).trans (by rw [o, e.comm, he]))) }, e, th⟩

omit C
variable {ψ : ∀ i, Fam (E i) (n i)}

section
variable {v : Pl F} {ι l N} (h : IsFin ψ v ι l N) {i} {t : Emb F (E i)} {u : Pl (E i)} {e : LocalCorrespondence.Ext (lf v) (lf u)} (th : Through ι t e) {Φ Φ'} {f : ℕ} (im : e.Im Φ' (Φ ^ f))
include h th im

theorem fixed : act (l Φ ^ f).right t = t := AlgHom.ext fun y => ι.injective (e.b.injective (by
  rw [← map_pow]
  exact (congrArg _ (h.galois _ _)).trans ((im _).trans ((congrArg _ (th y)).trans ((Φ'.1.1.commutes _).trans (th y).symm)))))

theorem entry : ((l Φ ^ f).left i t).val.charpoly = (((ψ i).fin u).ρ Φ').charpoly := by
  rw [← map_pow]
  exact (h.entry i t u e th).elim fun _ p => similar (p.2 _ _ im)
end

variable {x ε rec} (L : LocalCorrespondence.IsLocalLanglandsData x ε rec)
include L

theorem key (I : ∀ i, Isobaric rec (ψ i) .univ) : ∀ᶠ v : Pl F in cofinite, ∀ ι a, IsSatake ψ v ι a → ∃ l N Φ, IsFin ψ v ι l N ∧ deg Φ = -1 ∧ a.right = (l Φ).right ∧
    ∀ m (φ : _ → GL (Fin m) ℂ), IsClass (l Φ).right φ → (φ (l Φ)).val.charpoly = (φ a).val.charpoly := by
  obtain ⟨C⟩ := (st_chart x ε rec L F s E n).1
  filter_upwards [eventually_all.2 (frobenius C)] with v H ι a ⟨o, Φ, d, g, sa⟩
  obtain ⟨l, N, h⟩ := (((parameters L I).fin v).2 ι o).1
  have r : a.right = (l Φ).right := AlgEquiv.ext fun z => ι.injective ((g z).trans (h.galois Φ z).symm)
  refine ⟨l, N, Φ, h, d, r, fun m φ c => classes C c r fun i t j fix => ?_⟩
  obtain ⟨u, e, th, -⟩ := places L I o i t
  obtain ⟨f, hf⟩ := H i ι o t u e th
  obtain ⟨⟨Φ', im, d'⟩, dvd⟩ := hf Φ d
  rw [← map_pow] at fix
  obtain ⟨j, rfl⟩ := dvd j fun y => (h.galois _ _).symm.trans (congrArg ι (DFunLike.congr_fun fix y))
  have p := fixed h th im
  rw [pow_mul, pow_mul, left_pow p, left_pow (a := a ^ f) (by rwa [right_pow, r, ← right_pow]), Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  exact traces (congrArg _ ((entry h th im).trans (sa i t u e f Φ' th im d').symm)) j

variable {χ χ' : Fam F m} (I : Isobaric rec χ .univ)
include I

theorem same : ∀ᶠ v in cofinite, ∀ Φ Φ', deg Φ = -1 → deg Φ' = -1 → ((χ.fin v).ρ Φ).charpoly = ((χ.fin v).ρ Φ').charpoly :=
  have ⟨_, _, _, _, a, _⟩ := LiftsAlongModels.model L I
  ((LiftsAlongModels.frob_iff a _).2 (.of_forall fun _ => rfl)).mono fun _ p Φ Φ' d d' => of_traces (traces ((p.2 Φ d).trans (p.2 Φ' d').symm))

theorem iso (I' : Isobaric rec χ' .univ) (h : ∀ᶠ v in cofinite, ∃ Φ Φ', deg Φ = -1 ∧ deg Φ' = -1 ∧ ((χ.fin v).ρ Φ).charpoly = ((χ'.fin v).ρ Φ').charpoly) : χ.Iso χ' := by
  obtain ⟨k, _, σ, A, a, -⟩ := LiftsAlongModels.model L I
  obtain ⟨B, b, -⟩ := LiftsAlongModels.has_of L σ I'
  obtain rfl : A = B := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds LocalLanglandsTheory.compatibilityPrerequisites_holds.inn k A B ((eventually_equiv (plE σ) _).1 (by
    filter_upwards [h, (LiftsAlongModels.frob_iff a _).2 (.of_forall fun _ => rfl), (LiftsAlongModels.frob_iff b _).2 (.of_forall fun _ => rfl)] with v ⟨Φ, Φ', d, d', e⟩ p q
    exact (p.2 Φ d).symm.trans ((congrArg _ e).trans (q.2 Φ' d'))))
  exact (LiftsAlongModels.has_iff L a _).1 b
end SatakeElements
open SatakeElements

theorem a_lawsB : A_charts → A_lawsB := fun _ x ε rec L F _ _ s E _ _ _ n ψ I m r χ hr lift => by
  obtain ⟨⟨χ₀, one⟩, R⟩ := (((FunctorialLifts.result x ε rec L F).2.2.2.2.2.2 s E n).2.1 ψ I).2 m r hr
  have J := ((R χ).1.1 lift).1
  have two : ∀ᶠ v in cofinite, ∀ ι a Φ, IsSatake ψ v ι a → deg Φ = -1 → (r a).val.charpoly = ((χ.fin v).ρ Φ).charpoly := by
    filter_upwards [key L I, same L J] with v H S ι a Φ sa d
    obtain ⟨l, N, Φ', h, d', -, c⟩ := H ι a sa
    obtain ⟨X, p, -⟩ := lift.1 v ι l N sa.1 h
    exact (c m r ⟨hr.1.comp (Continuous.prodMk_left _), fun b c _ _ => ⟨r c, by rw [map_mul, map_mul, map_inv]⟩⟩).symm.trans ((similar (p Φ')).trans (S Φ' Φ d' d))
  refine ⟨fun v ι l N Φ o h d => ⟨o, Φ, d, h.galois Φ, fun _ _ _ _ _ _ th im _ => entry h th im⟩, two, fun χ' J' h => (one χ').2 (LiftsAlongModels.iso_trans ((one χ).1 lift) (iso L J J' ?_))⟩
  filter_upwards [two, h] with v p ⟨ι, a, Φ, sa, d, e⟩ using ⟨Φ, Φ, d, d, (p ι a Φ sa d).symm.trans e⟩

theorem a_transfersB : A_criterion → A_charts → A_transfersA → A_transfersB := fun _ _ ta x ε rec L F _ _ s E _ _ _ n ψ I s' E' _ _ _ n' u hu => by
  have one (φ) (T : IsTransfer u ψ φ) : ∀ᶠ v in cofinite, ∀ ι a, IsSatake ψ v ι a → IsSatake φ v ι (u a) := by
    filter_upwards [key L I] with v H ι a sa
    obtain ⟨l, N, Φ, h, d, r, c⟩ := H ι a sa
    obtain ⟨N', h', -⟩ := T.1 v ι l N sa.1 h
    refine ⟨sa.1, Φ, d, fun z => by rw [hu.1, r, h.galois], fun j t w e f Φ' th im _ => (c _ (fun b => (u b ^ f).left j t)
      ⟨continuous_pow (c := fun b => u ⟨b, (l Φ).right⟩) (fun _ => hu.1 _) (hu.2.1.comp (Continuous.prodMk_left _)) f j t, fun b c p q => ⟨(u c).left j t, ?_⟩⟩).symm.trans (entry h' th im)⟩
    have fix : act (u b ^ f).right t = t := by
      rw [right_pow, hu.1, p, ← hu.1, ← right_pow]
      exact fixed h' th im
    obtain ⟨y, hy⟩ : ∃ y, u c = ⟨y, 1⟩ := ⟨_, SemidirectProduct.ext rfl ((hu.1 c).trans q)⟩
    beta_reduce
    rw [map_mul, map_mul, map_inv, conj_pow, hy]
    exact congrArg (fun z => y j t * (u b ^ f).left j t * (y j z)⁻¹) (act_inv fix)
  have A := ta x ε rec L F s E n ψ I s' E' n' u hu
  obtain ⟨φ₀, ex⟩ := A.exist
  have T := (ex φ₀).2 fun _ => LiftsAlongModels.iso_refl _
  obtain ⟨C⟩ := (st_chart x ε rec L F s' E' n').1
  refine ⟨fun φ => ⟨one φ, fun J h => (ex φ).2 fun j => iso L (((A.weak φ₀).1 T).1 j) (J j) ?_⟩⟩
  have up : Tendsto (fun w : Pl (E' j) => w.under (𝓞 F)) cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton fun v => ReciprocityAllWeights.finite_over _ v
  filter_upwards [up.eventually ((h.and (one φ₀ T)).and (frobenius C j))] with w ⟨⟨⟨ι, a, sa, o, Φ, d, _, p⟩, q⟩, H⟩
  obtain ⟨-, Φ₀, d₀, -, q⟩ := q ι a sa
  obtain ⟨t, e, th⟩ := through C j w o
  obtain ⟨f, hf⟩ := H ι o t w e th
  obtain ⟨Φ', im, d'⟩ := (hf Φ d).1
  obtain ⟨Φ₀', im₀, d₀'⟩ := (hf Φ₀ d₀).1
  exact ⟨Φ₀', Φ', d₀', d', (q j t w e f Φ₀' th im₀ d₀').symm.trans (p j t w e f Φ' th im d')⟩

end SectionsAndComplements.Close.Gq
