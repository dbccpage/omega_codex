import Gln.Results.AllFields.WeilFormLifts.Exponents
import Gln.Results.AllFields.WeilFormLifts.GaloisComplexCharacters
import Gln.Results.AllFields.Lifts.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts ArchimedeanWeilGroup.WeilGroupStructure
open CharactersWithLocalConditions (Qb)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate)

namespace Side
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {F : Type} [Field F] [NumberField F] {m : ℕ} {χ : Fam F m}

theorem charpoly_eq {M M' : Matrix (Fin m) (Fin m) ℂ} {X : GL (Fin m) ℂ} (h : M * X.val = X.val * M') : M.charpoly = M'.charpoly := by
  rw [(Units.eq_mul_inv_iff_mul_eq X).2 h, coe_units_inv, charpoly_units_conj]

section
include L
theorem model (i : Isobaric rec χ .univ) : (∀ τ, ArchimedeanWeilGroup.Diag (χ.inf τ)) ∧ ∀ᶠ v in cofinite, (χ.fin v).Unr := by
  obtain ⟨k, _, ⟨σ⟩⟩ := inputs.models.1 F
  obtain ⟨A, h⟩ := ((LiftsAlongModels.forms L σ).isobaric _ χ).2.1.1 i
  exact ⟨fun τ => (em _).elim (fun r => ((h.2 τ).1 r).1) fun r => ((h.2 τ).2 r).1, ((LiftsAlongModels.frob_iff h _).2 (.of_forall fun _ => rfl)).mono fun _ p => p.1⟩

theorem weil_charpoly {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ} {τ : AdicRepresentation F ℓ m} (h : Corresponds rec ι τ χ) : ∀ᶠ v : Pl F in cofinite, ∀ c (g : Γ F) (w : (lf v).W), IsOver v c →
    (∀ z, c (g z) = w.1.1 (c z)) → ((τ g).val.map ι).charpoly = ((χ.fin v).ρ w).charpoly := by
  obtain ⟨-, T, -, -, B⟩ := (FunctorialLifts.result a ε rec L F).2.2.2.2.2.2 1 (fun _ => F) fun _ => m
  replace B := B ℓ (fun _ => AlgEquiv.refl) ι
  obtain ⟨ρ, e⟩ := B.shapiro.1 fun _ => τ
  filter_upwards [B.satake ρ (fun _ => χ) ⟨_, e, fun _ => h⟩] with v sa c g w o hg
  obtain ⟨l, N, f⟩ := (((T (fun _ => χ) fun _ => h.2.2.1).1.fin v).2 c o).1
  obtain ⟨-, -, b, -, hb⟩ := sa c l N o f
  obtain rfl : g = (l w).right := AlgEquiv.ext fun z => c.injective ((hg z).trans (f.galois w z).symm)
  have only (t u : Emb F F) : t = u := AlgHom.ext fun y => (t.commutes y).trans (u.commutes y).symm
  obtain ⟨X, -, x⟩ := f.entry 0 (Algebra.ofId F _) v ⟨RingHom.id _, continuous_id, RingEquiv.refl _, fun _ => rfl⟩ o
  rw [charpoly_eq (x w w fun _ => rfl), show τ (l w).right = (ρ.1 (l w).right).left 0 (Algebra.ofId F _) from (e 0 (l w).right (l w).right fun _ => rfl).trans (congrArg _ (only _ _))]
  refine charpoly_eq (X := b.left 0 (Algebra.ofId F _)) ?_
  have t : (toComplex ι.toRingHom (ρ.1 (l w).right)).left 0 (Algebra.ofId F _) * b.left 0 (act (ρ.1 (l w).right).right⁻¹ (Algebra.ofId F _)) =
      b.left 0 (Algebra.ofId F _) * (l w).left 0 (act b.right⁻¹ (Algebra.ofId F _)) :=
    congrArg (fun y : LGroup ℂ F (fun _ : Fin 1 => F) fun _ => m => y.left 0 (Algebra.ofId F _)) (mul_eq_of_eq_mul_inv (hb w))
  rw [only (act _ _) (Algebra.ofId F _), only (act _ _) (Algebra.ofId F _)] at t
  exact congrArg Units.val t
end

variable {𝒲 : Candidate} {J : Qb ≃+* AlgebraicClosure F} {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  {r : Form 𝒲 J E n →* GL (Fin m) ℂ} {ψ : ∀ i, Fam (E i) (n i)}

omit [NumberField F] [∀ i, NumberField (E i)] in
theorem conj_form {b x y : LGroup ℂ F E n} {w : Weil 𝒲 J} (one : b.right = 1) (e : y = b * x * b⁻¹) (g : y.right = gal w) : (r ⟨y.left, w⟩).val.charpoly = (r ⟨x.left, w⟩).val.charpoly := by
  refine charpoly_eq (X := r ⟨b.left, 1⟩) ?_
  rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]
  refine congrArg (fun z => (r z).val) (SemidirectProduct.ext ?_ ((mul_one _).trans (one_mul _).symm))
  have t := congrArg SemidirectProduct.left (mul_eq_of_eq_mul_inv e)
  rwa [SemidirectProduct.mul_left, SemidirectProduct.mul_left, one, g] at t

omit [NumberField F] in
theorem type_iff (al : ∀ p q, (fun b : Dual ℂ F E n => (r ⟨b, 1⟩).val p q) ∈ Algebra.adjoin ℂ {φ | ∃ i t c d, (φ = fun b : Dual ℂ F E n => (b i t).val c d) ∨ φ = fun b => (b i t)⁻¹.val c d})
    (hψ : ∀ i, Algebraic (ψ i) ∧ ∀ τ, ArchimedeanWeilGroup.Diag ((ψ i).inf τ)) {θ l} {μ : _ →* Weil 𝒲 J} (f : IsInf ψ θ l) (g : IsInfMap θ μ) :
    (fun u => (r ⟨(l (toW _ u)).left, μ (toW _ u)⟩).val.trace) ∈ alg ↔
      ∃ p q : Fin m → ℤ, ∀ (w : ArchimedeanLanglandsParameter.W _) (z : ℂ), w.1.val = (z : Quaternion ℝ) → (r ⟨1, μ w⟩).val.trace = ∑ b, z ^ p b * conj z ^ q b := by
  have one (u) : (l (toW _ u)).right = 1 := AlgEquiv.ext fun y => θ.injective (ArchimedeanWeilGroup.WeilToGaloisMap.coe_inj ((complexUnitToQuat u).mul_left_inj.1 ((f.galois _ y).trans
    ((Quaternion.coeComplex_mul u (θ y)).symm.trans ((congrArg _ (mul_comm _ _)).trans (Quaternion.coeComplex_mul (θ y) u))))))
  obtain ⟨α, e⟩ := characters (r.comp (Fn.pair ((l.comp (toW _)).comp (.fst ℂˣ ℂˣ)) ((μ.comp (toW _)).comp (.snd ℂˣ ℂˣ)) fun u =>
    (one _).trans ((one _).symm.trans (Fn.right_inf f g _))))
  replace e (u u') : (r ⟨(l (toW _ u)).left, μ (toW _ u')⟩).val.trace = ∑ b, α b (u, u') := e (u, u')
  have left (i t c d) : (fun u => ((l (toW _ u)).left i t).val c d) ∈ alg := by
    obtain ⟨X, x⟩ := f.entry i t
    exact entries ((hψ i).2 _) (fun u => x (toW _ u) (toW _ u) rfl) ((hψ i).1 _) c d
  have first : (fun u => ∑ b, (α b).comp (.inl ℂˣ ℂˣ) u) ∈ alg := by
    convert sum_mem' fun p => comp_mem (al p p) (fun u => (l (toW _ u)).left) ?_ using 2 with u
    · have t := (e u 1).symm
      rwa [map_one, map_one] at t
    rintro _ ⟨i, t, c, d, rfl | rfl⟩
    · exact left i t c d
    · convert inv_mem (left i t c d) using 2 with u
      rw [map_inv, map_inv, SemidirectProduct.inv_left, one]
      rfl
  choose p hp using integral _ first
  have split (b u u') : α b (u, u') = ch (p b) u * α b (1, u') := by
    rw [← hp]
    exact (congrArg (α b) (Prod.ext (mul_one u).symm (one_mul u').symm)).trans (map_mul (α b) (u, 1) (1, u'))
  have second (u) : (r ⟨1, μ (toW _ u)⟩).val.trace = ∑ b, α b (1, u) := by
    have t := e 1 u
    rwa [map_one, map_one] at t
  refine ⟨fun h => ?_, fun ⟨x, y, h⟩ => ?_⟩
  · choose q hq using integral (fun b => (α b).comp ((MonoidHom.id ℂˣ).prod (.id ℂˣ))) ((funext fun u => e u u) ▸ h)
    refine ⟨fun b => (-p b + q b).1, fun b => (-p b + q b).2, fun w z hz => ?_⟩
    obtain ⟨u, rfl, rfl⟩ : ∃ u : ℂˣ, u = z ∧ toW _ u = w := ⟨.mk0 z fun o => w.1.ne_zero (hz.trans (o ▸ Quaternion.coeComplex_zero)), rfl, Subtype.ext (Units.ext hz.symm)⟩
    refine (second u).trans (Finset.sum_congr rfl fun b _ => .trans ?_ (complexCharacter_add₃ _ _ u).symm)
    rw [← hq, complexCharacter_neg, show (α b).comp ((MonoidHom.id ℂˣ).prod (.id ℂˣ)) u = _ from split b u u, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · choose q hq using integral (fun b => (α b).comp (.inr ℂˣ ℂˣ)) (by
      convert sum_mem' fun b => complexCharacter_mem_algebra (x b, y b) using 2 with u
      exact (second u).symm.trans (h _ u rfl))
    convert sum_mem' fun b => complexCharacter_mem_algebra (p b + q b) using 2 with u
    exact (e u u).trans (Finset.sum_congr rfl fun b _ => by rw [split, complexCharacter_add₃, ← hq]; rfl)
end Side
open Side

theorem s_galois (pl : A_places) (al : St_alg) : St_galois := fun a ε rec L 𝒲 W F _ _ J s E _ _ _ n m r ψ χ rep iso isoχ lift ℓ _ j ι ρ att => by
  have P := pl a ε rec L 𝒲 W F J
  obtain ⟨-, -, -, -, G, -, T⟩ := FunctorialLifts.result a ε rec L F
  have R := (G ℓ m ι).1
  obtain ⟨-, T, -, -, B⟩ := T s E n
  have par := (T ψ iso).1
  have ty {θ l μ} := type_iff (θ := θ) (l := l) (μ := μ) (al a ε rec L 𝒲 W F J s E n m r rep).1 fun i => ⟨(((B ℓ j ι).galois ψ).2 ⟨ρ, att⟩ i).2, (model L (iso i)).1⟩
  obtain ⟨d, un⟩ := model L isoχ
  have fin : ∀ᶠ v : Pl F in cofinite, ∀ c μ w, IsOver v c → IsFinMap a v c μ →
      (r ⟨(toComplex ι.toRingHom (ρ.1 (gal (μ w)))).left, μ w⟩).val.charpoly = ((χ.fin v).ρ w).charpoly := ((B ℓ j ι).satake ρ ψ att).mono fun v sa c μ w o g => by
    obtain ⟨l, N, f⟩ := ((par.fin v).2 c o).1
    obtain ⟨-, -, b, one, hb⟩ := sa c l N o f
    obtain ⟨X, x, -⟩ := lift.1 v c l N μ o f g
    have e : (l w).right = gal (μ w) := AlgEquiv.ext fun z => c.injective ((f.galois w z).trans (g.galois w z).symm)
    exact (conj_form one (e ▸ hb w) (ρ.2 _)).trans (charpoly_eq (x w)).symm
  refine ⟨⟨fun ⟨τ, h⟩ θ μ g => ?_, fun h => ?_⟩, fun τ => ⟨fun h => ⟨h.1, h.2.1, ?_⟩, fun ⟨g, ss, h⟩ => ⟨g, ss, isoχ, ?_⟩⟩⟩
  · obtain ⟨l, f⟩ := (par.inf.2 θ).1
    obtain ⟨X, x⟩ := lift.2 θ l μ f g
    exact (ty f g).1 (sum_mem' fun p => entries (d _) (fun u => x (toW _ u)) ((R.cuspidal τ χ h.1 h.2.1 isoχ h.2.2.2).1 _) p p)
  · refine (R.galois χ isoχ fun τ => ?_).imp fun τ x => ⟨x.1, x.2.1, isoχ, x.2.2⟩
    obtain ⟨θ, rfl⟩ := par.inf.1 τ
    obtain ⟨l, f⟩ := (par.inf.2 θ).1
    obtain ⟨μ, g⟩ := (P.inf θ).1
    obtain ⟨X, x⟩ := lift.2 θ l μ f g
    exact of_trace (d _) (fun u => x (toW _ u)) ((ty f g).2 (h θ μ g))
  · filter_upwards [fin, weil_charpoly L h] with v x y c μ w o g _ using (y c _ w o (g.galois w)).trans (x c μ w o g).symm
  · obtain ⟨χ', i, b, fr, ev⟩ := R.automorphic τ g ss
    refine ⟨b, ?_, ev⟩
    filter_upwards [fin, weil_charpoly L ⟨g, ss, i, b, fr, ev⟩, h, fr, un] with v x y z t u
    obtain ⟨c, o⟩ := (par.fin v).1
    obtain ⟨μ, g⟩ := (P.fin v c o).1
    exact ⟨u, fun w dw => by rw [← x c μ w o g, ← z c μ w o g dw, y c _ w o (g.galois w), t.2 w dw]⟩

end SectionsAndComplements.Close.Gr
