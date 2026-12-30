import Gln.Results.AllFields.Lifts.Operations
import Gln.Results.AllFields.Lifts.QuadraticExtensions
import Gln.Results.AllFields.BlockLifts.Main

set_option autoImplicit false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model
open CharactersWithLocalConditions (Fld Gal)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam Rep)
open CompletedLFunctionResults (Aux InverseLocalLFactor₂ InfiniteLFactorInv)
open AutomorphicTensorProduct (Isob cf)
open BaseChangeAndInduction (cjI)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n m : ℕ} {f k : Fld} [NumberField f] [NumberField k] {σ : f ≃+* F} {σ' : k ≃+* K}
  {ψ ψ' : Fam K n} {B : Isob k} {e : ℤˣ} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}

omit [NumberField F] [NumberField K] in
theorem asai_trace {r r' : LGroup ℂ F (fun _ : Fin 1 => K) (fun _ => n) →* GL (Fin m) ℂ} (h : IsAsai r 0 e) (h' : IsAsai r' 0 e) (g) : (r g).val.trace = (r' g).val.trace := by
  obtain ⟨i, h⟩ := h
  obtain ⟨i', h'⟩ := h'
  refine Fintype.sum_equiv (i.symm.trans i') _ _ fun x => ?_
  have := (h g (i.symm x) (i.symm x)).trans (h' g _ _).symm
  rwa [i.apply_symm_apply] at this

variable (L : LocalCorrespondence.IsLocalLanglandsData a ε rec)
include L

theorem has_moved (h : Has σ' ψ B) (t : k ≃+* k) : Has (t.trans σ') ψ (cjI t B) := by
  have p := (DescentOverNumberFields.has_conjugate L (t.trans σ') σ' ψ B).1 h
  rwa [show (t.trans σ').trans σ'.symm = t from RingEquiv.ext fun y => σ'.symm_apply_apply _] at p

theorem moved_has (h : Has σ' ψ B) {θ : K ≃+* K} {t : k ≃+* k} (c : ∀ y, θ (σ' (t y)) = σ' y) (χ) : IsMoved θ ψ χ ↔ Has σ' χ (cjI t B) := by
  obtain rfl : θ = σ'.symm.trans (t.symm.trans σ') := RingEquiv.ext fun y => by
    have := c (t.symm (σ'.symm y))
    rwa [t.apply_symm_apply, σ'.apply_symm_apply] at this
  exact moved_iff L h t χ

theorem moved (I : Isobaric rec ψ .univ) (θ : K ≃+* K) :
    One (IsMoved θ ψ) ∧ ∀ ψ' u, IsMoved θ ψ ψ' → (Isobaric rec ψ u → Isobaric rec ψ' u) ∧ (ψ.Cuspidal rec → ψ'.Cuspidal rec) := by
  obtain ⟨k, _, σ, B, h, -⟩ := model L I
  have M := moved_has L h (θ := θ) (t := σ.trans (θ.symm.trans σ.symm)) fun y => (congrArg θ (σ.apply_symm_apply _)).trans (θ.apply_symm_apply _)
  have p := has_moved L h (σ.trans (θ.symm.trans σ.symm))
  exact ⟨one_of_has L (has_rank L p) M, fun χ u c => ⟨fun J => (isobaric_iff L ((M χ).1 c) u).2 ((isobaric_iff L p u).1 J),
    fun J => (cuspidal_iff L ((M χ).1 c)).2 ((cuspidal_iff L p).1 J)⟩⟩

theorem single (h : Has σ' ψ B) {π : Rep K n} (c : π.Cuspidal) (p : π.Rec rec ψ) : ∃ π₀, Carries σ' π₀ π ∧ B = {cf π₀ c.1} :=
  (((forms L σ').bijection n).2 π c).exists.imp fun π₀ d => ⟨d, has_unique h ((((forms L σ').cuspidal n c.1 π₀ π d).parameters ψ).1 p)⟩

theorem isobaric_single_of_cuspidal {π : Rep K n} (c : π.Cuspidal) (p : π.Rec rec ψ) (I : Isobaric rec ψ {0}) : ψ.IsIsobaricSum rec (fun _ : Fin 1 => π) 0 := by
  obtain ⟨k, _, σ, B, h, x⟩ := model L I
  obtain ⟨π₀, d, rfl⟩ := single L h c p
  obtain ⟨y, rfl, w⟩ := x _ (Multiset.mem_singleton_self _)
  refine ⟨((forms L σ).sums 1 (fun _ => n) (fun _ => c.1) (fun _ => π₀) _ n ψ fun _ => d).2 ?_, fun _ => (((forms L σ).cuspidal n c.1 π₀ π d).exponent 0).2 w⟩
  rwa [Fin.sum_univ_one]

theorem count_poles {φ : Fam K m} {Z : Fam K (n * m)} {π : Rep K n} {π' : Rep K m} (c : π.Cuspidal) (p : π.Rec rec ψ) (I : Isobaric rec ψ {0})
    (c' : π'.Cuspidal) (p' : π'.Rec rec φ) (I' : Isobaric rec φ {0}) (t : ψ.IsTensorFamily φ Z) {T} (P : HasPoles ε Z T) (τ : ℝ) : T.count τ = if CompletedLFunctionResults.Contra π π' τ then 1 else 0 := by
  obtain ⟨J, T', R, q⟩ := (((models.2.2.2.2 a ε rec L).2 K).2.2.1 n 1 _ _ ψ one_pos (isobaric_single_of_cuspidal L c p I)).2 m 1 _ _ φ Z one_pos (isobaric_single_of_cuspidal L c' p' I') t
  obtain rfl : T = T' := ((operations L K).riemann _ Z J).unique P ((ite_eq_right (Nat.mul_pos c.1 c'.1).ne').mpr R)
  rw [q]
  split_ifs with z <;> simp [z]

variable (R : A_representations) (G : A_charts)
include R

theorem asai_holomorphic (he : e = 1 ∨ Module.finrank F K = 2) {r : LGroup ℂ F (fun _ : Fin 1 => K) (fun _ => n) →* GL (Fin m) ℂ} (h : IsAsai r 0 e) : IsHolomorphic r :=
  have R : Representations F (fun _ : Fin 1 => K) fun _ => n := R a ε rec L F 1 _ _
  (R.algebraic m r).1.1 ((R.asai 0 e he).2 m r h).2.1

include G

theorem asai_congr (I : Isobaric rec ψ .univ) (he : e = 1 ∨ Module.finrank F K = 2) {r r' : LGroup ℂ F (fun _ : Fin 1 => K) (fun _ => n) →* GL (Fin m) ℂ}
    (h : IsAsai r 0 e) (h' : IsAsai r' 0 e) {χ} (l : IsFunctorialLift r (fun _ => ψ) χ) : IsFunctorialLift r' (fun _ => ψ) χ := by
  obtain ⟨⟨C⟩, G⟩ : Charts F (fun _ : Fin 1 => K) fun _ => n := G a ε rec L F 1 _ _
  choose A p _ using fun i => has_of L (C.τ i) I
  obtain ⟨S⟩ := (((BlockLifts.result.2.1 C.k 1 C.K C.le).2 A).1 fun _ => n).2 fun i => has_rank L (p i)
  have t := asai_trace h' h
  obtain ⟨Y, y, q⟩ := ((G C m r).2 _ A S χ (asai_holomorphic L R he h) p).1 l
  exact ((G C m r').2 _ A S χ (asai_holomorphic L R he h') p).2
    ⟨Y, y, fun j => ⟨fun v g => (t _).trans ((q j).1 v g), fun w u => (t _).trans ((q j).2.1 w u), fun w u => (t _).trans ((q j).2.2 w u)⟩⟩

theorem asai_lifts (H : LiftsReduction) (I : Isobaric rec ψ .univ) (he : e = 1 ∨ Module.finrank F K = 2) (m : ℕ) :
    (m = n ^ Module.finrank F K → One (F := F) (m := m) (IsAsaiLift e ψ)) ∧ ∀ χ : Fam F m, IsAsaiLift e ψ χ →
      m = n ^ Module.finrank F K ∧ Isobaric rec χ .univ ∧ ∀ x : ℝ, Isobaric rec ψ {x} → Isobaric rec χ {Module.finrank F K * x} := by
  have R' : Representations F (fun _ : Fin 1 => K) fun _ => n := R a ε rec L F 1 _ _
  have H : HolomorphicFunctoriality rec F (fun _ : Fin 1 => K) fun _ => n := H a ε rec L F 1 _ _
  have H := (H (fun _ => ψ) fun _ => I).2
  refine ⟨?_, fun χ ⟨r, h, l⟩ => ?_⟩
  · rintro rfl
    obtain ⟨r, h⟩ := (R'.asai 0 e he).1
    exact (H _ r (asai_holomorphic L R he h)).1.imp fun χ q χ' => .trans ⟨fun ⟨_, h', l⟩ => asai_congr L R G I he h' h l, fun l => ⟨r, h, l⟩⟩ (q χ')
  · obtain ⟨d, -, z⟩ := (R'.asai 0 e he).2 m r h
    have q := (H m r (asai_holomorphic L R he h)).2 χ
    exact ⟨d, (q.1.1 l).1, fun x J => (q.2.2 l).1 (fun _ => x) _ (fun _ => J) (z _)⟩

variable (ch : St_chart) (on : St_chartOn) {h : f ≤ k} (c : ∀ y, σ' (AutomorphicRepresentationsGL.incl h y) = algebraMap F K (σ y)) (b : Has σ' ψ B) (u : AutomorphicTensorProduct.Unit B)
include ch on c b u

theorem asai_model (he : e = 1 ∨ Module.finrank F K = 2) {χ : Fam F m} (l : IsAsaiLift e ψ χ) : ∃ Y, Has σ χ Y ∧ LGroupGaloisRepresentations.IsAsaiLift f e B 0 Y := by
  obtain rfl := has_rank L b
  obtain ⟨r, s, l⟩ := l
  obtain ⟨J, lies, Φ, right, left, -⟩ := on a ε rec L F 1 (fun _ => K) (fun _ => AutomorphicTensorProduct.rank B) f σ (fun _ => k) (fun _ => h) (fun _ => σ') fun _ => c
  let C : Chart F (fun _ : Fin 1 => K) fun _ => AutomorphicTensorProduct.rank B := ⟨f, σ, J, lies, fun _ => k, fun _ => h, fun _ => σ', fun _ => c, Φ, right, left⟩
  have G : Charts F (fun _ : Fin 1 => K) fun _ => AutomorphicTensorProduct.rank B := G a ε rec L F 1 _ _
  have b₀ : Has σ' ψ (B.map (normTwist (0 : ℝ))) := by rwa [twist_zero]
  obtain ⟨Y, y, q⟩ := ((G.2 C m r).2 (fun _ => ψ) (fun _ => B.map (normTwist (0 : ℝ))) ⟨1, fun i => i, fun _ => B, fun _ => 0,
    (BlockLifts.result.2.1 f 1 (fun _ => k) fun _ => h).1 (fun _ => B) (fun _ => 0) fun _ => u, .id _, BlockLifts.block_id⟩ χ (asai_holomorphic L R he s) fun _ => b₀).1 l
  exact ⟨Y, y, m, r.comp Φ.toMonoidHom, (((((ch a ε rec L F 1 (fun _ => K) fun _ => AutomorphicTensorProduct.rank B).2.2 C).2.2 m r).2.2 0).2 e he).1 s, fun j => q j⟩

theorem asai_data {θ : K ≃ₐ[F] K} {Z} {Y : ℤˣ → Fam F m} (d : Module.finrank F K = 2) (ne : θ ≠ 1) (mv : IsMoved θ.toRingEquiv ψ ψ') (t : ψ.IsTensorFamily ψ' Z) (l : ∀ e, IsAsaiLift e ψ (Y e))
    {s} (hs : s ∈ Gal f) (ns : s ∉ Gal k) : ∃ (θ₀ η Z₀ : _) (Y₀ : ℤˣ → Isob f), AutomorphicRepresentationsGL.CycExt f k 2 s θ₀ η ∧ Has σ' Z Z₀ ∧ AutomorphicTensorProduct.Unit Z₀ ∧ FunctorialOperations.IsProduct B (cjI θ₀ B) Z₀ ∧
      (∀ e, Has σ (Y e) (Y₀ e)) ∧ (∀ e, LGroupGaloisRepresentations.IsAsaiLift f e B 0 (Y₀ e)) ∧ ∀ e, AutomorphicTensorProduct.Unit (Y₀ e) := by
  obtain ⟨θ₀, η, C⟩ := Quadratic.cyclic h ((degree h σ σ').trans d) hs ns
  obtain ⟨Z₀, z, q⟩ := (tensor_iff_exists_isProduct L b ((moved_has L b (θ := θ.toRingEquiv) (Quadratic.inverse d C c ne) ψ').1 mv) Z).1 t
  choose Y₀ y y' using fun e => asai_model L R G ch on c b u (.inr d) (l e)
  exact ⟨θ₀, η, Z₀, Y₀, C, z, ((((products k B).1 _).2 _).2 q).2 u ((isobaric_zero L (has_moved L b θ₀)).1 ((isobaric_zero L b).2 u)), q, y, y',
    fun e => LGroupGaloisRepresentations.Quadratic.unit C exactLifts.2.2.2.2.2.2.1 lGroups.2.2.2.2.1 lGroups.2.2.2.2.2.1 u (y' e)⟩

end SectionsAndComplements.Close.FunctorialLifts.LiftsAlongModels

open SectionsAndComplements.Close.FunctorialLifts LiftsAlongModels MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model in
theorem SectionsAndComplements.Close.FunctorialLifts.a_asai : A_models → A_operations → St_chart → St_chartOn → A_representations → A_charts → LiftsReduction → A_asai := by
  intro _ _ ch on R G H a ε rec L F _ _ K _ _ _ n ψ I
  refine ⟨fun e he => asai_lifts L R G H I he, moved L I, fun θ ψ' Z Y d ne U mv t l => ?_⟩
  have As : LGroupGaloisRepresentations.AsaiLifts := lGroups.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨f, k, _, _, h, σ, σ', c⟩ := inputs.models.2.1 F K
  obtain ⟨B, b, -⟩ := has_of L σ' I
  have u := (isobaric_zero L b).1 U
  obtain ⟨s, hs, ns⟩ := Quadratic.exists_generator h ((degree h σ σ').trans d)
  obtain ⟨θ₀, η, Z₀, Y₀, C, z, uz, q, y, y', uy⟩ := asai_data L R G ch on c b u d ne mv t l hs ns
  obtain ⟨-, bc, ind, -, -, ep, po, -⟩ := (As f k s θ₀ η C).2 B Z₀ Y₀ u q y'
  obtain ⟨fin, -, inf, -⟩ := transfers_holds.2.2.2.2.1 f k h Z₀ _ ind
  refine ⟨fun e => res_of inputs c (y e) z (bc e), fun W => (ind_iff L c z W).trans (.trans ?_ (LiftsAlongModels.sum_iff y W).symm), fun X X' => ⟨fun v x => ?_, ?_, ?_⟩, fun T p => ?_⟩
  · rw [Quadratic.sum_units]
    exact ⟨fun ⟨_, w, i⟩ => (transfers_holds.2.2.2.1 f k h Z₀).1.unique i ind ▸ w, fun w => ⟨_, w, ind⟩⟩
  · rw [((locals L (y 1)).finite X v).1, ((locals L (y (-1))).finite X v).1, ← LGroupGaloisRepresentations.Quadratic.localLFactorInv_add_eq_mul, ((fin _).2 x).1, ← finprod_mem_finset_eq_prod, ← finprod_comp_equiv (AutomorphicRepresentationsGL.plE σ')]
    exact finprod_congr fun w => finprod_congr_Prop (propext ((WeilDeligneDictionary.GlobalInductionFinitePlace.under_iff h σ σ' c v w).trans ((fin _).1 _).symm)) fun _ => congrFun ((locals L z).finite X' w).1 x
  · rw [((locals L (y 1)).infinite X).1, ((locals L (y (-1))).infinite X).1, ((locals L z).infinite X').1, ← inf, LGroupGaloisRepresentations.Quadratic.linvInf_add]
  · rw [((globals L (y 1)).1 (uy 1)).1, ((globals L (y (-1))).1 (uy (-1))).1, ((globals L z).1 uz).1, ep]
  · have P : HasPoles ε Z (T 1 + T (-1)) := (poles_iff L z uz _).2
      ((congrArg₂ (· + ·) ((poles_iff L (y 1) (uy 1) _).1 (p 1)) ((poles_iff L (y (-1)) (uy (-1)) _).1 (p (-1)))).trans po.symm)
    refine ⟨P, fun π π' x r x' r' => ⟨fun τ => (Multiset.count_add ..).symm.trans (count_poles L x r U x' r' (((moved L I _).2 ψ' _ mv).1 U) t P τ),
      fun f k _ _ h σ σ' B D φ g e c b hD hφ cp hs ns => ?_⟩⟩
    have u := (isobaric_zero L b).1 U
    obtain ⟨θ₀, η, Z₀, Y₀, C, -, -, q, y, y', uy⟩ := asai_data L R G ch on c b u d ne mv t l hs ns
    obtain ⟨π₀, -, o⟩ := single L b x r
    rw [(poles_iff L (y e) (uy e) _).1 (p e)]
    exact (((As f k _ θ₀ η C).2 B Z₀ Y₀ u q y').2.2.2.2.2.2.2.2 _ o).2 D hD n φ g e hφ cp rfl
