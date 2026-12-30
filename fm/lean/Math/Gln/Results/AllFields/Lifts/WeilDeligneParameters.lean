import Gln.Results.AllFields.Lifts.Defs
import Gln.Results.AllFields.Lifts.LocalFields

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.FinitePlaceParameters
open MainClauses.ArithmeticGeometry
open FunctorialOperations (su2ToGL2 IsAlgebraic st_alg)
open LocalLanglandsTheory (SU2)
open RamanujanSelberg (Pl)
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (nrm)

theorem between {n : ℕ} {P Q Q' : Matrix (Fin n) (Fin n) ℂ} {X X' : GL (Fin n) ℂ} (h : P * X.val = X.val * Q) (h' : P * X'.val = X'.val * Q') :
    Q' * (X'⁻¹ * X).val = (X'⁻¹ * X).val * Q := by
  have : Q' * X'⁻¹.val = X'⁻¹.val * P := by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, h', Units.inv_mul_cancel_left]
  rw [Units.val_mul, mul_assoc, ← h, ← mul_assoc, ← mul_assoc, this]

theorem shift {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ} {Q X Y : GL (Fin n) ℂ} (h : P * X.val = X.val * Q.val) : P * (X * Y⁻¹).val = (X * Y⁻¹).val * (Y * Q * Y⁻¹).val := by
  rw [← Units.val_mul, show X * Y⁻¹ * (Y * Q * Y⁻¹) = X * Q * Y⁻¹ by group, Units.val_mul, Units.val_mul, Units.val_mul, ← mul_assoc, h]

@[reducible] def action (F K : Type) [Field F] [Field K] [Algebra F K] : MulAction (Γ F) (Emb F K) where
  smul := act
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ}
  (ψ : ∀ i, Fam (E i) (n i)) {v : Pl F} (ι : AlgebraicClosure F →+* (lf v).Kb) (Λ : (lf v).W × SU2 →* LGroup ℂ F E n)
  (a : ∀ i, Emb F (E i) → GL (Fin 2) ℂ →* GL (Fin (n i)) ℂ)

def Through {i} (t : Emb F (E i)) {u : Pl (E i)} (e : LocalCorrespondence.Ext (lf v) (lf u)) : Prop := ∀ y : E i, e.b (ι (t y)) = algebraMap (lf u).K _ (algebraMap (E i) _ y)
variable (E) in
def Places : Prop := ∀ i (t : Emb F (E i)), ∃ (u : Pl (E i)) (e : LocalCorrespondence.Ext (lf v) (lf u)), Through ι t e ∧ ∀ w : (lf v).W, (∀ y, w.1.1 (ι (t y)) = ι (t y)) → ∃ w', e.Im w' w
def Entries : Prop := ∀ i (t : Emb F (E i)) (u : Pl (E i)) (e : LocalCorrespondence.Ext (lf v) (lf u)), Through ι t e → ∃ μ, IsJacobsonMorozovForm (nrm (1 / 2)) ((ψ i).fin u).ρ ((ψ i).fin u).N μ ∧
  ∀ w' w, e.Im w' w → nrm (1 / 2) w = nrm (1 / 2) w' ∧ ∀ c, μ (w', c) = (Λ (w, c)).left i t
def inc : GL (Fin 2) ℂ →* LGroup ℂ F E n :=
  .mk' (fun c => ⟨fun i t => a i t c, 1⟩) fun c d => SemidirectProduct.ext (funext₂ fun i t => map_mul (a i t) c d) (mul_one _).symm
structure Built (l : (lf v).W →* LGroup ℂ F E n) (N : ∀ i, Emb F (E i) → LocalCorrespondence.Mat (n i)) : Prop where
  isFin : IsFin ψ v ι l N
  alg (i t) : IsAlgebraic (a i t)
  su (c) : inc a (su2ToGL2 c) = Λ (1, c)
  eq (w) : l w = inc a (dg (half _ w)) * Λ (w, 1)
  exp (z : ℂ) (i t) : (a i t (un z)).val = NormedSpace.exp (z • N i t)

variable {ψ ι Λ a}

theorem unique (P : Places E ι) {l N l' N'} (h : IsFin ψ v ι l N) (h' : IsFin ψ v ι l' N') :
    ∃ a : LGroup ℂ F E n, a.right = 1 ∧ (∀ w, l' w = a * l w * a⁻¹) ∧ ∀ i t, N' i t * (a.left i t).val = (a.left i t).val * N i t := by
  have r (w) : (l' w).right = (l w).right := AlgEquiv.ext fun z => ι.injective ((h'.galois w z).trans (h.galois w z).symm)
  choose a sh ha using fun i => @cocycle _ _ _ _ _ _ _ (action F (E i)) (SemidirectProduct.rightHom.comp l) (fun g x => (l g).left i x) (fun g x => (l' g).left i x)
    (fun x α => N' i x * α.val = α.val * N i x) (fun g g' x => congrArg (fun b : LGroup ℂ F E n => b.left i x) (map_mul l g g'))
    (fun g g' x => (congrArg (fun b : LGroup ℂ F E n => b.left i x) (map_mul l' g g')).trans (congrArg (fun γ => (l' g).left i x * (l' g').left i (act γ⁻¹ x)) (r g))) fun t => by
      obtain ⟨u, e, th, sur⟩ := P i t
      obtain ⟨X, a, b⟩ := h.entry i t u e th
      obtain ⟨X', a', b'⟩ := h'.entry i t u e th
      refine ⟨X'⁻¹ * X, between a a', fun g fix => ?_⟩
      obtain ⟨w', im⟩ := sur g fun y => (h.galois g _).symm.trans (congrArg ι (DFunLike.congr_fun fix y))
      exact eq_mul_inv_of_mul_eq (Units.ext (between (b w' g im) (b' w' g im)))
  refine ⟨⟨a, 1⟩, rfl, fun g => eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext₂ fun i x => (congrArg (fun γ => (l' g).left i x * a i (act γ⁻¹ x)) (r g)).trans (ha i g x))
    ((mul_one _).trans ((r g).trans (one_mul _).symm))), fun i t => ?_⟩
  obtain ⟨y, α, q, e⟩ := sh i t
  have m := h'.monodromy y i t
  rw [r] at m
  show N' i t * (a i t).val = (a i t).val * N i t
  rw [e]
  exact carry (nrm_ne y) (h.monodromy y i t) m q

theorem build (P : Places E ι) (En : Entries ψ ι Λ) (gal : ∀ g z, ι ((Λ g).right z) = g.1.1.1 (ι z)) : ∃ a l N, Built ψ ι Λ a l N := by
  choose u e th _ using P
  choose μ jm im using fun i t => En i t (u i t) (e i t) (th i t)
  choose a alg ha₀ using fun i t => (jm i t).1
  have ha (i t c) : a i t (su2ToGL2 c) = (Λ (1, c)).left i t := (ha₀ i t c).trans ((im i t 1 1 fun _ => rfl).2 c)
  choose X hX using fun i t => (jm i t).2
  have su' (c) : inc a (su2ToGL2 c) = Λ (1, c) := SemidirectProduct.ext (funext₂ fun i t => ha i t c) (AlgEquiv.ext fun z => ι.injective (gal (1, c) z).symm)
  have comm (w) {c : GL (Fin 2) ℂ} (hc : c.val.det = 1) : inc a c * Λ (w, 1) = Λ (w, 1) * inc a c :=
    SemidirectProduct.ext (funext₂ fun i t => eq_mul_inv_iff_mul_eq.1 (dense (alg i t) (st_alg.comp _ _ _ _ _ (alg i (act (Λ (w, 1)).right⁻¹ t)) (alg_conj ((Λ (w, 1)).left i t)))
      (fun d => eq_mul_inv_of_mul_eq (congrArg (fun b : LGroup ℂ F E n => b.left i t) (show inc a (su2ToGL2 d) * Λ (w, 1) = Λ (w, 1) * inc a (su2ToGL2 d) by
        rw [su', ← map_mul, ← map_mul]
        exact congrArg Λ (by simp)))) hc)) ((one_mul _).trans (mul_one _).symm)
  let l : (lf v).W →* LGroup ℂ F E n := .mk' (fun w => inc a (dg (half _ w)) * Λ (w, 1)) fun w w' => by
    beta_reduce
    rw [map_mul, map_mul, map_mul, show (w * w', (1 : SU2)) = (w, 1) * (w', 1) by simp, map_mul, mul_assoc, mul_assoc, ← mul_assoc (Λ (w, 1)) (inc a _), ← comm w (det_diagonalTorus_eq_one _), mul_assoc]
  obtain ⟨N, ex⟩ : ∃ N : ∀ i, Emb F (E i) → LocalCorrespondence.Mat (n i), ∀ (z : ℂ) i t, (a i t (un z)).val = NormedSpace.exp (z • N i t) :=
    ⟨fun i t => (X i t)⁻¹.val * (((ψ i).fin (u i t)).N * (X i t).val), fun z i t =>
      (Units.mul_right_inj (X i t)).1 (((hX i t (a i t) (alg i t) (ha₀ i t)).2 z).symm.trans (exp_comm (Units.mul_inv_cancel_left _ _).symm z))⟩
  refine ⟨a, l, N, ⟨fun w z => gal (w, 1) z, fun w i t => ?_, fun i t u e th => ?_⟩, alg, su', fun _ => rfl, ex⟩
  · have key (z : ℂ) : l w * inc a (un z) = inc a (un (z * (half _ w * half _ w))) * l w := by
      show inc a _ * Λ _ * _ = _ * (inc a _ * Λ _)
      rw [mul_assoc, ← comm w (det_unipotent_eq_one₃ z), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, diagonalTorus_mul_unipotent]
    refine (of_exp fun z => ?_).symm.trans (smul_mul_assoc _ _ _)
    rw [smul_smul, ← half_sq, ← ex, ← ex]
    exact (congrArg (fun b : LGroup ℂ F E n => (b.left i t).val) (key z)).symm
  · obtain ⟨μ', ⟨-, X', h⟩, im'⟩ := En i t u e th
    obtain ⟨p, q⟩ := h (a i t) (alg i t) fun c => (ha i t c).trans ((im' 1 1 fun _ => rfl).2 c).symm
    refine ⟨X', of_exp fun z => (q z).trans (by rw [ex]), fun w' w m => ?_⟩
    have := p w' (half _ w) (im' w' w m).1
    rw [(im' w' w m).2] at this
    exact this

theorem lift {l N} (P : Places E ι) (B : Built ψ ι Λ a l N) {m : ℕ} {r : LGroup ℂ F E n →* GL (Fin m) ℂ} (hr : IsAlgebraicLRepresentation r) {V : LocalCorrespondence.WD (lf v) m}
    (J : IsJacobsonMorozovForm (nrm (1 / 2)) V.ρ V.N fun g => r (Λ g)) {l' N'} (h : IsFin ψ v ι l' N') : ∃ X : GL (Fin m) ℂ, (∀ w, V.ρ w * X.val = X.val * (r (l' w)).val) ∧
      ∀ (c : ℂ) (b : Dual ℂ F E n), (∀ i t, (b i t).val = NormedSpace.exp (c • N' i t)) → NormedSpace.exp (c • V.N) * X.val = X.val * (r ⟨b, 1⟩).val := by
  have alg : IsAlgebraic (r.comp (inc a)) := fun p q => by
    refine Algebra.adjoin_induction (p := fun f _ => (fun c => f fun i t => a i t c) ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin 2)) ?_ SatoTateMaximalCompact.ZariskiClosure.const_mem
      (fun _ _ _ _ => SatoTateMaximalCompact.ZariskiClosure.add_mem') (fun _ _ _ _ => SatoTateMaximalCompact.ZariskiClosure.mul_mem') (hr.2 p q)
    rintro _ ⟨i, t, b, c, rfl | rfl⟩
    · exact B.alg i t b c
    · simpa only [map_inv] using SatoTateMaximalCompact.ZariskiClosure.inv _ (B.alg i t b c)
  obtain ⟨g, one, hl, hN⟩ := unique P B.isFin h
  obtain ⟨-, X, hX⟩ := J
  obtain ⟨p, q⟩ := hX _ alg fun c => congrArg r (B.su c)
  refine ⟨X * (r g)⁻¹, fun w => ?_, fun c b hb => ?_⟩
  · rw [hl, map_mul, map_mul, map_inv]
    refine shift ?_
    rw [B.eq, map_mul]
    exact p w _ rfl
  · have e : ⟨b, 1⟩ = g * inc a (un c) * g⁻¹ := eq_mul_inv_of_mul_eq (SemidirectProduct.ext (funext₂ fun i t => Units.ext (by
      show (b i t).val * (g.left i t).val = (g.left i t).val * (a i (act g.right⁻¹ t) (un c)).val
      rw [one, hb, B.exp]
      exact exp_comm (hN i t) c)) ((one_mul _).trans (mul_one _).symm))
    rw [e, map_mul, map_mul, map_inv]
    exact shift (q c)

theorem unramified {l N} (P : Places E ι) (B : Built ψ ι Λ a l N) (one : ∀ c, Λ (1, c) = 1) {l' N'} (h : IsFin ψ v ι l' N') : N' = 0 ∧ IsConjugate l' fun w => Λ (w, 1) := by
  have triv (i t) {c : GL (Fin 2) ℂ} (hc : c.val.det = 1) : a i t c = 1 :=
    dense (b := 1) (B.alg i t) (fun _ _ => SatoTateMaximalCompact.ZariskiClosure.const_mem _) (fun d => congrArg (fun b : LGroup ℂ F E n => b.left i t) ((B.su d).trans (one d))) hc
  obtain ⟨g, g1, hl, hN⟩ := unique P h B.isFin
  refine ⟨funext₂ fun i t => (Units.mul_right_inj (g.left i t)).1 ?_, g, g1, fun w => ?_⟩
  · have : N i t = 0 := FunctorialOperations.Local.eq_of_exp fun z => by rw [← B.exp, triv i t (det_unipotent_eq_one₃ z), smul_zero, NormedSpace.exp_zero, Units.val_one]
    rw [← hN, this]
    exact (zero_mul _).trans (mul_zero _).symm
  · rw [← hl, B.eq, show inc a (dg (half _ w)) = 1 from SemidirectProduct.ext (funext₂ fun i t => triv i t (det_diagonalTorus_eq_one _)) rfl, one_mul]

end SectionsAndComplements.Close.FunctorialLifts.FinitePlaceParameters
