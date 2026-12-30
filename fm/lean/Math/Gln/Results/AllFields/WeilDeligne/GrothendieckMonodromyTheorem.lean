import Gln.Results.AllFields.WeilDeligne.GrothendieckFrobeniusChange
import Gln.Results.AllFields.WeilDeligne.BlockRepresentation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix Topology Filter

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry FunctorialLifts
open RamanujanSelberg (Pl)
open LocalCorrespondence (lf)
open LocalCorrespondence.LF (deg)
open IsNilpotent (exp)

namespace GrothendieckMonodromyTheorem
variable {F : Type} [Field F] [NumberField F] {s : ℕ} {E : Fin s → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] {n : Fin s → ℕ} {ℓ : ℕ} [Fact ℓ.Prime]
  (ρ : Admissible (PadicAlgCl ℓ) F E n) {v : Pl F} (c : AlgebraicClosure F →+* (lf v).Kb)
  (l : (lf v).W →* LGroup (PadicAlgCl ℓ) F E n) (N : ∀ i, Emb F (E i) → Matrix (Fin (n i)) (Fin (n i)) (PadicAlgCl ℓ)) (T : (lf v).W → PadicAlgCl ℓ)

structure Data : Prop where
  tame : Tame T
  galois (w z) : c ((l w).right z) = w.1.1 (c z)
  nil (i t) : IsNilpotent (N i t)
  rel (w i t) : ((l w).left i t).val * N i (act (l w).right⁻¹ t) = ((lf v).q : PadicAlgCl ℓ) ^ deg w • (N i t * ((l w).left i t).val)
  smooth (i t) : {w | (l w).left i t = 1} ∈ 𝓝 1
  eq (w i t) : ((ρ.1 (l w).right).left i t).val = ((l w).left i t).val * exp (T w • N i (act (l w).right⁻¹ t))

variable {ρ c}

theorem exists_data (away : (ℓ : 𝓞 F) ∉ v.asIdeal) (cont : Continuous fun g => (ρ.1 g).left) (o : IsOver v c) :
    ∃ l N T Φ, Data ρ c l N T ∧ deg Φ = -1 ∧ ∀ (k : ℤ) g, deg g = 0 → T (Φ ^ k * g) = T g := by
  obtain ⟨d, S, P, Q, one, h, cS⟩ := exists_blocks (PadicAlgCl ℓ) F E n
  obtain ⟨φ, cφ, res⟩ := Place.LocalGaloisReading.restrict c o
  obtain ⟨V, Φ, t, dΦ, add, ct, ⟨a, da, ne⟩, eq⟩ := (((Place.result.1 F).2.2 ℓ).2 d _ (cS ρ cont)).away v ((S.comp ρ.1).comp φ)
    ⟨c, o, fun s g e => congrArg (S.comp ρ.1) (AlgEquiv.ext fun z => c.injective ((res s z).trans (e z).symm))⟩ away
  let π := φ.comp (gal (lf v))
  let T (w) := t (Φ ^ deg w * w)
  have hT (k : ℤ) (g) (z : deg g = 0) : T (Φ ^ k * g) = t g := congrArg t (by rw [deg_mul, deg_zpow, dΦ, z]; group)
  have hT₀ (g) (z : deg g = 0) : T g = t g := by simpa using hT 0 g z
  have tame : Tame T := ⟨fun a b p q => by rw [hT₀ a p, hT₀ b q, hT₀ _ (by rw [deg_mul, p, q, add_zero]), add a b p q], ct.congr hT₀, a, da, (hT₀ a da).trans_ne ne⟩
  have eq (w) : (S (ρ.1 (π w))).val = V.ρ w * exp (T w • V.N) := by
    have := eq (-deg w) (Φ ^ deg w * w) (by rw [deg_mul, deg_zpow, dΦ]; ring)
    rwa [← mul_assoc, ← _root_.zpow_add, neg_add_cancel, _root_.zpow_zero, one_mul] at this
  have near (i) (t : Emb F (E i)) : {w | V.ρ w = 1 ∧ act (π w)⁻¹ t = t} ∈ 𝓝 1 := inter_mem (V.smooth.mem_nhds V.ρ.map_one)
    ((((locallyConstant t).comp_continuous (cφ.comp continuous_gal)).isOpen_fiber t).mem_nhds (congrArg (act ·⁻¹ t) π.map_one))
  have cancel {i t} {A B : Matrix (Fin (n i)) (Fin (n i)) (PadicAlgCl ℓ)} (e : A * P i t = B * P i t) : A = B := by
    simpa only [Matrix.mul_assoc, one, Matrix.mul_one] using congrArg (· * Q i t) e
  have block (i t) : ∃ M, M * P i t = P i t * V.N := by
    obtain ⟨m, pos, triv, fix⟩ := exists_pow (near i t) da
    obtain ⟨p, q⟩ := h (ρ.1 (π (a ^ m))) i t
    rw [ρ.2, fix, eq, triv, one_mul] at p q
    have comm := Proper.commute_of_commute_exp (P := Q i t * P i t) (V.nil.smul (T (a ^ m))) (show _ * _ = _ * _ by
      rw [Matrix.mul_assoc, p, ← Matrix.mul_assoc, ← q, Matrix.mul_assoc])
    have comm := (Commute.smul_right_iff₀ (tame.ne_pow da ((hT₀ a da).trans_ne ne) pos)).1 comm
    exact ⟨P i t * V.N * Q i t, by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← comm.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, one, Matrix.one_mul]⟩
  choose N hN using block
  have nil (i t) : IsNilpotent (N i t) := V.nil.imp fun k z => cancel (by rw [ReciprocityAllWeights.WeightMonodromy₂.pow_comm (hN i t), z, Matrix.zero_mul, Matrix.mul_zero])
  let L (w i t) := (ρ.1 (π w)).left i t * (unit ((nil i (act (π w)⁻¹ t)).smul (T w)))⁻¹
  have hL (w i t) : (L w i t).val * P i (act (π w)⁻¹ t) = P i t * V.ρ w := by
    have p := (h (ρ.1 (π w)) i t).1
    rw [ρ.2, eq] at p
    show ((ρ.1 (π w)).left i t).val * exp (-(T w • N i (act (π w)⁻¹ t))) * P i (act (π w)⁻¹ t) = _
    rw [Matrix.mul_assoc, Proper.exp_mul ((nil ..).smul _).neg (V.nil.smul (T w)).neg (by rw [Matrix.neg_mul, Matrix.smul_mul, hN, Matrix.mul_neg, Matrix.mul_smul]),
      ← Matrix.mul_assoc, ← p, Matrix.mul_assoc, mul_assoc, (V.nil.smul _).exp_mul_exp_neg_self, mul_one]
  refine ⟨.mk' (fun w => ⟨L w, π w⟩) fun a b => SemidirectProduct.ext (funext₂ fun i t => Units.ext (cancel ((hL ..).trans ?_))) (π.map_mul a b), N, T, Φ,
    ⟨tame, fun w => res _, nil, fun w i t => cancel (t := act (π w)⁻¹ t) ?_, fun i t => mem_of_superset (near i t) fun w ⟨p, q⟩ => Units.ext (cancel ((hL ..).trans ?_)),
      fun w i t => congrArg Units.val (inv_mul_cancel_right _ (unit ((nil i (act (π w)⁻¹ t)).smul (T w)))).symm⟩, dΦ, fun k g z => (hT k g z).trans (hT₀ g z).symm⟩
  · rw [map_mul, map_mul, ← Matrix.mul_assoc, ← hL, Matrix.mul_assoc, ← hL, ← Matrix.mul_assoc]
    rfl
  · show (L w i t).val * N i (act (π w)⁻¹ t) * _ = _ • (N i t * (L w i t).val) * _
    rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, hL, Matrix.mul_assoc, V.rel, Matrix.smul_mul, Matrix.mul_assoc, hL, ← Matrix.mul_assoc (N i t), hN, Matrix.mul_smul, Matrix.mul_assoc]
  · rw [p, q, Units.val_one, Matrix.mul_one, Matrix.one_mul]

end GrothendieckMonodromyTheorem
end SectionsAndComplements.Close.Gq
