import Gln.GaussianModel.SteinbergForms.Model.GeneratorLabels
import Gln.GaussianModel.SteinbergForms.Frames.RationalField

noncomputable section

namespace SteinbergForms
open NumberField GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM

variable [Datum]

namespace Model
variable {h : (Full D)ˣ} {s t : Width}

theorem plain_one : Plain 1 := ⟨one_mem _, fun _ => ⟨1, by simp⟩⟩

theorem Plain.dilate (p : Plain h) (t) : Plain (dilate t * h) := ⟨mul_mem (dilate_mem t) p.1, fun w => by
  obtain ⟨c, e⟩ := p.2 w
  rw [Units.val_mul, map_mul, Pi.mul_apply, e]
  exact ⟨_ * c, (congrArg (· * _) ((realSplit D ∅ w).mat_algebraMap _)).trans (map_mul ..).symm⟩⟩

theorem Plain.commute (p : Plain h) (g) : Commute h (NormOneGroup.real D ∅ g).1 := Units.ext <| Addr.ext_real (funext fun w => by
  obtain ⟨c, e⟩ := p.2 w; simp [e, Algebra.commutes]) (by simp)

theorem realMat_real (g : ArchimedeanGroup) (w) : realMat (NormOneGroup.real D ∅ g).1.1 w = (g w).1 := congr(($(G.realPart_real (B := D) (S := ∅) g) w).1)

@[simp] theorem dilate_zero : dilate 0 = 1 := by simpa using dilate_add 0 0

theorem exists_label {g : (Full D)ˣ} (u : g ∈ CM.units) (t : ℝ) : ∃ (k : NormOneGroup D FullAdeleRing) (h : _), Plain h ∧ modulus h = 1 ∧
    label h ![Real.exp t, Real.exp t * modulus g] = (k.1 * g, t) := by
  choose c e using fun w => IsAlgClosed.exists_pow_nat_eq (realMat g.1 w).det (Fintype.card_pos (α := Fin n))
  have one (w) : realMat g⁻¹.1 w * realMat g.1 w = 1 := by rw [← Pi.mul_apply, ← map_mul]; simp
  let r : ArchimedeanGroup := fun w => ⟨c w • realMat g⁻¹.1 w, by rw [Matrix.det_smul, e, mul_comm, ← Matrix.det_mul, one, Matrix.det_one]⟩
  have p : Plain ((NormOneGroup.real D ∅ r).1 * g) := ⟨mul_mem (mem_units _) u, fun w => ⟨c w, by
    rw [Units.val_mul, map_mul, Pi.mul_apply, realMat_real, smul_mul_assoc, one, Algebra.algebraMap_eq_smul_one]⟩⟩
  have := modulus_pos g
  exact ⟨NormOneGroup.real D ∅ r, _, p.dilate (-Real.log (modulus g)), by simp [modulus_dilate, Real.exp_neg, Real.exp_log this, this.ne'],
    by simp [label, Real.log_mul, this.ne', ← mul_assoc, ← dilate_add]⟩

theorem fits_of_finite {g : NormOneGroup D FullAdeleRing} (e : G.realPart g = 1) (s) : g.1 ∈ fits s := .inr fun w => by
  rw [show realMat g.1.1 w = 1 from congr(($e w).1)]; exact Matrix.isDiag_one

theorem exists_finite {c : LeafGroup} (e : realFactor.proj c = 1) : ∃ g, G.realPart g = 1 ∧ Full.toGc g = c := by
  obtain ⟨g, rfl⟩ := Full.isOpenQuotientMap_toGc.surjective c
  refine ⟨g * (NormOneGroup.real D ∅ (G.realPart g))⁻¹, by simp, ?_⟩
  rw [map_mul, map_inv, ← Full.toGc_toG (NormOneGroup.real D ∅ _), ← incl_ofD, ← proj_toG, Full.toGc_toG, e]; simp

end Model

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] (𝔰 : Scope C E)

namespace Scope
open Model

abbrev Index := 𝔰.patterns × {h // Plain h ∧ modulus h = 1}

def plain (i : 𝔰.Index) (s : Width) : 𝔰.Far.Sub Unit := 𝔰.coord (i.1, ⟨(label i.2 s).1, (i.2.2.1.dilate _).1⟩, (label i.2 s).2)

@[simp] theorem emb_plain (i s) : 𝔰.emb (𝔰.plain i s) = C.farValue i.1 (label i.2 s) := 𝔰.emb_coord _

theorem translate_plain {u} (m : u ∈ realFactor.U) (i s) : 𝔰.translate (realFactor.incl u) (𝔰.plain i s) = 𝔰.plain i s := by
  obtain ⟨g, m, rfl⟩ := mem_realFactor_U.1 m
  rw [incl_ofD, Full.toGc_toG, translate_toGc, plain, act_coord, ← 𝔰.emb.eq_iff, emb_coord, emb_coord]
  obtain ⟨k, a, b⟩ := 𝔰.level i.1.2
  refine C.farValue_congr _ fun x B => ?_
  have := val_mul_units O.W (i.1.1.map (constants O.L).incl) (mem_units (NormOneGroup.real D ∅ g⁻¹))
    (fun w => realMat_real .. ▸ Cartan.mem_specialUnitary.1 (inv_mem (‹∀ w, g w ∈ _› w))) (fun _ _ _ => G.fin_real ..)
    (Set.forall_mem_insert.2 ⟨⟨_, coprime_addrLevel.pow_left k, a⟩, Set.forall_mem_range.2 fun j => ⟨_, coprime_addrLevel.pow_left k, b j⟩⟩)
    (x * (label i.2 s).1) B 1 (label i.2 s).2
  rw [mul_assoc, (Plain.commute (h := (label i.2 s).1) (i.2.2.1.dilate _) _).eq] at this
  simpa [CM.far] using this

theorem exists_plain (q : 𝔰.Coord) : ∃ (g : LeafGroup) (h : _),
    𝔰.translate g (𝔰.plain (q.1, h) ![Real.exp q.2.2, Real.exp q.2.2 * modulus q.2.1.1]) = 𝔰.coord q := by
  obtain ⟨k, h, p, m, e⟩ := exists_label q.2.1.2 q.2.2
  exact ⟨Full.toGc k, ⟨h, p, m⟩, 𝔰.emb.eq_iff.1 (by simp [plain, e])⟩

variable [IsRich E] {ι : Type} [Finite ι]

theorem flow_plain {s t : Width} (p : s.Pos) (q : t.Pos) (i) : 𝔰.act (𝔰.functions.flow t) (𝔰.plain i s) = 𝔰.plain i (t * s) := by
  have e : dilate (Real.log (t 1) + Real.log (s 1) - (Real.log (t 0) + Real.log (s 0))) =
      (dilate (Real.log (t 0) - Real.log (t 1)))⁻¹ * dilate (Real.log (s 1) - Real.log (s 0)) := by
    rw [eq_inv_mul_iff_mul_eq, ← Model.dilate_add]; congr 1; ring
  exact 𝔰.emb.eq_iff.1 (by simp [plain, Functions.flow, label, Real.log_mul (q _).ne' (p _).ne', e, mul_assoc, add_comm (Real.log (s 0))])

theorem flow_translate (t g) (X : 𝔰.Far.Sub ι) : 𝔰.act (𝔰.functions.flow t) (𝔰.translate g X) = 𝔰.translate g (𝔰.act (𝔰.functions.flow t) X) :=
  (𝔰.functions.act_translate _ g X).trans (congrArg (𝔰.translate · _) (𝔰.functions.aut_flow t g))

omit [IsRich E] in
theorem exists_act_plain (φ : 𝔰.Sym) (i) : ∃ g h, 𝔰.translate g (𝔰.plain (i.1, h) φ.1.scale) = 𝔰.act φ (𝔰.plain i 1) := by
  rw [plain, act_coord]
  refine Exists.imp (fun g => .imp fun h => Eq.trans (congrArg (fun s => 𝔰.translate g (𝔰.plain (i.1, h) s)) ?_)) (𝔰.exists_plain (i.1, _, _))
  ext j; fin_cases j <;> simp [label, i.2.2.2, Sym.modulus_eq, Real.exp_sub, mul_div_cancel₀]

end Scope
end SteinbergForms
