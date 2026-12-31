import Gln.GaussianModel.RankTwo.Planes.Sheets.ScaledLattices
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.LevelStructure

noncomputable section
namespace RankTwoForms.Planes.Sheets
open GaussianFoundations Maass Lattices Letters Matrix
open GaussianFoundations.Motives (Qbar)
open scoped MatrixGroups
variable {P Q : Problem} {A : Matrix (Fin 2) (Fin 2) AuxInt} {k : (Fin datum.d → ℤ) × Cls} {t i : ℤ} {B g : G} {s w : Leg} {α α' : Qbar} {e e' : Cls}

theorem Maps.mulVec {e e' t j} (h : Maps A e e' t) {x : Fin 2 → AuxInt} (m : ∀ c, (x c).1 ∈ ideal (expo e j c)) (r) : ((A *ᵥ x) r).1 ∈ ideal (expo e' (j + t) r) := by
  rw [Matrix.mulVec, dotProduct, AddSubmonoidClass.coe_finsetSum, ← FractionalIdeal.mem_coe]
  exact sum_mem fun c _ => by simpa using mem_mul (h j r c) (m c)

theorem axes_mul {X Y : Board} {r} {A : Matrix _ _ Adele} (a : Y.area = r * X.area) (b : Y.B.1 * A = r.root • X.B.1) : Y.axes * A.map Prod.fst = X.axes := by
  have : Y.area⁻¹.root • Y.B.1 * A = X.area⁻¹.root • X.B.1 := by rw [Matrix.smul_mul, b, smul_smul, ← Leg.root_mul, a]; simp
  exact (Matrix.map_mul (f := RingHom.fst Arch ModN)).symm.trans (congrArg (Matrix.map · Prod.fst) this)

theorem site_left {A} {r : Adele} (e : A = r • g.1) : B.1 * A = r • (B * g).1 := e ▸ Matrix.mul_smul ..

theorem site_ofPoint (a b : Leg) : (g * dil (b * w / (a * s))).1 * diagonal ![a.val, b.val] = (a * b).root • (g * dil (w / s)).1 := by
  refine (mul_assoc g.1 (dil _).1 _).trans (site_left ?_)
  ext i j : 1; fin_cases i <;> fin_cases j <;> simp [coe_dil, -Leg.root_mul_self, ← a.root_mul_self, ← b.root_mul_self, ← Leg.root_mul, vecMul, dotProduct] <;>
    congr 1 <;> ext1 <;> simp <;> abel

structure Iso (P Q : Problem) (A : Matrix (Fin 2) (Fin 2) AuxInt) (k) (t : ℤ) : Prop where
  area : Q.s * Q.w = .unit k * (P.s * P.w)
  site : Q.B.1 * A.map auxAdele = (Leg.unit k * .mu ^ t).root • P.B.1
  maps : Maps A (wide P.sheet) (wide Q.sheet) (wide (Leg.unit k).cls + t)
  weights (Z c i j) : (∀ r s, intEmb (Z r s) = c * datum.emb (A r s)) → (board P i).Weights (board Q j) Z

namespace Iso

theorem det (h : Iso P Q A k t) : auxAdele A.det = (Leg.unit k * .mu ^ t).val := by
  simpa [RingHom.map_det, Leg.root_sq] using congrArg Matrix.det h.site

theorem smul (h : Iso P Q A k t) (q : ℕ) : Iso P Q (algebraMap _ AuxInt auxMu ^ q • A) k (t + (q + q)) where
  area := h.area
  site := by
    have : (Leg.mu ^ q).val = toAdele auxMu ^ q := by induction q <;> simp [pow_succ, Leg.val_mul, *]
    rw [_root_.zpow_add, ← mul_assoc, Leg.root_mul, mul_comm (Leg.root _), mul_smul, ← h.site, ← Matrix.mul_smul]; congr 1
    ext1; simp [_root_.zpow_add, Leg.root_mul, this]
  maps := by simpa [add_assoc] using (maps_scalar (x := algebraMap _ AuxInt auxMu ^ q) (mu_mem q) _).mul h.maps
  weights Z c i j e := h.weights Z (c * intEmb auxMu ^ q) i j fun _ _ => by rw [e]; simp [intEmb, mul_assoc]

theorem linked {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n lip V Z} {u : Level n} (h : Iso P Q (Matrix.map Z (algebraMap FldInt _)) k t)
    (e : u.1 = Z.map Letters.residue) (p : first P ≤ i) (q : first Q ≤ i + t) : Linked W n lip V 0 (board P i) (board Q (i + t)) u := by
  have E : problemExponentAt Q (i + t) = expo (wide Q.sheet) (wide (P.s * P.w).cls + i + (wide (Leg.unit k).cls + t)) := by
    rw [problemExponentAt, h.area]; congr 1; simp [Leg.cls]; abel
  have M a r := (algebraMap FldInt AuxInt).map_mulVec Z a r
  refine .change Z e (fun b => ?_) ?_ (h.weights Z 1 _ _ fun _ _ => (one_mul _).symm)
  swap
  · convert axes_mul (X := board P i) (Y := board Q (i + t)) (by rw [board_area p, board_area q, h.area, _root_.zpow_add]; ac_rfl) h.site using 2; rfl
  simp only [mem_board p, mem_board q, E]
  refine ⟨fun m => ?_, fun ⟨a, m, e⟩ r => e ▸ (M a r ▸ h.maps.mulVec (x := algebraMap _ _ ∘ a) m r :)⟩
  obtain ⟨y, v, n⟩ := has_unit_mul (-k) (-t)
  have inv : y * (Z.map (algebraMap _ _)).det = 1 := Subtype.ext <| toArch.injective <| by
    rw [← auxAdele_fst, map_mul, v, h.det, Leg.unit_neg, _root_.zpow_neg, ← mul_inv, Leg.val_inv_mul]; simp
  have k c := weaken (b := problemExponentAt P i c) (mem_mul n (h.maps.adjugate.mulVec (x := algebraMap _ _ ∘ b) m c)) fun _ => by
    fin_cases c <;> simp [problemExponentAt, expo, Leg.unit_neg, Leg.cls] <;> omega
  choose a e using fun c => mem_zero.1 (weaken (k c) (problemExponentAt_nonneg p c))
  refine ⟨a, fun c => e c ▸ k c, funext fun r => FaithfulSMul.algebraMap_injective _ AuxInt ?_⟩
  rw [M, show algebraMap _ _ ∘ a = y • (Z.map (algebraMap _ AuxInt)).adjugate *ᵥ (algebraMap _ _ ∘ b) from funext fun c => Subtype.ext (e c),
    mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, smul_smul, inv, one_smul, one_mulVec]; rfl

theorem refl : Iso P P 1 0 0 := ⟨by simp, by simp, by simpa [Leg.cls] using maps_scalar (x := 1) (int_mem 1) _, fun Z c _ _ e =>
  .basis rfl rfl (.inr (by simpa [intEmb] using e 1 0)) (by simp [e])⟩

theorem flat (l : (s : ℝ) ≤ w) : Iso (.on e B s w α) (.on e B s w α') 1 0 0 :=
  { refl (P := .on e B s w α) with weights := fun Z c _ _ e => .flat rfl rfl l (by simpa [intEmb] using e 1 0) }

theorem basis (γ : IntMat) (l : (w : ℝ) ≤ s) (h : (intEmb (γ 1 0) * α + intEmb (γ 1 1)) * α' = intEmb (γ 0 0) * α + intEmb (γ 0 1)) :
    ∃ A t, Iso ⟨B * ofInt γ, s, w, α⟩ ⟨B, s, w, α'⟩ A 0 t := by
  obtain ⟨t, e, m⟩ := maps_int γ
  refine ⟨γ.mat.map (algebraMap _ _), t, by simp, ?_, by simpa [Leg.cls], fun Z c _ _ (e : ∀ r s, _ = c * intEmb (γ r s)) => .basis rfl rfl (.inl l) (by simp [e]; linear_combination c * h)⟩
  apply site_left; ext1; simpa [e] using γ.coe_apply ..

theorem carry {γ : SL(2, AuxInt)} (l : (w : ℝ) ≤ s) (m : Carries (ofAux γ) e e')
    (h : (datum.emb (γ 1 0) * α + datum.emb (γ 1 1)) * α' = datum.emb (γ 0 0) * α + datum.emb (γ 0 1)) : Iso (.on e (B * ofAux γ) s w α) (.on e' B s w α') γ 0 0 :=
  ⟨by simp, by simp; rfl, by simpa [Leg.cls] using maps_carries m, fun Z c _ _ e => .basis rfl rfl (.inl l) (by simp [e]; linear_combination c * h)⟩

theorem mirror : Iso (.on (-e) (B * fricke) w s 0) (.on e B s w 0) !![0, -1; algebraMap _ _ auxMu, 0] 0 1 := by
  refine ⟨by simp [mul_comm], ?_, by simpa [Leg.cls] using maps_fricke _, fun Z c _ _ e => .mirror rfl rfl rfl rfl (by simpa [intEmb] using e 0 0) (by simpa [intEmb] using e 1 1)⟩
  apply site_left; ext i j : 1; fin_cases i <;> fin_cases j <;> simp

theorem unit (k l) : ∃ A, Iso (.ofPoint g s w e) (.ofPoint g (.unit k * s) (.unit l * w) e) A (k + l) 0 := by
  obtain ⟨⟨x, a, m⟩, y, b, n⟩ := And.intro (has_unit k) (has_unit l)
  refine ⟨diagonal ![x, y], by simp [Leg.unit_add, mul_mul_mul_comm], ?_, ?_, fun Z c _ _ e => .basis ?_ ?_ (.inr (by simpa [intEmb] using e 1 0)) (by simp [e])⟩
  · rw [zpow_zero, mul_one, Leg.unit_add]; refine (congrArg _ ?_).trans (site_ofPoint ..); simp [a, b]
  · convert maps_diagonal m n _ using 1 <;> simp [Leg.cls, Leg.unit_add]; abel
  all_goals simp [Leg.toReal, Leg.unit]

theorem legs {s' w' : Leg} (a : (s' : ℝ) = s) (b : s' * w' = .unit k ^ 2 * (s * w)) : ∃ A, Iso (.on e B s w α) (.on e B s' w' α) A (k + k) 0 := by
  obtain ⟨x, v, m⟩ := has_unit k
  refine ⟨x • 1, by rwa [Leg.unit_add, ← sq], ?_, by simpa [Leg.unit_add, Leg.cls] using maps_scalar m _, fun Z c _ _ e =>
    .basis a.symm (mul_left_cancel₀ s.pos.ne' ?_) (.inr (by simpa [intEmb] using e 1 0)) (by simp [e])⟩
  · ext1; simp [smul_one_eq_diagonal, Leg.unit_add, Leg.root_mul, v, mul_comm]
  · simpa only [Leg.coe_mul, a, Leg.coe_pow, Leg.coe_unit, one_pow, one_mul, board_w] using congrArg Leg.toReal b.symm

end Iso
end RankTwoForms.Planes.Sheets
