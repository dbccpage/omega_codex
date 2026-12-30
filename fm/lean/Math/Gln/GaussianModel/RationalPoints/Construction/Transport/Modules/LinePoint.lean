import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.TwoTorsionThetaValues
import Gln.GaussianModel.RationalPoints.Construction.Transport.Modules.TwistSections

noncomputable section
namespace GaussianFoundations.Points.Construction.Values
open Filter LineBundle Module Modules Lin.Sub
variable {k : Type} [Field k] [Ground k] [CharZero k] {F X Y : Type} [Finite F] [Variety k X] [Variety k Y] {L : Lin} [Ranked L] [Module k L.M]
  [Linear k L] {S S' : Values k L} {w : LPoint Y L} [w.Full] {φ : Y → M k} {ξ : LineBundle (M k)} {m n : ℕ}

variable (S w φ n) in
def Models : Prop := ∃ (c : Gauge k L) (D : DegreeZeroBundleFamily k Y), (∀ p, ∃ α, α.cls = (dual (φ p)).cls ∧ D.δ p = cover n α) ∧
  (∀ z : Tors k, n • z = 0 → c z = 1 ∧ ∀ p, D.ρ p z = D.ρ p 0) ∧ (S.gauge c).Matches w D

namespace Models

theorem pull (h : S'.Models w φ m) (l : S.Covers S' n) (ne : n ≠ 0) : S.Models w φ (m * n) := by
  obtain ⟨c, D, e, t, h⟩ := h
  refine ⟨c.pull n, D.pull ne, fun p => (e p).imp fun α e => ⟨e.1, by rw [← cover_cover, ← e.2]; rfl⟩,
    fun z e => by simpa using t (n • z) (by rwa [← mul_smul]), h.pull (fun ξ _ _ z x a => mem_gauge.2 (l ξ z (mem_gauge.1 a))) ne⟩

omit [w.Full] in
theorem smul (h : S.Models w φ (m * n)) : S.Models w (m • φ ·) n := by
  obtain ⟨c, D, e, t, h⟩ := h
  exact ⟨c, D, fun p => (e p).elim fun α e => ⟨cover m α, by rw [← cover_dual, cls_pull, cls_pull, e.1], by rw [cover_cover, e.2]⟩,
    fun z e => t z (by rw [mul_smul, e, smul_zero]), h⟩

omit [w.Full] [CharZero k] in
theorem le (h : S.Models w φ n) (p : 0 < ξ.deg) {z : F → Tors k} (t : ∀ i, n • z i = 0) {E o} (b : Subbundle E)
    (l : ∀ᶠ p in zariski o, ∃ α, α.cls = (dual (φ p)).cls ∧ composed (fun i => (z i).1) (ξ * cover n α).sec ≤ E p) : S ξ z ≤ w E := by
  obtain ⟨c, D, e, s, h⟩ := h
  refine le_trans (fun x a => mem_gauge.2 (by simpa [(s _ (t _)).1])) (h.le p (z := z) b (l.mono ?_))
  rintro p ⟨α, a, l⟩ _ ⟨_, ⟨f, m, rfl⟩, rfl⟩
  obtain ⟨β, b, e⟩ := e p
  obtain ⟨g, r, ne⟩ := cls_eq_iff.1 (a.trans b.symm)
  refine l ⟨_, Submodule.smul_mem _ (D.ρ p 0 / g 0) (mem_cast (LineBundle.mul_mem m (comp_mem r fun s : M k => n • s)) (by simp [e, mul_assoc])
    fun _ => rfl), funext fun i => ?_⟩
  have := ne 0
  simp [(s _ (t i)).2, show n • (z i).1 = 0 from congrArg Subtype.val (t i)]; field_simp

variable (k L) in
private theorem exists_formula : ∃ (ξ : LineBundle (M k)) (B : Matrix (Fin 4) (Fin 4) k), ∀ {Y : Type} [Variety k Y] {S : Values k L} {w : LPoint Y L} [w.Full] {φ},
    Morphism φ → φ.Surjective → S.Models w φ 2 → w.point φ line = (S ξ halves).scalarMap₂ B := by
  obtain ⟨ξ, A, d, j, e⟩ := exists_thetas k
  obtain ⟨B, i⟩ := (Matrix.mulVec_injective_iff_isUnit.1 j).exists_left_inv
  refine ⟨ξ, B, fun {Y _ S w _ φ} m s h => ?_⟩
  have a := Subbundle.line.comp φ m
  have b := (Subbundle.span ((Homog.coord (X := M k) ()).act A) fun p => by simpa [act_eq_mulVec] using j.ne (coord_ne_zero p)).comp φ m
  obtain ⟨o, ne⟩ := s.exists.1 (exists_ne 0)
  have l := h.le (ξ := ξ) (z := halves) (by omega) (fun i => Subtype.ext (two_smul_half i)) b
    (((pencil_comp_mem φ 0 m o).near (by simp [pencil_zero_eq_one ne])).mono fun p n => ⟨_, rfl, by
      rintro _ ⟨f, m, rfl⟩; rw [act_eq_mulVec]; exact e (φ p) (fun z => n (by rw [z]; rfl)) f m⟩)
  rw [w.image A a b fun p => by simp [line, Submodule.map_span]] at l
  rw [eq_of_le_of_rk_le l, scalarMap_scalarMap, i, scalarMap_one, w.point_line m]
  rw [S.rk_eq (a := 1) d one_pos halves_injective (by simp), ← Lin.Map.image_ofMatrix]
  exact (Lin.Map.rk_image_le ..).trans (by rw [w.rk_eq a o, line, finrank_span_singleton (coord_ne_zero _)]; simp)

theorem unique {w' : LPoint X L} [w'.Full] {ψ} (h : S.Models w φ 2) (h' : S.Models w' ψ 2) (s : φ.Surjective) (s' : ψ.Surjective)
    (m : Morphism φ := by fun_prop) (m' : Morphism ψ := by fun_prop) : w.point φ = w'.point ψ :=
  let ⟨_, _, e⟩ := exists_formula k L; Point.ext ((e m s h).trans (e m' s' h').symm)

end Models

omit [CharZero k] in
theorem sec_le_span_coord : (two k ^ 2).sec ≤ .span k (.range fun a => (coord · a)) := by
  have := (two k ^ 2).isSystem.finite
  have a := (two k ^ 2).isSystem.finrank_eq (by simp)
  have b := (isSystem_forms (k := k) (.single () 2)).finrank_eq (by simp)
  rw [← Submodule.eq_of_le_of_finrank_le (S₁ := Points.forms (X := M k) (.single () 2)) (S₂ := (two k ^ 2).sec)
    (fun f h => by simpa using IsForm.mem_sec h) (by simp at a b; omega)]
  let : Unique (Idx (M k)) := inferInstanceAs (Unique Unit)
  refine fun f h => IsForm.mem_of_monomials h fun m e => ?_
  obtain ⟨w, e⟩ := coordinateMonomial_even (k := k) (n := 1) (m := m ()) (by simpa using e ())
  exact Submodule.subset_span ⟨w 0, by simp [show (default : Idx (M k)) = () from rfl, e]⟩

theorem Ideal.matches {K : Class L} [K.HasScalars k] {c x y} {P : Point k L} (h : S.Ideal K (two k ^ 2 / ofPoint 0) c x y)
    (e : ∀ v, v ∈ P line ↔ ∃ w, v = ![w, x w, x (x w), y w]) : (S.gauge c).Matches P.toL (.standard k) := by
  obtain ⟨Q, _, l, r⟩ := exists_point (X := M k) (fun _ => x) (fun _ => y) (fun _ => ops_top h.x) (fun _ => ops_top h.y) (by simp)
    (fun _ _ => h.commute) (by simp) fun _ => h.equation
  obtain rfl : Q = P.toL := LPoint.ext_line (by simp) fun _ => Lin.Sub.ext fun v => (l _ v).trans (e v).symm
  refine .of_le (ξ := two k ^ 2 / ofPoint 0) (by simp) (fun _ => le_rfl) (fun _ => generated_of_deg (by simp [dual])) ?_
  filter_upwards [eventually_finrank (.standard k) (ξ := two k ^ 2 / ofPoint 0) (by simp)] with T t
  let f : Matrix T (Fin 4) k := .of fun i => coord i.1.1
  have i p : (perp (line p)).map (actₗ k f) = (DegreeZeroBundleFamily.standard k).val (two k ^ 2 / ofPoint 0) (pts T) p := by
    rw [DegreeZeroBundleFamily.val, DegreeZeroBundleFamily.standard_δ, show (DegreeZeroBundleFamily.standard k).ρ p = theta {p} from rfl, dual, div_mul_div_cancel, ← LineBundle.vanishing_sec]
    apply le_antisymm <;> rintro _ ⟨a, m, rfl⟩
    · exact ⟨∑ i, a i • (coord · i), mem_vanishing.2 ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (coord_mem_two i),
        by simpa [dotProduct, mul_comm] using mem_perp_span.1 m _ rfl⟩, by ext; simp [f, act_apply, mul_comm]⟩
    · obtain ⟨m, z⟩ := mem_vanishing.1 m
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sec_le_span_coord m)
      exact ⟨a, mem_perp_span.2 (by simpa [dotProduct, mul_comm] using z), by ext; simp [f, act_apply, mul_comm]⟩
  have b := Subbundle.line.perp.map f i (by simp [t])
  refine ⟨b, (P.toL.image f Subbundle.line.perp b i).trans_le (scalarMap_le_iff_le_scalarComap.2 fun a m => ?_)⟩
  simpa [act_eq, f] using h.mem a (r () a m) T

variable (S) in
def HasPoint (P : Point k L) : Prop :=
  ∃ c x y, S.Ideal S.gen (two k ^ 2 / ofPoint 0) c x y ∧ ∀ v, v ∈ P line ↔ ∃ w, v = ![w, x w, x (x w), y w]

variable (S) in
theorem exists_hasPoint : ∃ P, S.HasPoint P := by
  obtain ⟨c, x, y, h⟩ := ValuesInClass.exists_ideal (ξ := two k / ofPoint 0) S.in_gen (by simp)
  obtain ⟨Q, _, l, -⟩ := exists_point (X := M k) (fun _ => x) (fun _ => y) (fun _ => ops_top h.x) (fun _ => ops_top h.y) (by simp)
    (fun _ _ => h.commute) (by simp) fun _ => h.equation
  exact ⟨Q.toPoint, c, x, y, by rwa [div_mul_eq_mul_div, ← sq] at h, l ()⟩

theorem HasPoint.models {P} (h : S.HasPoint P) : S.Models P.toL (fun p => p) 1 :=
  let ⟨c, _, _, h, e⟩ := h; ⟨c, .standard k, fun p => ⟨_, rfl, by simp [cover]⟩, fun z e => by rw [one_smul] at e; simp [e, h.zero], h.matches e⟩

omit [CharZero k] in
theorem HasPoint.mem {P} {K : Class L} [K.HasScalars k] (h : S.HasPoint P) (i : S.ValuesInClass K) : K (P line) := by
  obtain ⟨c, x, y, h, l⟩ := h
  obtain ⟨F, m, e⟩ := exists_matrix (K := S.gen) (c := fun i (_ : Unit) => ![1, x, x * x, y] i) fun i _ => by
    fin_cases i; exacts [one_mem _, h.x, MulMemClass.mul_mem h.x h.x, h.y]
  have s v : F v = ![v (), x (v ()), x (x (v ())), y (v ())] := by ext i; fin_cases i <;> simp [e]
  convert m.image (Class.top _) K inferInstance i
  ext v; simp only [l, Lin.Map.mem_image, s]
  exact ⟨fun ⟨w, h⟩ => ⟨fun _ => w, trivial, h.symm⟩, fun ⟨w, _, h⟩ => ⟨_, h.symm⟩⟩

end GaussianFoundations.Points.Construction.Values
