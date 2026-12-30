import Gln.GaussianModel.Ramanujan.HodgeSign.SmoothAtPrime
import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.ClosedImmersion
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.SubvarietyDegree
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample
import Gln.GaussianModel.Ramanujan.Variety.Smooth.SmoothAlong
import Mathlib.LinearAlgebra.FreeModule.PID

namespace RamanujanBound.Variety.Map

open Function Sign

variable {k : Type} [Field k] {X Y W : Variety k}

def Immersion (f : Map Y X) : Prop := ∃ e : Y.G →+ X.G, (∀ g, f.deg (e g) = g) ∧ ∀ g, ∀ b ∈ Y.deg g, ∃ a ∈ X.deg (e g), f.ring a = b

theorem Onto.immersion (f : Map Y X) [h : f.Onto] : f.Immersion :=
  have e := (AddEquiv.ofBijective _ h.deg_bijective).apply_symm_apply
  ⟨(AddEquiv.ofBijective _ h.deg_bijective).symm, e, fun g _ m => Onto.exists_mem f (by rw [← e g] at m; exact m)⟩

theorem Onto.smoothAt_iff (f : Map Y X) [h : f.Onto] (y : Y.Point) :
    Algebra.IsSmoothAt k y.ideal ↔ Lifts k (f.pt y).ideal (RingHom.ker f.ring) := by
  rw [Onto.ideal_pt]; exact isSmoothAt_iff_of_surjective f.alg h.surjective

theorem _root_.RamanujanBound.Sign.exists_algHom {B : Type} [CommRing B] [Algebra k B] (p : X.G → X.A → B) (one : p 0 1 = 1)
    (linear : ∀ g (c : k), ∀ a ∈ X.deg g, ∀ b ∈ X.deg g, p g (c • a + b) = c • p g a + p g b)
    (mul : ∀ g h, ∀ a ∈ X.deg g, ∀ b ∈ X.deg h, p (g + h) (a * b) = p g a * p h b) : ∃ φ : X.A →ₐ[k] B, ∀ g, ∀ a ∈ X.deg g, φ a = p g a := by
  have zero g : p g 0 = 0 := by simpa using linear g 1 0 (zero_mem _) 0 (zero_mem _)
  let q (g : X.G) : X.deg g →ₗ[k] B := ⟨⟨fun a => p g a, fun a b => by simpa using linear g 1 a a.2 b b.2⟩,
    fun c a => by simpa [zero] using linear g c a a.2 0 (zero_mem _)⟩
  let φ := DirectSum.toAlgebra k _ q one fun a b => mul _ _ a a.2 b b.2
  exact ⟨φ.comp (DirectSum.decomposeAlgEquiv X.deg).toAlgHom, fun g a m =>
    (congrArg φ (DirectSum.decompose_of_mem X.deg m)).trans (DirectSum.toAddMonoid_of (fun i => (q i).toAddMonoidHom) g ⟨a, m⟩)⟩

namespace Immersion

variable {f : Map Y X} {g : Map W Y}

theorem comp : f.Immersion → g.Immersion → (f.comp g).Immersion := fun ⟨e, a, h⟩ ⟨e', a', h'⟩ => ⟨e.comp e', by simp [a, a'], fun d c m => by
  obtain ⟨b, mb, rfl⟩ := h' d c m
  obtain ⟨a, ma, rfl⟩ := h _ b mb
  exact ⟨a, ma, rfl⟩⟩

theorem of_comp : (f.comp g).Immersion → g.Immersion := fun ⟨e, a, h⟩ =>
  ⟨f.deg.comp e, a, fun d c m => have ⟨_, m, e⟩ := h d c m; ⟨_, f.map_mem m, e⟩⟩

theorem of_section {σ : Map X Y} (e : f.comp σ = .id X) : σ.Immersion := of_comp (f := f) (e ▸ Onto.immersion _)

variable (h : f.Immersion)
include h

theorem embeds : f.Embeds := fun g => have ⟨e, a, h⟩ := h; ⟨e g, a g, h g⟩

theorem form_surjective : Surjective f.form := fun s =>
  have ⟨_, d, h⟩ := h
  have ⟨a, m, e⟩ := h _ _ s.mem
  ⟨⟨_, a, m⟩, Form.ext (d _) e⟩

theorem pt_le_pt {y z : Y.Point} : f.pt y ≤ f.pt z ↔ y ≤ z :=
  ⟨fun l => le_of_forms (h.form_surjective.forall.2 fun s m => (f.mem_pt s.mem).1 (l ((f.mem_pt s.mem).2 m))), f.pt_mono⟩

variable [f.Linear] [X.Projective] [Y.Projective]

theorem dim_pt (y : Y.Point) : (f.pt y).dim = y.dim := by
  refine congrArg ENat.toNat (Order.coheight_eq_of_strictMono f.pt (strictMono_of_le_iff_le fun _ _ => h.pt_le_pt.symm) (fun y x l => ?_) y).symm
  obtain ⟨z, le, rfl⟩ := f.exists_ge l.le
  exact ⟨z, le.lt_of_ne (by rintro rfl; simp at l), rfl⟩

theorem smooth [IsDomain Y.A] [Y.Integral] (s : Y.SmoothAlong ⊥) : (X.cut (f.pt Y.generic).ideal).SmoothAlong ⊥ := by
  intro x _
  obtain ⟨y, -, hy⟩ := f.exists_ge (y := Y.generic) (x := (X.cutMap _).pt x) ((X.range_pt_cut _).le ⟨x, rfl⟩)
  rw [Onto.smoothAt_iff (X.cutMap _), ← hy, show RingHom.ker (X.cutMap (f.pt Y.generic).ideal).ring = _ from Ideal.mk_ker]
  obtain ⟨e, he, up⟩ := h
  intro B _ _ N hN φ unit kill
  have zero {g a} (m : a ∈ X.deg g) : a ∈ (f.pt Y.generic).ideal ↔ f.ring a = 0 := by simp [f.mem_pt m, Y.generic_eq_bot]
  have same {g a b} (ma : a ∈ X.deg g) (mb : b ∈ X.deg g) (e : f.ring a = f.ring b) : φ a = φ b := by
    simpa [sub_eq_zero] using kill (a - b) ((zero (sub_mem ma mb)).2 (by simp [e]))
  choose! u hu fu using up
  obtain ⟨φ', hφ⟩ := exists_algHom (fun g b => φ (u g b))
    ((same (hu _ _ Y.one_mem) (by simpa using X.one_mem) (by simp [fu _ _ Y.one_mem])).trans φ.map_one)
    (fun g c a ha b hb => by
      have m := add_mem (Submodule.smul_mem _ c ha) hb
      rw [← map_smul, ← map_add]
      exact same (hu _ _ m) (add_mem (Submodule.smul_mem _ c (hu _ _ ha)) (hu _ _ hb))
        (by rw [fu _ _ m, ← f.alg_apply, map_add, map_smul]; simp [fu, ha, hb]))
    fun g h a ha b hb => have m := Y.mul_mem ha hb rfl
      (same (hu _ _ m) (X.mul_mem (hu _ _ ha) (hu _ _ hb) (by simp)) (by simp [fu, m, ha, hb])).trans (φ.map_mul ..)
  have unit' (s : Y.Form) (n : s.val ∉ y.ideal) : IsUnit (φ' s.val) :=
    hφ _ _ s.mem ▸ unit _ (by rwa [f.mem_pt (hu _ _ s.mem), fu _ _ s.mem])
  have unit₂ (s : X.Form) (n : s.val ∉ (f.pt y).ideal) : IsUnit (φ' (f.ring s.val)) := unit' (f.form s) (mt (f.mem_pt s.mem).2 n)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Y.A →ₐ[k] B, ∀ b, Ideal.Quotient.mk N (ψ b) = φ' b := by
    obtain ⟨t, n, _⟩ := y.isSmoothAt_iff.1 (s y (by simp))
    exact ⟨(Algebra.FormallySmooth.lift N ⟨2, hN⟩ (IsLocalization.Away.liftAlgHom (S := t.Away) t.val (f := φ') (unit' t n))).comp
      (IsScalarTower.toAlgHom k Y.A _), fun b => (Algebra.FormallySmooth.mk_lift N ⟨2, hN⟩ _ _).trans (by simp)⟩
  let H : AddSubgroup (X.G × Additive Bˣ) :=
    { carrier := {q | ∃ s t : X.Form, s.val ∉ (f.pt y).ideal ∧ t.val ∉ (f.pt y).ideal ∧ q.1 + t.deg = s.deg ∧
        φ s.val * φ' (f.ring t.val) = Ideal.Quotient.mk N q.2.toMul * (φ t.val * φ' (f.ring s.val))}
      zero_mem' := ⟨1, 1, Ideal.one_notMem _, Ideal.one_notMem _, by simp, by simp⟩
      add_mem' := fun ⟨s, t, a, b, d, e⟩ ⟨s', t', a', b', d', e'⟩ => ⟨s * s', t * t', (f.pt y).isPrime.mul_notMem a a',
        (f.pt y).isPrime.mul_notMem b b', by simp [← d, ← d']; abel, by simp; linear_combination congr($e * $e')⟩
      neg_mem' := fun {q} ⟨s, t, a, b, d, e⟩ => ⟨t, s, b, a, by simp [← d], by rw [e, ← mul_assoc (Ideal.Quotient.mk N _), ← map_mul]; simp⟩ }
  have : Module.Finite ℤ X.G := Module.Finite.iff_addGroup_fg.2 inferInstance
  obtain ⟨χ, hχ⟩ := Module.projective_lifting_property ((AddMonoidHom.fst _ _).comp H.subtype).toIntLinearMap .id fun g => by
    obtain ⟨a, b, -, ha, -, hb, rfl⟩ := X.exists_ample.choose_spec.exists_sub g
    obtain ⟨s, ms, ns⟩ := ha (f.pt y)
    obtain ⟨t, mt, nt⟩ := hb (f.pt y)
    obtain ⟨c, e⟩ := ((unit t nt).mul (unit₂ ⟨_, s, ms⟩ ns)).dvd (a := φ s * φ' (f.ring t))
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨c, rfl⟩ := isUnit_of_mk hN (isUnit_of_mul_isUnit_right (e ▸ (unit s ns).mul (unit₂ ⟨_, t, mt⟩ nt)))
    exact ⟨⟨(a - b, .ofMul c), ⟨_, s, ms⟩, ⟨_, t, mt⟩, ns, nt, by simp, e.trans (mul_comm ..)⟩, rfl⟩
  obtain ⟨ψ', hψ'⟩ := exists_algHom (fun g a => (χ g).1.2.toMul * ψ (f.alg a)) (by simp) (fun _ _ _ _ _ _ => by
    simp only [map_add, map_smul, mul_add, mul_smul_comm]) fun _ _ _ _ _ _ => by simp; ring
  refine ⟨ψ', le_of_forms (J := RingHom.ker ψ') fun s m => by simp [hψ' _ _ s.mem, (zero s.mem).1 m], fun a => ?_⟩
  induction a using X.O.induction with
  | add a b p q => simp only [map_add, p, q]
  | mem g a m =>
    obtain ⟨s, t, ns, nt, d, e⟩ := (χ g).2
    rw [show (χ g).1.1 = g from LinearMap.congr_fun hχ g] at d
    have mat := X.mul_mem m t.mem d
    have := same (X.mul_mem mat (hu _ _ (f.map_mem s.mem)) rfl) (X.mul_mem s.mem (hu _ _ (f.map_mem mat)) rfl)
      (by rw [map_mul, fu _ _ (f.map_mem s.mem), map_mul _ s.val, fu _ _ (f.map_mem mat), mul_comm])
    rw [map_mul, ← hφ _ _ (f.map_mem s.mem), map_mul φ s.val, ← hφ _ _ (f.map_mem mat)] at this
    refine ((unit _ nt).mul (unit₂ s ns)).mul_left_cancel ?_
    simp only [hψ' g a m, map_mul, hψ, alg_apply] at this ⊢
    linear_combination -this - φ' (f.ring a) * e

theorem smooth_pt {y : Y.Point} (s : (Y.cut y.ideal).SmoothAlong ⊥) : (X.cut (f.pt y).ideal).SmoothAlong ⊥ := by
  have : IsDomain (Y.cut y.ideal).A := Ideal.Quotient.isDomain _
  have := (h.comp (Onto.immersion (Y.cutMap y.ideal))).smooth s
  rwa [pt_comp, pt_generic_cut] at this

end Immersion

end RamanujanBound.Variety.Map
