import Gln.GaussianModel.Ramanujan.Lattice.RegularFamilies
import Mathlib.Tactic.FunProp

noncomputable section

namespace RamanujanBound

variable {F : Local} {k S : Type} [Field k] [IsAlgClosed k] [Algebra F.𝔽 k] {n : ℕ}

theorem Local.ϖK_ne_zero : F.ϖK k ≠ 0 := by simpa [ϖK] using Witt.irreducible_ϖ.ne_zero

theorem Local.algebraMap_ϖK : algebraMap (F.W k) (F.UnramifiedCompletion k) (Witt.ϖ _) = F.ϖK k := rfl

@[simp] theorem Local.σK_ϖK : F.σK k (F.ϖK k) = F.ϖK k := by simp [ϖK]

theorem Local.σK_surjective : Function.Surjective (F.σK k) := fun x => by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (F.W k) x
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (Witt.σ_bijective.2 a) (Witt.σ_bijective.2 b)
  exact ⟨algebraMap _ _ a / algebraMap _ _ b, by simp⟩

namespace Affine

open Local

attribute [fun_prop] Reg

variable (A : Affine k F.p S) {B : Affine k F.p S} {v w : S → F.UnramifiedCompletion k} {f : S → k} {T U : Set S}

abbrev W : Type := Witt ((algebraMap k A.ring).comp (algebraMap F.𝔽 k))

variable {A}

def ev (s : S) : A.W →ₐ[F.O] F.W k := Witt.map ((Pi.evalRingHom _ s).comp A.ring.val.toRingHom) fun _ => rfl

theorem reg_iff : A.Reg v ↔ ∃ (N : ℕ) (w : A.W), ∀ s ∈ A.pts, algebraMap _ _ (ev s w) = F.ϖK k ^ N * v s :=
  exists_congr fun _ => ⟨fun ⟨_, m, e⟩ => ⟨⟨fun i => ⟨_, m i⟩⟩, e⟩, fun ⟨w, e⟩ => ⟨(ev · w), fun i => (w.coeff i).2, e⟩⟩

theorem Reg.congr (h : A.Reg v) (e : ∀ s ∈ A.pts, v s = w s) : A.Reg w :=
  let ⟨N, a, m, h⟩ := h; ⟨N, a, m, fun s m => e s m ▸ h s m⟩

theorem Reg.mono (h : A.Reg v) (p : B.pts ⊆ A.pts) (r : A.ring ≤ B.ring) : B.Reg v :=
  let ⟨N, a, m, h⟩ := h; ⟨N, a, fun i => r (m i), fun s m => h s (p m)⟩

theorem reg_of_digits {w : S → F.W k} (h : ∀ i, (fun s => (w s).coeff i) ∈ A.ring) : A.Reg fun s => algebraMap _ _ (w s) := ⟨0, w, h, by simp⟩

theorem reg_teich (m : f ∈ A.ring) : A.Reg fun s => algebraMap (F.W k) _ (Witt.teich _ (f s)) := reg_of_digits fun | 0 => m | _ + 1 => A.const 0

@[fun_prop] theorem reg_const (c : F.UnramifiedCompletion k) : A.Reg fun _ => c := by
  obtain ⟨a, b, h, rfl⟩ := IsFractionRing.div_surjective (F.W k) c
  obtain ⟨N, u, rfl⟩ := Witt.exists_eq_pow_mul (nonZeroDivisors.ne_zero h)
  refine ⟨N, fun _ => a * u⁻¹.1, fun _ => A.const _, fun _ _ => ?_⟩
  have := F.ϖK_ne_zero (k := k)
  simp only [map_mul, map_pow, map_units_inv, algebraMap_ϖK]; field_simp

@[fun_prop] theorem Reg.add (h : A.Reg v) (h' : A.Reg w) : A.Reg fun s => v s + w s := by
  obtain ⟨⟨N, a, e⟩, M, b, e'⟩ := And.intro (reg_iff.1 h) (reg_iff.1 h')
  exact reg_iff.2 ⟨N + M, .ϖ _ ^ M * a + .ϖ _ ^ N * b, fun s m => by simp [e s m, e' s m, algebraMap_ϖK]; ring⟩

@[fun_prop] theorem Reg.mul (h : A.Reg v) (h' : A.Reg w) : A.Reg fun s => v s * w s := by
  obtain ⟨⟨N, a, e⟩, M, b, e'⟩ := And.intro (reg_iff.1 h) (reg_iff.1 h')
  exact reg_iff.2 ⟨N + M, a * b, fun s m => by simp [e s m, e' s m]; ring⟩

variable (A) in
def regRing : Subalgebra (F.UnramifiedCompletion k) (S → F.UnramifiedCompletion k) where
  carrier := {v | A.Reg v}
  mul_mem' := Reg.mul
  add_mem' := Reg.add
  algebraMap_mem' := reg_const

theorem _root_.RamanujanBound.fun_det_mem {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {C : Subalgebra R (S → R)} {G : S → Matrix ι ι R}
    (h : ∀ i j, (fun s => G s i j) ∈ C) : (fun s => (G s).det) ∈ C := by
  convert (Matrix.of fun i j => (⟨_, h i j⟩ : C)).det.2 with s
  exact (((Pi.evalRingHom _ s).comp C.val.toRingHom).map_det (.of fun i j => ⟨_, h i j⟩)).symm

theorem _root_.RamanujanBound.fun_sum_mem {R ι : Type} [CommRing R] {C : Subalgebra R (S → R)} {f : ι → S → R} {I : Finset ι} (h : ∀ i, f i ∈ C) :
    (fun s => ∑ i ∈ I, f i s) ∈ C := Finset.sum_fn I f ▸ sum_mem fun i _ => h i

theorem _root_.RamanujanBound.fun_prod_mem {R ι : Type} [CommRing R] {C : Subalgebra R (S → R)} {f : ι → S → R} {I : Finset ι} (h : ∀ i, f i ∈ C) :
    (fun s => ∏ i ∈ I, f i s) ∈ C := Finset.prod_fn I f ▸ prod_mem fun i _ => h i

theorem reg_det {G : S → Matrix (Fin n) (Fin n) (F.UnramifiedCompletion k)} (h : ∀ i j, A.Reg fun s => G s i j) : A.Reg fun s => (G s).det :=
  fun_det_mem (C := A.regRing) h

@[fun_prop] theorem reg_sum {ι : Type} {v : ι → S → F.UnramifiedCompletion k} {I : Finset ι} (h : ∀ i, A.Reg (v i)) : A.Reg fun s => ∑ i ∈ I, v i s :=
  fun_sum_mem (C := A.regRing) h

@[fun_prop] theorem Reg.frob (h : A.Reg v) : A.Reg fun s => F.σK k (v s) :=
  let ⟨N, a, m, e⟩ := h; ⟨N, fun s => (a s).σ, fun i => pow_mem (m i) _, fun s m => by simpa using congrArg (F.σK k) (e s m)⟩

theorem Reg.of_frob (h : A.Reg fun s => F.σK k (v s)) : A.Reg v := by
  obtain ⟨N, a, m, e⟩ := h
  obtain ⟨a, rfl⟩ := Witt.σ_bijective.2.comp_left a
  exact ⟨N, a, fun i => A.of_pow (e := F.f) (m i), fun s m => (F.σK k).injective (by simpa using e s m)⟩

theorem Reg.exists_integral (h : A.Reg v) : A.Closed {s | v s ∈ (algebraMap (F.W k) _).range} ∧
    ∃ w : A.W, ∀ s ∈ A.pts, ∀ a, algebraMap _ _ a = v s → ev s w = a := by
  obtain ⟨N, w, m, e⟩ := h
  have key (s) (m : s ∈ A.pts) (a) : algebraMap _ _ a = v s ↔ w s = .ϖ _ ^ N * a := by
    simp [← (IsFractionRing.injective (F.W k) (F.UnramifiedCompletion k)).eq_iff, e s m, algebraMap_ϖK, ϖK_ne_zero, eq_comm (a := v s)]
  choose g r u using fun i => exists_root (m (i + N)) N
  refine ⟨(closed_forall fun i => closed_forall fun _ : i < N => closed_zeros (m i)).congr fun s m => ?_, ⟨fun i => ⟨g i, r i⟩⟩, fun s m a e => ?_⟩
  · exact Witt.mem_tail.symm.trans (Witt.pow_dvd_iff.symm.trans (exists_congr (key s m)).symm)
  · have := A.char
    ext i
    exact iterateFrobenius_inj k F.p N ((congrFun (u i) s).trans (by simp [(key s m a).1 e, Witt.coeff_ϖ_pow_mul, iterateFrobenius_def]))

theorem Reg.exists_part (h : A.Reg v) :
    ∃ w : S → F.W k, (A.Reg fun s => algebraMap _ _ (w s)) ∧ (fun s => (w s).res) ∈ A.ring ∧ ∀ s ∈ A.pts, ∀ a, algebraMap _ _ a = v s → w s = a :=
  let ⟨w, e⟩ := h.exists_integral.2; ⟨(ev · w), reg_of_digits fun i => (w.coeff i).2, (w.coeff 0).2, e⟩

theorem Reg.lift {c : A.Closed T} (h : c.sub.Reg v) : ∃ w, A.Reg w ∧ ∀ s ∈ A.pts, s ∈ T → w s = v s := by
  obtain ⟨N, w, m, e⟩ := h
  choose g r u using m
  refine ⟨_, (reg_const (F.ϖK k ^ N)⁻¹).mul (reg_of_digits (w := fun s => ⟨(g · s)⟩) r), fun s m t => ?_⟩
  simp [u _ s m t, e s ⟨m, t⟩, ϖK_ne_zero]

theorem Reg.glue (c : A.Closed T) (d : A.Closed U) (h : A.Reg v) (h' : A.Reg w) (e : ∀ s ∈ A.pts, s ∈ T → s ∈ U → v s = w s) :
    ∃ u, A.Reg u ∧ ∀ s ∈ A.pts, (s ∈ T → u s = v s) ∧ (s ∈ U → u s = w s) := by
  obtain ⟨N, a, m, u⟩ := A.regRing.sub_mem h h'
  choose g r l using fun i => c.glue d (m i) (zero_mem _) fun s m t t' => by simp [show a s = 0 by simpa [e s m t t'] using u s m]
  refine ⟨_, ((reg_const (F.ϖK k ^ N)⁻¹).mul (reg_of_digits (w := fun s => ⟨(g · s)⟩) r)).add h', fun s m => ⟨fun t => ?_, fun t => ?_⟩⟩
  · simp [(l _ s m).1 t, u s m, ϖK_ne_zero]
  · simp [show (⟨(g · s)⟩ : F.W k) = 0 from Witt.ext (funext fun i => (l i s m).2 t)]

theorem inv_mem {p : ℕ} {A : Affine k p S} (m : f ∈ A.ring) (h : ∀ s ∈ A.pts, f s ≠ 0) : f⁻¹ ∈ A.ring :=
  of_local fun s a => ⟨f, m, A.congr (one_mem _) fun s a => by simp [h s a], h s a⟩

end Affine

end RamanujanBound
