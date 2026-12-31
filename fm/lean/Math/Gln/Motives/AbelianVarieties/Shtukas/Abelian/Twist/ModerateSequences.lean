import Mathlib

noncomputable section
namespace ShtukaTheory.Abelian.Twist
open Filter Asymptotics Polynomial IsLocalRing

structure Gauge where
  B : ℕ → ℝ
  le (n : ℕ) : (n : ℝ) + 2 ≤ B n

namespace Gauge
variable (G : Gauge)

theorem one_le (n) : 1 ≤ G.B n := by linarith [G.le n, n.cast_nonneg (α := ℝ)]
theorem pos (n) : 0 < G.B n := one_pos.trans_le (G.one_le n)

section
variable {E F : Type} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {k : Type} [NormedField k]

def Mod (f : ℕ → E) : Prop := ∃ c : ℕ, f =O[hyperfilter ℕ] fun n => G.B n ^ c
def Small (f : ℕ → E) : Prop := ∀ c : ℕ, f =O[hyperfilter ℕ] fun n => (G.B n ^ c)⁻¹

theorem mod_const (a : E) : G.Mod fun _ => a := ⟨0, by simpa only [pow_zero] using isBigO_const_one ℝ a _⟩
theorem mod_pow (c : ℕ) : G.Mod fun n => G.B n ^ c := ⟨c, isBigO_refl _ _⟩
theorem mod_self : G.Mod G.B := by simpa using G.mod_pow 1

theorem small_pow : G.Small fun n => (G.B n ^ n)⁻¹ := fun c => .of_bound' <| Nat.hyperfilter_le_atTop <|
  (eventually_ge_atTop c).mono fun n h => by
    have := G.pos n
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    gcongr
    exact G.one_le n

variable {G} {f g : ℕ → E} {f' : ℕ → F} {a b : ℕ → k}

theorem Mod.mono (h : G.Mod f') (le : ∀ n, ‖f n‖ ≤ ‖f' n‖) : G.Mod f := h.imp fun _ => (isBigO_of_le _ le).trans
theorem Small.mono (h : G.Small f') (le : ∀ n, ‖f n‖ ≤ ‖f' n‖) : G.Small f := fun c => (isBigO_of_le _ le).trans (h c)
theorem Mod.le {r : ℕ → ℝ} (h : G.Mod r) (le : ∀ n, ‖f n‖ ≤ r n) : G.Mod f := h.mono fun n => (le n).trans (le_abs_self _)
theorem Small.le {r : ℕ → ℝ} (h : G.Small r) (le : ∀ n, ‖f n‖ ≤ r n) : G.Small f :=
  h.mono fun n => (le n).trans (le_abs_self _)
theorem Mod.norm (h : G.Mod f) : G.Mod (‖f ·‖) := h.mono (by simp)
theorem Small.norm (h : G.Small f) : G.Small (‖f ·‖) := h.mono (by simp)

theorem Mod.add (h : G.Mod f) (k : G.Mod g) : G.Mod fun n => f n + g n := by
  obtain ⟨c, h⟩ := h
  obtain ⟨d, k⟩ := k
  have (e) (le : e ≤ c + d) : (G.B · ^ e) =O[hyperfilter ℕ] (G.B · ^ (c + d)) := isBigO_of_le _ fun n => by
    simpa [abs_of_pos (G.pos n)] using pow_le_pow_right₀ (G.one_le n) le
  exact ⟨c + d, (h.trans (this _ (by omega))).add (k.trans (this _ (by omega)))⟩

theorem Small.add (h : G.Small f) (k : G.Small g) : G.Small fun n => f n + g n := fun c => (h c).add (k c)

theorem Mod.sum {ι : Type} [Fintype ι] {f : ι → ℕ → E} (h : ∀ i, G.Mod (f i)) : G.Mod fun n => ∑ i, f i n := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ G.Mod (fun _ _ => .add) (G.mod_const 0) fun i _ => h i

theorem Small.sum {ι : Type} [Fintype ι] {f : ι → ℕ → E} (h : ∀ i, G.Small (f i)) : G.Small fun n => ∑ i, f i n := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ G.Small (fun _ _ => .add) (fun _ => isBigO_zero _ _) fun i _ => h i

theorem Mod.mul (h : G.Mod a) (l : G.Mod b) : G.Mod fun n => a n * b n := by
  obtain ⟨c, h⟩ := h
  obtain ⟨d, l⟩ := l
  exact ⟨c + d, by simpa only [pow_add] using h.mul l⟩

theorem Mod.pow (h : G.Mod a) (m : ℕ) : G.Mod fun n => a n ^ m := by
  obtain ⟨c, h⟩ := h
  exact ⟨c * m, by simpa only [pow_mul] using h.pow m⟩

theorem Small.mul (h : G.Small a) (l : G.Mod b) : G.Small fun n => a n * b n := fun c => by
  obtain ⟨d, l⟩ := l
  exact ((h (c + d)).mul l).congr_right fun n => by have := G.pos n; rw [pow_add]; field_simp

theorem Small.lt_one (h : G.Small f) : ∀ᶠ n in hyperfilter ℕ, ‖f n‖ < 1 := by
  have t : Tendsto (fun n => G.B n ^ 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [G.le n]) tendsto_natCast_atTop_atTop
  exact ((h 1).norm_left.trans_tendsto (t.inv_tendsto_atTop.mono_left Nat.hyperfilter_le_atTop)).eventually
    (gt_mem_nhds one_pos)

end

variable (k : Type) [NormedField k]

def subring : Subring (ℕ → k) where
  carrier := {f | G.Mod f}
  zero_mem' := G.mod_const 0
  one_mem' := G.mod_const 1
  add_mem' := Mod.add
  mul_mem' := Mod.mul
  neg_mem' h := Mod.mono h (by simp)

def Seq : Type := G.subring k
instance : CommRing (G.Seq k) := inferInstanceAs (CommRing (G.subring k))

variable {G k} in
def ev (n : ℕ) : G.Seq k →+* k := (Pi.evalRingHom _ n).comp (G.subring k).subtype

variable {G k} in
def Mod.seq {f : ℕ → k} (h : G.Mod f) : G.Seq k := ⟨f, h⟩

def const : k →+* G.Seq k := (Pi.constRingHom ℕ k).codRestrict (G.subring k) G.mod_const

def null : Ideal (G.Seq k) := RingHom.ker ((Germ.coeRingHom (hyperfilter ℕ : Filter ℕ)).comp (RingHom.pi ev))

instance : (G.null k).IsPrime := RingHom.ker_isPrime _

def Loc : Type := G.Seq k ⧸ G.null k
instance : CommRing (G.Loc k) := inferInstanceAs (CommRing (_ ⧸ _))
instance : IsDomain (G.Loc k) := Ideal.Quotient.isDomain _

variable {G k} {x y : G.Seq k}

def germ : G.Seq k →+* G.Loc k := Ideal.Quotient.mk _

@[simp] theorem ev_seq {f : ℕ → k} (h : G.Mod f) (n) : ev n h.seq = f n := rfl
@[simp] theorem ev_const (a : k) (n) : ev n (G.const k a) = a := rfl
theorem mod_ev (x : G.Seq k) : G.Mod (ev · x) := x.2
@[ext] theorem Seq.ext (h : ∀ n, ev n x = ev n y) : x = y := Subtype.ext (funext h)
theorem germ_surjective : Function.Surjective (germ (G := G) (k := k)) := Ideal.Quotient.mk_surjective

theorem germ_eq : germ x = germ y ↔ ∀ᶠ n in hyperfilter ℕ, ev n x = ev n y :=
  Ideal.Quotient.eq.trans ((RingHom.sub_mem_ker_iff _).trans Germ.coe_eq)

theorem not_isUnit_germ : ¬ IsUnit (germ x) ↔ G.Small (ev · x) := by
  rw [isUnit_iff_exists_inv, germ_surjective.exists]
  simp only [← map_mul, ← map_one germ, germ_eq]
  simp only [map_mul, map_one]
  refine ⟨fun h c => .of_bound' ?_, fun h ⟨y, e⟩ => ?_⟩
  · by_contra n
    rw [← Ultrafilter.eventually_not] at n
    have pos (n) : 0 < ‖G.B n ^ c‖ := norm_pos_iff.2 (pow_pos (G.pos n) c).ne'
    have m : G.Mod fun n => (ev n x)⁻¹ := ⟨c, .of_bound' <| n.mono fun n l => by
      rw [norm_inv] at l ⊢
      exact inv_le_of_inv_le₀ (pos n) (not_le.1 l).le⟩
    exact h ⟨m.seq, n.mono fun n l => mul_inv_cancel₀ fun z => l (by rw [z, norm_zero]; positivity)⟩
  · obtain ⟨n, a, b⟩ := ((h.mul (mod_ev y)).lt_one.and e).exists
    simp [b] at a

instance : IsLocalRing (G.Loc k) := .of_nonunits_add <| germ_surjective.forall₂.2 fun x y a b => by
  rw [← map_add]
  exact not_isUnit_germ.2 ((not_isUnit_germ.1 a).add (not_isUnit_germ.1 b))

variable (G k) in
abbrev Fld := ResidueField (G.Loc k)

def cls : G.Seq k →+* G.Fld k := (residue _).comp germ

theorem cls_surjective : Function.Surjective (cls (G := G) (k := k)) := residue_surjective.comp germ_surjective
theorem cls_eq_zero : cls x = 0 ↔ G.Small (ev · x) := (residue_eq_zero_iff _).trans not_isUnit_germ

theorem norm_root_le {P : k[X]} (m : P.Monic) {z : k} (h : P.IsRoot z) :
    ‖z‖ ≤ ∑ i : Fin P.natDegree, ‖P.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound m.ne_zero).le
  rw [cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  have le : (Finset.range P.natDegree).sup (‖P.coeff ·‖₊) ≤ ∑ i ∈ .range P.natDegree, ‖P.coeff i‖₊ :=
    Finset.sup_le fun i h => Finset.single_le_sum (f := (‖P.coeff ·‖₊)) (by simp) h
  simpa [Finset.sum_range] using NNReal.coe_le_coe.2 (this.trans (add_le_add le le_rfl))

theorem splits [IsAlgClosed k] (P : (G.Loc k)[X]) (m : P.Monic) : P.Splits := by
  induction d : P.natDegree generalizing P with
  | zero => exact .of_natDegree_eq_zero d
  | succ n ih =>
    obtain ⟨Q, e, deg, mQ⟩ := lifts_and_natDegree_eq_and_monic (map_surjective _ germ_surjective P) m
    choose z hz using fun n => IsAlgClosed.exists_root (Q.map (ev n))
      (degree_ne_of_natDegree_ne (n := 0) (by rw [mQ.natDegree_map]; omega))
    have mz : G.Mod z := ((Mod.sum fun i : Fin Q.natDegree => (mod_ev (Q.coeff i)).norm).add (G.mod_const 1)).le fun n => by
      have := norm_root_le (mQ.map (ev n)) (hz n)
      rw [mQ.natDegree_map] at this
      simpa using this
    have r : Q.IsRoot mz.seq := Seq.ext fun n => (eval_map_apply _ _).symm.trans (hz n)
    obtain ⟨R, rfl⟩ := dvd_iff_isRoot.2 (e ▸ r.map (f := germ))
    have mR := (monic_X_sub_C _).of_mul_monic_left m
    rw [(monic_X_sub_C _).natDegree_mul mR, natDegree_X_sub_C] at d
    exact (Splits.X_sub_C _).mul (ih R mR (by omega))

section
open scoped Matrix.Norms.Elementwise
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem norm_le_sum (A : Matrix ι κ k) : ‖A‖ ≤ ∑ x : ι × κ, ‖A x.1 x.2‖ := (Matrix.norm_le_iff (by positivity)).2 fun a b =>
  Finset.single_le_sum (f := fun x : ι × κ => ‖A x.1 x.2‖) (by simp) (Finset.mem_univ (a, b))

theorem mod_matrix (A : Matrix ι κ (G.Seq k)) : G.Mod fun n => A.map (ev n) :=
  (Mod.sum fun x : ι × κ => (mod_ev (A x.1 x.2)).norm).le fun _ => norm_le_sum _

theorem Mod.matrix {A : ℕ → Matrix ι κ k} (h : G.Mod A) : ∃ X : Matrix ι κ (G.Seq k), ∀ n, X.map (ev n) = A n :=
  ⟨.of fun a b => (h.mono (f := (A · a b)) fun _ => Matrix.norm_entry_le_entrywise_sup_norm _).seq, fun _ => rfl⟩

theorem cls_matrix {A B : Matrix ι κ (G.Seq k)} : A.map cls = B.map cls ↔ G.Small fun n => A.map (ev n) - B.map (ev n) := by
  have e (x y : G.Seq k) : cls x = cls y ↔ G.Small (ev · (x - y)) := by rw [← cls_eq_zero, map_sub, sub_eq_zero]
  simp only [← Matrix.ext_iff, Matrix.map_apply, e]
  exact ⟨fun h => (Small.sum fun x : ι × κ => (h x.1 x.2).norm).le fun _ => norm_le_sum _,
    fun h a b => h.mono fun n => Matrix.norm_entry_le_entrywise_sup_norm (A.map (ev n) - B.map (ev n))⟩

theorem germ_matrix {A B : Matrix ι κ (G.Seq k)} :
    A.map germ = B.map germ ↔ ∀ᶠ n in hyperfilter ℕ, A.map (ev n) = B.map (ev n) := by
  simp only [← Matrix.ext_iff, Matrix.map_apply, germ_eq, eventually_all]

end
end Gauge
end ShtukaTheory.Abelian.Twist
