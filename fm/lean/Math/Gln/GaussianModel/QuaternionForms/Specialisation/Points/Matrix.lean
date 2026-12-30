import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Embedding
import Gln.GaussianModel.QuaternionForms.Specialisation.Place.Main

noncomputable section
namespace QuaternionForms.SpecialPoints
open GaussianFoundations GaussianFoundations.Laurent Function Lin.Sub
open GaussianFoundations.Galois (Point SitedFieldEmbedding)

variable {A L E ι κ μ : Type} [Ring A] [CField L] [OpField E] {Λ Ω : Lin} [Fintype ι] [Fintype κ] [Fintype μ]

def act (a : A →+* Op Λ) (p : Matrix κ ι A) : (ι → Λ.M) →+ κ → Λ.M :=
  .mk' (fun u k => ∑ i, a (p k i) (u i)) fun _ _ => by ext; simp [Finset.sum_add_distrib]

def null (a : A →+* Op Λ) (p : Matrix κ ι A) : Λ.Sub ι := Op.null fun k i => a (p k i)

section
variable (a : A →+* Op Λ) (b : A →+* Op Ω) {u : ι → Λ.M} {p : Matrix ι ι A}

@[simp] theorem mem_null {p : Matrix κ ι A} : u ∈ null a p ↔ act a p u = 0 := by simp [null, act, funext_iff]

omit [Fintype μ] in
theorem act_mul (q : Matrix μ κ A) (p : Matrix κ ι A) : act a (q * p) u = act a q (act a p u) := by
  ext; simpa [act, Matrix.mul_apply] using Finset.sum_comm

omit [Fintype κ] in
theorem act_sub (p q : Matrix κ ι A) : act a (p - q) u = act a p u - act a q u := by ext; simp [act]

@[simp] theorem act_one [DecidableEq ι] : act a 1 u = u := by ext; simp [act, Matrix.one_apply, DFunLike.ite_apply]

theorem rk_null_add [Ranked Λ] [DecidableEq ι] (i : p * p = p) : rk (null a p) + rk (null a (1 - p)) = Nat.card ι := by
  have s : null a p ⊔ null a (1 - p) = ⊤ := top_unique fun u _ =>
    mem_sup.2 ⟨u - act a p u, by simp [← act_mul, i], act a p u, by rw [mem_null, act_sub, ← act_mul a p, i]; simp, by simp⟩
  have d : null a p ⊓ null a (1 - p) = ⊥ := bot_unique fun u => by simp +contextual [act_sub]
  simp [← rk_sup_add_inf, s, d]

theorem null_le (j : Injective a) (i : p * p = p) {q : Matrix μ κ A} {f : Mat ι κ} (l : null a p ≤ (null a q).comap f) : null b p ≤ (null b q).comap f := by
  classical
  let F : Matrix κ ι A := .of fun k i => f.row k i
  have e {Λ : Lin} (a : A →+* Op Λ) u : act a F u = f.app u := by ext; simp [act, F, Mat.app_eq_sum]
  have z u : act a (q * F * (1 - p)) u = 0 := by
    rw [act_mul, act_mul, e]; exact (mem_null a).1 (mem_comap.1 (l (by simp [act_sub, ← act_mul, i])))
  replace z : q * F * (1 - p) = 0 := Matrix.ext fun k i => j <| Op.ext fun u => by
    generalize q * F * (1 - p) = r at z
    simpa [act, Pi.single_apply, apply_ite] using congrFun (z (Pi.single i u)) k
  intro u m
  have : act b (q * F * (1 - p)) u = 0 := by ext; simp [z, act]
  simpa [act_mul, act_sub, e, (mem_null b).1 m] using this

theorem value_null [Ranked Λ] [Ranked Ω] {x : Spec Λ Ω} (h : ∀ r, HasValue x (a r) (b r)) (i : p * p = p) : x (null a p) = null b p := by
  classical
  have k (q : Matrix ι ι A) {X Y : Λ.Sub ι} : (∀ u ∈ X, act a q u ∈ Y) → ∀ u ∈ x X, act b q u ∈ x Y := HasValue.matrix fun _ _ => h _
  refine le_antisymm (fun u m => ?_) fun u m => ?_
  · simpa using k p (Y := ⊥) (by simp) u m
  · simpa [act_sub, (mem_null b).1 m] using k (1 - p) (X := ⊤) (Y := null a p) (by simp [act_sub, ← act_mul, i]) u (by simp)

end

variable [Tensor Λ] [Tensor Ω]

def onRing (φ : OpsIn E Λ) {R : Type} [NRing R] (f : R →ᵣ E) : R →+* Op Λ := φ.toRingHom.comp f.toRingHom

@[simp] theorem onRing_apply (φ : OpsIn E Λ) {R : Type} [NRing R] (f : R →ᵣ E) (r) : onRing φ f r = φ (f r) := rfl

theorem rank_flat [DecidableEq ι] {R : Type} [NRing R] (φ : OpsIn E Λ) (f : R →ᵣ E) {U : Option (ι ⊕ ι) → Option (ι ⊕ ι) → R} {p : Matrix ι ι R}
    (m : ∀ i j k l, U i j * U k l = if j = k then U i l else 0) (s : ∑ i, U i i = 1) (a : ∀ k i, p k i ⫫ U none none) :
    1 - ‖f (Op.flat U p)‖ = (Fintype.card ι + 1 + rk (null (onRing φ f) p)) * ‖f (U none none)‖ := by
  let χ : R →ᵣ Op Λ := ⟨onRing φ f, by simp⟩
  rw [← φ.rank_map, ← φ.rank_map, ← onRing_apply, Op.map_flat _ U p]
  exact Op.rank_flat (E := fun i j => χ (U i j)) (fun _ _ _ _ => by simp only [← map_mul, m, apply_ite χ, map_zero])
    (by rw [← map_sum, s, _root_.map_one]) fun k i => χ.apart (χ.apart (a k i).symm).symm

variable (z : Special L E) (φ : OpsIn L Λ) (ψ : OpsIn E Ω)

theorem rk_null_le (p : Matrix ι ι (Entire L)) : rk (null (onRing φ (entire L).incl) p) ≤ rk (null (onRing ψ z.hom) p) := by
  classical
  obtain ⟨U, m, s, n⟩ := exists_matrix_units (Const L) (Option (ι ⊕ ι))
  obtain ⟨g, a⟩ := exists_apart_copy (U none none) fun k i => p k i
  let c := (entire L).ofConst.toRingHom.comp (MulSemiringAction.toRingHom 𝔖 _ g)
  have k {E : Type} [OpField E] {Λ : Lin} [Tensor Λ] (φ : OpsIn E Λ) f := rank_flat φ f (U := fun i j => c (U i j)) (p := p)
    (fun _ _ _ _ => by simp only [← map_mul, m, apply_ite c, map_zero]) (by rw [← map_sum, s, _root_.map_one])
    fun k i => ((entire L).ofConst.apart ((a.symm.apply k).apply i).symm).symm
  have e : ‖(entire L).incl (c (U none none))‖ = ‖U none none‖ := rank_smul g (U none none)
  have e' : ‖z.hom (c (U none none))‖ = ‖U none none‖ := (z.rank_const (Const.mem _)).trans e
  have l : 1 - ‖(entire L).incl _‖ ≤ 1 - ‖z.hom (Op.flat (fun i j => c (U i j)) p)‖ := sub_le_sub_left (z.rank_le _) 1
  rw [k φ, k ψ, e, e', mul_le_mul_iff_left₀ (by rw [n]; positivity)] at l
  linarith

theorem rk_null_eq {p : Matrix ι ι (Entire L)} (i : p * p = p) : rk (null (onRing ψ z.hom) p) = rk (null (onRing φ (entire L).incl) p) := by
  classical
  linarith [rk_null_le z φ ψ p, rk_null_le z φ ψ (1 - p), rk_null_add (onRing ψ z.hom) i, rk_null_add (onRing φ (entire L).incl) i]

variable {φ} [Complete Λ] [Products Λ]

theorem exists_null (s : Surjective φ) (X : Λ.Sub ι) : ∃ p : Matrix ι ι (Entire L), p * p = p ∧ null (onRing φ (entire L).incl) p = X := by
  classical
  obtain ⟨a, rfl⟩ : ∃ a : Matrix ι ι L, null φ.toRingHom a = X :=
    let ⟨A, e⟩ := Op.exists_null X; ⟨.of fun i j => surjInv s (A i j), by simpa [null, surjInv_eq s] using e⟩
  obtain ⟨_, -, e, b, rfl⟩ := exists_entire_matrix a
  obtain ⟨q, m, f, c, g⟩ := exists_entire_matrix (1 - b * a)
  obtain ⟨p, k⟩ : ∃ p : Matrix ι ι (Entire L), (entire L).incl.toRingHom.mapMatrix p = 1 - q :=
    ⟨1 - .of fun i j => .mk _ (m i j), by rw [map_sub, _root_.map_one]; rfl⟩
  have i : q * q = q := by nth_rw 2 [g]; rw [← mul_assoc, f, g]
  refine ⟨p, Matrix.map_injective (f := (entire L).incl.toRingHom) (fun _ _ => CSubring.Ty.ext) ?_, ?_⟩
  · simp only [← RingHom.mapMatrix_apply, map_mul, k]; simp [mul_sub, sub_mul, i]
  refine (congrArg (null φ.toRingHom) k).trans (le_antisymm (fun u m => ?_) fun u m => ?_) <;> rw [mem_null] at m ⊢
  · rw [show a = a * (1 - q) by simp [g, mul_sub, ← mul_assoc, e], act_mul, m, map_zero]
  · have : (1 - q) * (1 - b * a) = 0 := by rw [sub_mul, f]; simp
    rw [mul_sub, mul_one, sub_eq_zero] at this
    rw [this, act_mul, act_mul, m, map_zero, map_zero]

omit [Complete Λ] [Products Λ] in
theorem perm_null {R : Type} [NRing R] (φ : OpsIn E Λ) (f : R →ᵣ E) {p : Matrix ι ι R} (i : p * p = p) (g : 𝔖) :
    perm g (null (onRing φ f) p) = null (onRing φ f) (p.map (g • ·)) :=
  value_null (onRing φ f) ((onRing φ f).comp (MulSemiringAction.toRingHom 𝔖 R g)) (x := (perm g).toSpec) (by simp [HasValue]) i

theorem exists_point (s : Surjective φ) : ∃ x : Point Λ Ω, ∀ a : Entire L, HasValue x.toSpec (φ a) (ψ (z a)) := by
  choose p i e using fun (ι : Type) (_ : Finite ι) (X : Λ.Sub ι) => let _ := Fintype.ofFinite ι; exists_null s X
  let F {ι : Type} [Finite ι] (X : Λ.Sub ι) : Ω.Sub ι := let _ := Fintype.ofFinite ι; null (onRing ψ z.hom) (p ι ‹_› X)
  have r {ι : Type} [Finite ι] (X : Λ.Sub ι) : rk (F X) = rk X := let _ := Fintype.ofFinite ι; (rk_null_eq z φ ψ (i ..)).trans (congrArg rk (e ..))
  have l {ι κ μ : Type} [Finite ι] [Fintype κ] [Fintype μ] {X : Λ.Sub ι} {f : Mat ι κ} (q : Matrix μ κ (Entire L))
      (l : X ≤ (null (onRing φ (entire L).incl) q).comap f) : F X ≤ (null (onRing ψ z.hom) q).comap f :=
    let _ := Fintype.ofFinite ι
    null_le (onRing φ (entire L).incl) _ (fun _ _ e => CSubring.Ty.ext (injective φ e)) (i ..) ((e ..).le.trans l)
  refine ⟨⟨⟨⟨F, eq_of_le_of_rk_le le_top (by simp [r]), rk_eq_zero.1 (by simp [r]), fun {_ κ} _ _ _ _ _ h => ?_⟩, r⟩, fun {ι} _ g X => ?_⟩, fun a => ?_⟩
  · let _ := Fintype.ofFinite κ; exact l _ (by rwa [e])
  · let _ := Fintype.ofFinite ι
    refine eq_of_le_of_rk_le (le_trans ?_ (perm_null ψ z.hom (i ..) g).ge) (by simp [r])
    exact (l (f := 1) _ (by rw [← perm_null φ _ (i ι ‹_› X) g, e, comap_one])).trans (comap_one _).le
  · refine eq_of_le_of_rk_le (fun u m => ?_) (by simp [r])
    let q : Matrix Unit (Unit ⊕ Unit) (Entire L) := .of fun _ => Sum.elim (fun _ => a) fun _ => -1
    have k : (φ a).graph ≤ null (onRing φ (entire L).incl) q := fun u m => by
      rw [mem_iff_rel, Op.rel_graph] at m; simp [q, act, funext_iff, m]
    have := (l q (k.trans (comap_one _).ge)).trans (comap_one _).le m
    simpa [q, mem_iff_rel, add_neg_eq_zero] using Op.mem_null.1 this

end QuaternionForms.SpecialPoints
