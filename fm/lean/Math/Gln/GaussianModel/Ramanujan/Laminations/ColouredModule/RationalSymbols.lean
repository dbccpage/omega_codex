import Gln.GaussianModel.Ramanujan.Laminations.Defs
import Gln.GaussianModel.Ramanujan.Laminations.Germs.WeakLefschetz

noncomputable section

namespace RamanujanBound.Start

open CategoryTheory TensorProduct Variety Covering

variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω}
  [MulAction Γ Ω] [𝒞.Invariant Γ] {p : ℕ} {F : Fld p}

structure Standard (E : C.Coordinates 𝒞) (c c' : X.Form) (d : X.G) (ι : k →+* k) (w : ℝ) (D : LenCat k) (F : Fld p) where
  D' : LenCat k
  lies : D'.Over F
  T : LenFunctor k D D' w
  R : Type
  [ring : Ring R]
  [algebra : Algebra k R]
  ρ : R →+* End T.toFunctor
  ρ_algebraMap (a : k) (W : D) : NatTrans.app (ρ (algebraMap k R a)) W = ι a • 𝟙 _
  col : 𝒞 → R
  col_top : col ⊤ = 1
  col_inf (A B : 𝒞) : col (A ⊓ B) = col B * col A
  col_sup {A B : 𝒞} : Disjoint A B → col (A ⊔ B) = col A + col B
  rank_col (W : D) (B : 𝒞) : rank (NatTrans.app (ρ (col B)) W) = 𝒞.mass B * len (T.obj W)
  (frame coord : C.Germs (X.A ⊗[k] R))
  frame_mem : frame ∈ C.formal (X.const R) d
  coord_mem : coord ∈ C.formal (X.const R) (c'.deg - d)
  frame_coord : frame * coord = c'.val • 1
  coord_frame : coord * frame = c'.val • 1
  op : E.U →ₗ[k] X.A ⊗[k] R
  op_mem (u : E.U) : op u ∈ X.constDeg R ((c * c').deg - E.deg)
  op_e (B : 𝒞) : C.mapGerms (op.liftBaseChange X.A) (E.e B) = c.val • (coord * C.toGerms (1 ⊗ₜ col B) * frame)
  op_col (u : E.U) (B : 𝒞) : Commute (C.toGerms (op u)) (coord * C.toGerms (1 ⊗ₜ col B) * frame)

attribute [instance] Standard.ring Standard.algebra

theorem exists_twisted (ι : k →+* k) (S : Type) [Ring S] [Algebra k S] :
    ∃ (R : Type) (_ : Ring R) (_ : Algebra k R) (e : R ≃+* S), ∀ (a : k) r, e (a • r) = ι a • e r :=
  ⟨S, _, Algebra.compHom S ι, .refl S, fun _ _ => rfl⟩

section
variable {V R : Type} [AddCommGroup V] [Module k V] [Ring R] [Algebra k R]

theorem toGerms_tmul_one (a : X.A) : C.toGerms (a ⊗ₜ[k] (1 : R)) = a • 1 := by
  rw [← toGerms_one, ← map_smul, Algebra.TensorProduct.one_def, smul_tmul', smul_eq_mul, mul_one]

theorem mapGerms_conj {l l' : V →ₗ[k] R} {r r' : R} (h : ∀ v, l' v = r * l v * r') (φ : C.Germs (X.A ⊗[k] V)) :
    C.mapGerms (l'.baseChange X.A) φ = C.toGerms (1 ⊗ₜ r) * C.mapGerms (l.baseChange X.A) φ * C.toGerms (1 ⊗ₜ r') := by
  rw [toGerms_mul_right, toGerms_mul_left, mapGerms_mapGerms, mapGerms_mapGerms]
  congr 2; ext; simp [h]

end

theorem exists_ring {c' : X.Form} {ι : k →+* k} {w : ℝ} {D D₀ : LenCat k} (S : LenFunctor k D D₀ w) (L : C.Label 𝒞 c' ι D₀ F)
    (O : RandomOps Γ 𝒞 ι L.D' F) : ∃ (T : LenFunctor k D O.D' w) (R : Type) (_ : Ring R) (_ : Algebra k R) (ρ : R →+* End T.toFunctor)
      (j : L.R →ₐ[k] R) (j' : O.R →ₗ[k] R), (∀ a W, NatTrans.app (ρ (algebraMap k R a)) W = ι a • 𝟙 _) ∧ j (L.col ⊤) = 1 ∧
      (∀ A B, j (L.col (A ⊓ B)) = j (L.col B) * j (L.col A)) ∧ (∀ {A B}, Disjoint A B → j (L.col (A ⊔ B)) = j (L.col A) + j (L.col B)) ∧
      (∀ W B, rank (NatTrans.app (ρ (j (L.col B))) W) = 𝒞.mass B * len (T.obj W)) ∧ (∀ B r, j (L.col B) * j' r = j' r * j (L.col B)) ∧
      (∀ B, j' (O.col B) = j (L.col B)) ∧ ∀ γ r, j (L.g γ) * j' r = j' (O.move γ r) * j (L.g γ) := by
  let T := (S.trans L.T).trans O.T
  obtain ⟨R, _, i, e, he⟩ := exists_twisted ι (End T.toFunctor)
  let V (W : D) : Coloured 𝒞 L.D' := ⟨L.T.obj (S.obj W), _, L.rules _, _, fun B => ((L.rank_col _ B).trans (mul_comm ..)).le⟩
  have nat {W W' : Coloured 𝒞 L.D'} (f : W.obj ⟶ W'.obj) (h : ∀ B, W.e B ≫ f = f ≫ W'.e B) (r) : O.ρ W r ≫ O.T.map f = O.T.map f ≫ O.ρ W' r := by
    have := O.natural (γ := 1) (W := W') (W' := W') (f := 𝟙 _) r (by simp [Coloured.IsMap])
    rw [O.T.map_id, Category.comp_id, Category.id_comp] at this
    rw [this]; exact O.natural r (by simpa [Coloured.IsMap] using h)
  let a (r : L.R) : R := e.symm ⟨fun W => O.T.map (NatTrans.app (L.ρ r) (S.obj W)), fun _ _ f =>
    (Functor.whiskerRight (L.ρ r) O.T.toFunctor).naturality (S.map f)⟩
  let b (r : O.R) : R := e.symm ⟨fun W => O.ρ (V W) r, fun W W' f =>
    (nat (W := V W) (W' := V W') (L.T.map (S.map f)) (fun B => (NatTrans.naturality (L.ρ (L.col B)) (S.map f)).symm) r).symm⟩
  let v (r : R) (W : D) : O.T.obj (L.T.obj (S.obj W)) ⟶ O.T.obj (L.T.obj (S.obj W)) := NatTrans.app (e r) W
  have ext {r s : R} (h : ∀ W, v r W = v s W) : r = s := e.injective (NatTrans.ext (funext h))
  have va (r W) : v (a r) W = O.T.map (NatTrans.app (L.ρ r) (S.obj W)) := congrArg (NatTrans.app · W) (e.apply_symm_apply _)
  have vb (r W) : v (b r) W = O.ρ (V W) r := congrArg (NatTrans.app · W) (e.apply_symm_apply _)
  have one (W) : v 1 W = 𝟙 _ := congr(NatTrans.app $(e.map_one) W)
  have mul (r s W) : v (r * s) W = v s W ≫ v r W := congr(NatTrans.app $(e.map_mul r s) W)
  have add (r s W) : v (r + s) W = v r W + v s W := congr(NatTrans.app $(e.map_add r s) W)
  have smul (x : k) (r W) : v (x • r) W = ι x • v r W := congr(NatTrans.app $(he x r) W)
  have alg (x : k) (W) : v (algebraMap k R x) W = ι x • 𝟙 _ := by rw [Algebra.algebraMap_eq_smul_one, smul, one]
  have mul' (r s W) : NatTrans.app (L.ρ (r * s)) W = NatTrans.app (L.ρ s) W ≫ NatTrans.app (L.ρ r) W := congr(NatTrans.app $(L.ρ.map_mul r s) W)
  have add' (r s W) : NatTrans.app (L.ρ (r + s)) W = NatTrans.app (L.ρ r) W + NatTrans.app (L.ρ s) W := congr(NatTrans.app $(L.ρ.map_add r s) W)
  have comm (x : k) : a (algebraMap k _ x) = algebraMap k R x := ext fun W => by simp [va, alg, L.ρ_algebraMap]
  refine ⟨T, R, _, i, e.toRingHom, ⟨.mk' ⟨⟨a, by simpa using comm 1⟩, fun r s => ext fun W => ?_⟩ fun r s => ext fun W => ?_, comm⟩,
    ⟨⟨b, fun r s => ext fun W => ?_⟩, fun x r => ext fun W => ?_⟩, alg, ext fun W => (va ..).trans ?_, fun A B => ext fun W => (va ..).trans ?_,
    fun {A B} d => ext fun W => (va ..).trans ?_, fun W B => (congrArg rank (va (L.col B) W)).trans ?_, fun B r => ext fun W => ?_,
    fun B => ext fun W => (vb ..).trans ((O.ρ_col (V W) B).trans (va ..).symm), fun γ r => ext fun W => ?_⟩
  · change v (a _) W = v (a r * a s) W
    rw [mul, va, va, va, mul', Functor.map_comp]
  · change v (a _) W = v (a r + a s) W
    rw [add, va, va, va, add', Functor.map_add]
  · rw [add, vb, vb, vb, map_add]
  · change v (b _) W = v (x • b r) W
    rw [smul, vb, vb, map_smulₛₗ]
  · rw [one, (L.rules _).top, O.T.map_id]
  · change _ = v (a _ * a _) W
    rw [mul, va, va, (L.rules _).inf, Functor.map_comp]
  · change _ = v (a _ + a _) W
    rw [add, va, va, (L.rules _).sup d, Functor.map_add]
  · rw [rank_map O.T.toFunctor, L.rank_col, len_obj S.toFunctor, T.scales.len_obj, one_mul]
  · change v (a _ * b r) W = v (b r * a _) W
    rw [mul, mul, va, vb]; exact nat ((V W).e B) (fun A => by rw [← (V W).rules.inf, ← (V W).rules.inf, inf_comm]) r
  · change v (a _ * b r) W = v (b _ * a _) W
    rw [mul, mul, va, vb, vb]
    exact O.natural (W := V W) (W' := V W) r fun B => (mul' ..).symm.trans (.trans (by rw [L.g_col]) (mul' ..))

section
variable {S : Type} [Ring S] [Algebra X.A S] {U R : Type} [AddCommGroup U] [Module k U] [Ring R] [Algebra k R]

theorem conj_cancel {g g' : S} (h : g' * g = 1) (a s b : S) : a * g' * (g * s * g') * (g * b) = a * s * b := by
  simp only [mul_assoc, ← mul_assoc g' g, h, one_mul]

theorem commute_conj {a b s t : S} {c : X.A} (h : b * a = c • 1) (e : t * s = s * t) (x : X.A) : Commute (x • (a * s * b)) (a * t * b) := by
  have h (φ ψ) : a * φ * b * (a * ψ * b) = c • (a * (φ * ψ) * b) := by simp [mul_assoc, ← mul_assoc b a, h]
  exact .smul_left ((h ..).trans (.trans (by rw [e]) (h ..).symm)) _

theorem exists_op [Algebra k S] [IsScalarTower k X.A S] (i : X.A ⊗[k] R →ₗ[X.A] S) (σ : X.A ⊗[k] U →ₗ[X.A] S) (a b : S) (x : X.A) {g : X.G}
    (h : ∀ u, ∃ m ∈ X.constDeg R g, x • (a * σ (1 ⊗ₜ u) * b) = i m) : ∃ op : U →ₗ[k] X.A ⊗[k] R,
      (∀ u, op u ∈ X.constDeg R g ∧ i (op u) = x • (a * σ (1 ⊗ₜ u) * b)) ∧ ∀ m, (i ∘ₗ op.liftBaseChange X.A) m = x • a * σ m * b := by
  choose m hm e using h
  let v := Module.Basis.ofVectorSpace k U
  refine ⟨v.constr k fun i => m (v i), (and_iff_left_of_imp fun key m => ?_).2 fun u => ?_⟩
  · induction m with
    | tmul c u => rw [tmul_eq_smul_one_tmul]; simp only [map_smul]; simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_one_tmul, (key u).2]; simp
    | add _ _ a b => simp only [map_add, a, b, mul_add, add_mul]
  induction v.mem_span u using Submodule.span_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; rw [v.constr_basis]; exact ⟨hm _, (e _).symm⟩
  | zero => simp
  | add _ _ _ _ a b => rw [map_add]; exact ⟨add_mem a.1 b.1, by simp only [map_add, tmul_add, a.2, b.2, mul_add, add_mul, smul_add]⟩
  | smul c _ _ a => rw [map_smul]; exact ⟨Submodule.smul_mem _ c a.1, by
      rw [i.map_smul_of_tower, a.2, tmul_smul, σ.map_smul_of_tower, mul_smul_comm, smul_mul_assoc, smul_comm]⟩

theorem smul_conj (x c : X.A) (a b : S) (i : X.A ⊗[k] R →ₗ[X.A] S) (r : R) : x • a * i (c ⊗ₜ r) * b = (x * c) • (a * i (1 ⊗ₜ r) * b) := by
  rw [tmul_eq_smul_one_tmul c, map_smul]; simp [smul_smul, mul_comm]

variable {c c' : X.Form} {ι : k →+* k} {D : LenCat k}

theorem exists_frame (L : C.Label 𝒞 c' ι D F) (j : L.R →ₐ[k] R) : ∃ a ∈ C.formal (X.const R) (c'.deg - L.deg), ∃ b ∈ C.formal (X.const R) L.deg,
    b * a = c'.val • 1 ∧ a * b = c'.val • 1 ∧
      ∀ γ, C.shift γ a = a * C.toGerms (1 ⊗ₜ j (L.g γ⁻¹)) ∧ C.shift γ b = C.toGerms (1 ⊗ₜ j (L.g γ)) * b := by
  have mul := mapGerms_mul (C := C) (l := j.toLinearMap.baseChange X.A) (map_mul (Algebra.TensorProduct.map (.id X.A X.A) j))
  have one : C.mapGerms (j.toLinearMap.baseChange X.A) (C.toGerms (c'.val ⊗ₜ 1)) = c'.val • 1 := by
    rw [← toGerms_tmul_one, ← map_one j]; rfl
  refine ⟨_, mapGerms_const_mem j.toLinearMap L.coord_mem, _, mapGerms_const_mem j.toLinearMap L.frame_mem, ?_, ?_, fun γ => ⟨?_, ?_⟩⟩
  · rw [← mul, L.frame_coord, one]
  · rw [← mul, L.coord_frame, one]
  · rw [shift_mapGerms, L.coord_shift, mul]; rfl
  · rw [shift_mapGerms, L.frame_shift, mul]; rfl

theorem exists_symbols {E : C.Coordinates 𝒞} (O : E.Symbols c ι D F) (j : O.R →ₗ[k] R) : ∃ σ : X.A ⊗[k] E.U →ₗ[X.A] C.Germs (X.A ⊗[k] R),
    (∀ u, σ (1 ⊗ₜ u) ∈ C.formal (X.const R) (c.deg - E.deg)) ∧ (∀ B, C.bind σ (E.e B) = C.toGerms (c.val ⊗ₜ j (O.col B))) ∧
    (∀ γ u {g g'}, (∀ r, j (O.move γ r) = g * j r * g') → C.shift γ (σ (1 ⊗ₜ u)) = C.toGerms (1 ⊗ₜ g) * σ (1 ⊗ₜ u) * C.toGerms (1 ⊗ₜ g')) ∧
    ∀ u {t}, (∀ r, t * j r = j r * t) → C.toGerms (1 ⊗ₜ t) * σ (1 ⊗ₜ u) = σ (1 ⊗ₜ u) * C.toGerms (1 ⊗ₜ t) := by
  refine ⟨C.mapGerms (j.baseChange X.A) ∘ₗ O.σ.liftBaseChange X.A, ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.liftBaseChange_one_tmul]
  refine ⟨fun u => mapGerms_const_mem j (O.σ_mem u), fun B => by rw [← mapGerms_bind, O.σ_e]; rfl, fun γ u g g' h => ?_, fun u t h => ?_⟩
  · rw [shift_mapGerms, O.σ_shift, mapGerms_mapGerms, ← LinearMap.baseChange_comp]; exact mapGerms_conj h _
  · rw [toGerms_mul_right, toGerms_mul_left, mapGerms_mapGerms, mapGerms_mapGerms]
    congr 2; ext; simp [h]

end

theorem exists_standard [X.Projective] (w : X.WeakLefschetz₃ C.I) (Λ : C.Lamination 𝒞 F) : ∃ (s : X.Form) (x : X.Point), s.val ∉ x.ideal ∧
    ∀ ι, ∀ w ≥ 0, ∀ D : LenCat k, D.Over F → Nonempty (Standard Λ.toCoordinates (s * Λ.c) Λ.c' Λ.frameDeg ι w D F) := by
  obtain ⟨x, z⟩ := w.nonempty
  obtain ⟨s, hs, lef⟩ := exists_rational w (Λ.c'.deg + (Λ.c.deg - Λ.deg)) z
  refine ⟨s, x, hs, fun ι w l D o => ?_⟩
  obtain ⟨D₀, o, ⟨S⟩⟩ := o.exists_scale l
  obtain ⟨L, d⟩ := Λ.label ι D₀ o
  obtain ⟨O⟩ := Λ.symbols ι L.D' L.lies
  obtain ⟨T, R, _, _, ρ, j, j', alg, top, inf, sup, rk, col, same, move⟩ := exists_ring S L O.toRandomOps
  obtain ⟨a, ha, b, hb, ba, ab, shift⟩ := exists_frame L j
  obtain ⟨σ, mem, σe, σs, σc⟩ := exists_symbols O j'
  obtain ⟨op, key, all⟩ := exists_op C.toGerms σ a b s.val fun u => lef R _ (mul_mem_formal (mul_mem_formal ha (mem u) rfl) hb) fun γ => by
    rw [shift_mul, shift_mul, (shift γ).1, (shift γ).2, σs γ u (g := j (L.g γ)) (g' := j (L.g γ⁻¹)) fun r => by simp [move, mul_assoc, ← map_mul]]
    refine conj_cancel ?_ ..
    rw [← toGerms_mul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_mul]; rfl
  refine ⟨⟨O.D', O.lies, T, R, ρ, alg, fun B => j (L.col B), top, inf, sup, rk, b, a, d ▸ hb, d ▸ ha, ba, ab, op,
    fun u => by convert (key u).1 using 2; simp; abel, fun B => ?_, fun u B => ?_⟩⟩
  · rw [mapGerms_eq_bind, mul_bind all, σe, same]; exact smul_conj ..
  · rw [(key u).2]; exact commute_conj ba (σc u (col B)) _

end RamanujanBound.Start
