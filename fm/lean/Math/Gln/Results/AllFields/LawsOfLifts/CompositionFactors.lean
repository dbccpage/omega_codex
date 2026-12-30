import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.SemisimpleDecomposition
import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.BurnsideBlocks

set_option autoImplicit false

open Matrix Kronecker

namespace SectionsAndComplements.Close.LawsOfLifts.Lin
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.IsobaricReciprocityDirectSums.SemiLin

variable {G H : Type} [Group G] [Group H] {m n l : ℕ}

def Piece (τ : G →* GL (Fin m) ℂ) (a : G →* GL (Fin n) ℂ) : Prop :=
  ∃ L : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ, ∀ g, (a g).val = L (τ g).val

section
variable {τ : G →* GL (Fin m) ℂ} {a : G →* GL (Fin n) ℂ}

theorem Piece.trans {b : G →* GL (Fin l) ℂ} : Piece τ a → Piece a b → Piece τ b := fun ⟨L, h⟩ ⟨L', h'⟩ => ⟨L' ∘ₗ L, fun g => (h' g).trans (congrArg L' (h g))⟩

theorem Piece.comp (φ : H →* G) : Piece τ a → Piece (τ.comp φ) (a.comp φ) := fun ⟨L, h⟩ => ⟨L, fun _ => h _⟩

theorem Piece.one {g : G} : Piece τ a → τ g = 1 → a g = 1 := fun ⟨L, h⟩ e => Units.ext (by rw [h, e, ← map_one τ, ← h, map_one])

theorem Piece.mem {X : Type} {S : Subalgebra ℂ (X → ℂ)} (φ : X → G) (h : Piece τ a) (s : ∀ i j, (fun x => (τ (φ x)).val i j) ∈ S) (i j) :
    (fun x => (a (φ x)).val i j) ∈ S := by
  obtain ⟨L, h⟩ := h
  have e : (fun x => (a (φ x)).val i j) = ∑ u, ∑ v, L (single u v 1) i j • fun x => (τ (φ x)).val u v := by
    funext x
    have (u v : Fin m) : single u v ((τ (φ x)).val u v) = (τ (φ x)).val u v • single u v (1 : ℂ) := by simp
    rw [h, congrArg L (matrix_eq_sum_single _)]
    simp only [this, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [e]
  exact sum_mem fun u _ => sum_mem fun v _ => S.smul_mem (s u v) _

theorem piece (p : Matrix (Fin n) (Fin m) ℂ) (s : Matrix (Fin m) (Fin n) ℂ) (h : ∀ g, (a g).val = p * (τ g).val * s) : Piece τ a :=
  ⟨⟨⟨fun M => p * M * s, fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => by simp⟩, h⟩

theorem burnside (h : IsIrreducible a) (M : Matrix (Fin n) (Fin n) ℂ) : M ∈ Submodule.span ℂ (Set.range fun g => (a g).val) := by
  obtain ⟨B, hB⟩ := SatoTateMaximalCompact.Blocks.exists_alg (S := Set.range fun g => (a g).val) ⟨1, by simp⟩ (by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x * y, by simp⟩)
  have : Nonempty (Fin n) := ⟨⟨0, h.1⟩⟩
  have : IsSimpleModule B (Fin n → ℂ) := (isSimpleModule_iff _ _).2 ⟨fun W => by
    simpa using h.2 (W.restrictScalars ℂ) fun g v hv => W.smul_mem ⟨_, (hB _).2 (Submodule.subset_span ⟨g, rfl⟩)⟩ hv⟩
  obtain ⟨r, e⟩ := SatoTateMaximalCompact.Blocks.burnside (R := B) (toLin' M)
  rw [show M = r.1 from ext_mulVec e]
  exact (hB _).1 r.2
end

theorem charpoly_eq {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {T : Matrix κ ι ℂ} (h : Function.Bijective T.mulVecLin)
    {M : Matrix κ κ ℂ} {N : Matrix ι ι ℂ} (e : M * T = T * N) : M.charpoly = N.charpoly := by
  rw [← charpoly_toLin', ← charpoly_toLin', ← (LinearEquiv.ofBijective _ h).charpoly_conj]
  refine congrArg _ (LinearMap.ext fun v => ?_)
  obtain ⟨u, rfl⟩ := (LinearEquiv.ofBijective _ h).surjective v
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  show M *ᵥ T *ᵥ u = T *ᵥ N *ᵥ u
  rw [mulVec_mulVec, mulVec_mulVec, e]

theorem mulVec_kronecker (T : Matrix (Fin m) (Fin n × Fin l) ℂ) (u : Fin n × Fin l → ℂ) (i j x) :
    (T *ᵥ (single i j (1 : ℂ) ⊗ₖ (1 : Matrix (Fin l) (Fin l) ℂ)) *ᵥ u) x = ∑ k, u (j, k) * T x (i, k) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, single_apply, one_apply, ite_and, mul_comm]

theorem peel (τ : G →* GL (Fin m) ℂ) (pos : 0 < m) : ∃ (n l : ℕ) (a : G →* GL (Fin n) ℂ) (b : G →* GL (Fin l) ℂ) (s : Matrix (Fin m) (Fin n) ℂ),
    IsIrreducible a ∧ Piece τ a ∧ Piece τ b ∧ s ≠ 0 ∧ (∀ g, (τ g).val * s = s * (a g).val) ∧ ∀ g, (τ g).val.charpoly = (a g).val.charpoly * (b g).val.charpoly := by
  have : Nonempty (Fin m) := ⟨⟨0, pos⟩⟩
  obtain ⟨W, ⟨st, ne⟩, min⟩ := exists_minimal_of_wellFoundedLT (fun W : Submodule ℂ (Fin m → ℂ) => Stable (fun g => (τ g).val) W ∧ W ≠ ⊥)
    ⟨⊤, fun _ _ _ => trivial, top_ne_bot⟩
  obtain ⟨W', c⟩ := W.exists_isCompl
  obtain ⟨q, mem, fix, -⟩ := exists_proj (T := Empty.elim) nofun nofun c
  have qq : q * q = q := ext_mulVec fun v => by rw [← mulVec_mulVec, fix _ (mem v)]
  obtain ⟨n, p, s, ps, sp⟩ := exists_factor q qq
  obtain ⟨l, p', s', ps', sp'⟩ := exists_factor (1 - q) (by rw [mul_sub, mul_one, sub_mul, one_mul, qq, sub_self, sub_zero])
  have ms (x) : s *ᵥ x ∈ W := by
    have := mem (s *ᵥ x)
    rwa [mulVec_mulVec, ← sp, Matrix.mul_assoc, ps, Matrix.mul_one] at this
  have sub (g) : (τ g).val * s = s * (p * (τ g).val * s) := ext_mulVec fun x => by
    rw [Matrix.mul_assoc p, ← Matrix.mul_assoc s, sp, ← mulVec_mulVec _ q, ← mulVec_mulVec, fix _ (st g _ (ms x))]
  have z : p' * s = 0 := by
    rw [← Matrix.one_mul p', ← ps', Matrix.mul_assoc p', sp', Matrix.mul_assoc, Matrix.sub_mul, ← sp, Matrix.mul_assoc, ps, Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.mul_zero]
  have z' : p * s' = 0 := by
    rw [← Matrix.mul_one s', ← ps', ← Matrix.mul_assoc s', sp', ← Matrix.mul_assoc, Matrix.mul_sub, ← sp, ← Matrix.mul_assoc, ps, Matrix.mul_one, Matrix.one_mul, sub_self, Matrix.zero_mul]
  have low (g) : p' * (τ g).val * s = 0 := by rw [Matrix.mul_assoc, sub, ← Matrix.mul_assoc, z, Matrix.zero_mul]
  have quo (g) : p' * (τ g).val * s' * p' = p' * (τ g).val := by
    rw [Matrix.mul_assoc, sp', Matrix.mul_sub, ← sp, ← Matrix.mul_assoc, low, Matrix.zero_mul, sub_zero, Matrix.mul_one]
  let a : G →* Matrix (Fin n) (Fin n) ℂ :=
    { toFun g := p * (τ g).val * s
      map_one' := by rw [map_one, Units.val_one, Matrix.mul_one, ps]
      map_mul' g h := by
        rw [map_mul, Units.val_mul, Matrix.mul_assoc (p * (τ g).val) s, ← sub]
        simp only [Matrix.mul_assoc] }
  let b : G →* Matrix (Fin l) (Fin l) ℂ :=
    { toFun g := p' * (τ g).val * s'
      map_one' := by rw [map_one, Units.val_one, Matrix.mul_one, ps']
      map_mul' g h := by rw [map_mul, Units.val_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, quo] }
  have inv (x) : p *ᵥ s *ᵥ x = x := by rw [mulVec_mulVec, ps, one_mulVec]
  have s0 : s ≠ 0 := fun e => ne ((Submodule.eq_bot_iff _).2 fun v hv => by rw [← fix v hv, ← sp, e, Matrix.zero_mul, zero_mulVec])
  have one : fromCols s s' * fromRows p p' = 1 := by rw [fromCols_mul_fromRows, sp, sp', add_sub_cancel]
  have one' : fromRows p p' * fromCols s s' = 1 := by rw [fromRows_mul_fromCols, ps, ps', z, z', fromBlocks_one]
  refine ⟨n, l, a.toHomUnits, b.toHomUnits, s, ⟨Nat.pos_of_ne_zero fun e => s0 ?_, fun U hU => or_iff_not_imp_left.2 fun u => Submodule.eq_top_iff'.2 fun x => ?_⟩,
    piece p s fun _ => rfl, piece p' s' fun _ => rfl, s0, sub, fun g => ?_⟩
  · subst e
    exact Subsingleton.elim _ _
  · refine (min (y := U.map s.mulVecLin) ⟨?_, fun e => u ((Submodule.eq_bot_iff _).2 fun y hy => ?_)⟩ (by rintro _ ⟨y, -, rfl⟩; exact ms y) (ms x)).elim fun y ⟨hy, e⟩ => ?_
    · rintro g _ ⟨y, hy, rfl⟩
      refine ⟨_, hU g y hy, ?_⟩
      show s *ᵥ (p * (τ g).val * s) *ᵥ y = (τ g).val *ᵥ s *ᵥ y
      rw [mulVec_mulVec, mulVec_mulVec, ← sub]
    · rw [← inv y, show s *ᵥ y = 0 from (Submodule.eq_bot_iff _).1 e _ ⟨y, hy, rfl⟩, mulVec_zero]
    · rwa [← inv x, ← e, mulVecLin_apply, inv]
  · rw [charpoly_eq (T := fromCols s s') (N := fromRows p p' * (τ g).val * fromCols s s') (Function.bijective_iff_has_inverse.2 ⟨(fromRows p p' *ᵥ ·),
      fun v => by simp only [mulVecLin_apply, mulVec_mulVec, one', one_mulVec], fun v => by simp only [mulVecLin_apply, mulVec_mulVec, one, one_mulVec]⟩)
      (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, one, Matrix.one_mul]), fromRows_mul, fromRows_mul_fromCols, low, charpoly_fromBlocks_zero₂₁]
    rfl

theorem factors (τ : G →* GL (Fin m) ℂ) : ∃ (c : ℕ) (p : Fin c → ℕ) (a : ∀ j, G →* GL (Fin (p j)) ℂ),
    (∀ g, (τ g).val.charpoly = ∏ j, (a j g).val.charpoly) ∧ ∀ j, IsIrreducible (a j) ∧ Piece τ (a j) := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  obtain rfl | pos := m.eq_zero_or_pos
  · exact ⟨0, nofun, nofun, fun g => by simp [charpoly], nofun⟩
  obtain ⟨n, l, a, b, -, irr, pa, pb, -, -, e⟩ := peel τ pos
  have dim := congrArg Polynomial.natDegree (e 1)
  simp only [(charpoly_monic _).natDegree_mul (charpoly_monic _), charpoly_natDegree_eq_dim, Fintype.card_fin] at dim
  obtain ⟨c, p, a', e', h⟩ := ih l (by have := irr.1; omega) b
  exact ⟨c + 1, Fin.cons n p, Fin.cons a a', fun g => by rw [e, e', Fin.prod_univ_succ]; rfl, Fin.cons ⟨irr, pa⟩ fun j => ⟨(h j).1, pb.trans (h j).2⟩⟩

theorem product {τ : G × H →* GL (Fin m) ℂ} (irr : IsIrreducible τ) : ∃ (p q : ℕ) (a : G →* GL (Fin p) ℂ) (b : H →* GL (Fin q) ℂ),
    Piece (τ.comp (.inl G H)) a ∧ Piece (τ.comp (.inr G H)) b ∧ ∀ g h, (τ (g, h)).val.charpoly = ((a g).val ⊗ₖ (b h).val).charpoly := by
  obtain ⟨p, -, a, -, s, ia, pa, -, s0, sub, -⟩ := peel (τ.comp (.inl G H)) irr.1
  have mul (g h g' h') : (τ (g, h)).val * (τ (g', h')).val = (τ (g * g', h * h')).val := congrArg Units.val (map_mul τ (g, h) (g', h')).symm
  let M : Submodule ℂ (Matrix (Fin m) (Fin p) ℂ) :=
    { carrier := {X | ∀ g, (τ (g, 1)).val * X = X * (a g).val}
      add_mem' x y g := by rw [Matrix.mul_add, Matrix.add_mul, x, y]
      zero_mem' g := by simp
      smul_mem' c _ x g := by rw [Matrix.mul_smul, Matrix.smul_mul, x] }
  let act : H →* Module.End ℂ M :=
    { toFun h :=
        { toFun X := ⟨(τ (1, h)).val * X.val, fun g => by
            rw [Matrix.mul_assoc, ← X.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul, mul, mul_one, one_mul, mul_one, one_mul]⟩
          map_add' _ _ := Subtype.ext (Matrix.mul_add ..)
          map_smul' _ _ := Subtype.ext (Matrix.mul_smul ..) }
      map_one' := LinearMap.ext fun X => Subtype.ext (show (τ 1).val * X.val = X.val by simp)
      map_mul' h h' := LinearMap.ext fun X => Subtype.ext (show (τ (1, h * h')).val * X.val = (τ (1, h)).val * ((τ (1, h')).val * X.val) by
        rw [← Matrix.mul_assoc, mul, mul_one]) }
  let e := Module.finBasis ℂ M
  let b := ((LinearMap.toMatrixAlgEquiv e).toMonoidHom.comp act).toHomUnits
  have bv (h l k) : (b h).val l k = e.repr (act h (e k)) l := LinearMap.toMatrixAlgEquiv_apply ..
  obtain ⟨π, hπ⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  let T : Matrix (Fin m) (Fin p × Fin (Module.finrank ℂ M)) ℂ := of fun x i => (e i.2).val x i.1
  have tw (g h) : (τ (g, h)).val * T = T * (a g).val ⊗ₖ (b h).val := by
    ext x ⟨i, k⟩
    have : (τ (g, h)).val * (e k).val = (∑ l, (b h).val l k • e l).val * (a g).val := by
      simp only [bv, e.sum_repr]
      rw [← (act h (e k)).2 g]
      show _ = _ * (_ * _)
      rw [← Matrix.mul_assoc, mul, mul_one, one_mul]
    refine (congrFun₂ this x i).trans ?_
    simp only [T, mul_apply, Fintype.sum_prod_type, Submodule.coe_sum, Submodule.coe_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
      of_apply, kroneckerMap_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨p, _, a, b, pa, ⟨⟨⟨fun A => of fun l k => e.repr (π (A * (e k).val)) l, fun _ _ => ?_⟩, fun _ _ => ?_⟩, fun h => ?_⟩,
    fun g h => charpoly_eq ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, LinearMap.range_eq_top.1 ((irr.2 _ ?_).resolve_left fun z => s0 ?_)⟩ (tw g h)⟩
  · ext; simp [Matrix.add_mul]
  · ext; simp
  · ext l k
    exact (bv h l k).trans (congrArg (e.repr · l) (LinearMap.congr_fun hπ (act h (e k))).symm)
  · have key (A : Matrix (Fin p) (Fin p) ℂ) : T *ᵥ (A ⊗ₖ (1 : Matrix (Fin (Module.finrank ℂ M)) _ ℂ)) *ᵥ u = 0 := by
      induction burnside ia A using Submodule.span_induction with
      | mem _ x =>
        obtain ⟨g, rfl⟩ := x
        rw [← Units.val_one, ← map_one b, mulVec_mulVec, ← tw, ← mulVec_mulVec, show T *ᵥ u = 0 from hu, mulVec_zero]
      | zero => rw [zero_kronecker, zero_mulVec, mulVec_zero]
      | add _ _ _ _ x y => rw [add_kronecker, add_mulVec, mulVec_add, x, y, add_zero]
      | smul c _ _ x => rw [smul_kronecker, smul_mulVec, mulVec_smul, x, smul_zero]
    funext ⟨j, k⟩
    refine Fintype.linearIndependent_iff.1 e.linearIndependent (fun k => u (j, k)) (Subtype.ext (Matrix.ext fun x i => .trans ?_ (congrFun (key (single i j 1)) x))) k
    rw [mulVec_kronecker, Submodule.coe_sum, Matrix.sum_apply]
    rfl
  · rintro ⟨g, h⟩ _ ⟨u, rfl⟩
    exact ⟨((a g).val ⊗ₖ (b h).val) *ᵥ u, by simp only [mulVecLin_apply, mulVec_mulVec, tw]⟩
  · have z' : T = 0 := toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 z)
    have z (k) : e k = 0 := Subtype.ext (Matrix.ext fun x i => congrFun₂ z' x (i, k))
    refine congrArg Subtype.val ((e.sum_repr ⟨s, sub⟩).symm.trans (Finset.sum_eq_zero fun k _ => ?_))
    rw [z, smul_zero]

end SectionsAndComplements.Close.LawsOfLifts.Lin
