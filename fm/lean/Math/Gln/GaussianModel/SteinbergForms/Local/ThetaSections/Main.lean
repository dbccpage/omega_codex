import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.Existence
import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.TaylorLogarithmKernels
import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.SkolemNoether

noncomputable section
namespace SteinbergForms.Local.Choice
open Abelian LocalThetaSections Filter Topology GaussianFoundations Maass RankTwoForms Set NumberField Lin.Sub
open SteinbergRankThree.Half (Cl)
open Fintype (card)
open scoped Matrix ComplexOrder

variable [Datum] [SteinbergRankThree.Datum] (c : Choice) {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {G : (Full D)ˣ} {B : GL (Fin n) Qbar} {o : Fin n} {w : ℝ}

def Conj (Z : GL (Fin n) Cl) : Prop := ∀ d, (CM.algebraicMatrixRep d).map c.num * Z.1 = Z.1 * (c.𝔭.mat d).map (algebraMap ℚ_[ℓ] Cl)

theorem exists_conj : ∃ Z, c.Conj Z := LocalThetaSections.exists_conj (c.num.comp CM.baseFieldEmbedding₂) (c.num.mapMatrix.comp CM.algebraicMatrixRep) ((algebraMap ℚ_[ℓ] Cl).mapMatrix.comp c.𝔭.mat)
  (fun a => by simp [CM.algebraicMatrixRep, CM.baseFieldEmbedding₂, Matrix.algebraMap_eq_diagonal]) fun a => by simp [c.𝔭.mat_algebraMap, c.num_embF, Matrix.algebraMap_eq_diagonal]

def IsAlgebraicDirection (v : Fin n → Qbar) (x : Fin n → ℚ_[ℓ]) : Prop := ∃ Z, c.Conj Z ∧ (c.num ∘ v) ᵥ* Z.1 = algebraMap _ _ ∘ x

theorem coord_eq (d k) : c.setup.coord d k = embeddingQbar k.1.1 (matM d k.2 k.1.2) := by simp [setup, farPower, power]

open Classical in
theorem long_columns {Q} (q : c.setup.Coord (c.frame G 0) Q) (h : c.IsAlgebraicDirection (B.1 0) ((contra (c.𝔭.full.glAt G)).1.col o)) :
    ∃ Z : GL (Fin n) ℂ_[ℓ], Q.submatrix id (fun j => .inl (j, o)) = ((CM.axes B).map (toP c.num)).submatrix id (CM.column, ·) * Z.1 := by
  obtain ⟨Z, z, v⟩ := h
  let X := c.entries (c.𝔭.full.glAt G)
  have bd (k) : ∃ C, ∀ d ∈ c.wide (c.away G), ‖∑ j, X d j • Q k (.inl j) - toP c.num (c.setup.coord d k)‖ ≤ C := ⟨∑ j, ‖Q k (.inr j)‖, fun d m => by
    rw [← show _ = toP c.num (c.setup.coord d k) from congrFun (q d) k]
    simpa [-entries_apply, X, Matrix.mulVec, dotProduct, frame, join_apply, mul_comm (Q k _), ← Algebra.smul_def] using norm_sum_le_of_le .univ fun j _ =>
      (norm_smul _ (Q k (.inr j))).trans_le (mul_le_of_le_one_left (norm_nonneg _) (mem_lev.1 ((c.rest_spec _).int d m) j))⟩
  refine ⟨.map (algebraMap Cl _) Z, Matrix.ext fun ⟨⟨p, t⟩, i⟩ j => ?_⟩
  obtain ⟨C, l⟩ := bd ((p, t), i)
  obtain rfl | e := eq_or_ne p CM.place
  · let Y := (c.𝔭.full.glAt G)⁻¹.1.map (algebraMap ℚ_[ℓ] Cl) * Z⁻¹.1
    have y : Y o t = c.num (B.1 0 t) := congr(($v ᵥ* Z⁻¹.1) t).symm.trans (by rw [Matrix.vecMul_vecMul, Z.mul_inv, Matrix.vecMul_one]; rfl)
    have f (d) : (CM.algebraicMatrixRep d).map c.num = Z.1 * (c.𝔭.mat d * (c.𝔭.full.glAt G).1).map (algebraMap ℚ_[ℓ] Cl) * Y := by
      rw [mul_assoc, ← mul_assoc _ _ Z⁻¹.1, ← Matrix.map_mul, Units.mul_inv_cancel_right, ← mul_assoc, ← z, Units.mul_inv_cancel_right]
    have := eq_zero_of_bounded (c.dense G) (c := fun j => Q ((CM.place, t), i) (.inl j) - algebraMap Cl _ (Z.1 i j.1 * Y j.2 t)) fun d m => le_trans (le_of_eq (by
      rw [coord_eq, toP, RingHom.comp_apply, show c.num (embeddingQbar CM.place (matM d i t)) = _ from congr($(f d) i t)]
      simp only [smul_sub, Finset.sum_sub_distrib, Matrix.mul_apply (N := Y), Matrix.mul_apply (M := Z.1), Finset.sum_mul, map_sum]; congr 2
      rw [Fintype.sum_prod_type_right]
      simp only [Algebra.smul_def, entries_apply, Matrix.map_apply, map_mul, ← IsScalarTower.algebraMap_apply]; congr! 2; ring)) (l d m)
    simpa [sub_eq_zero, y, Matrix.mul_apply, CM.axes, apply_ite, toP, mul_comm] using congrFun this (j, o)
  obtain ⟨x, ne⟩ : ∃ x : 𝓞 F, embeddingQbar p (algebraMap F M x) ≠ CM.baseFieldEmbedding₂ x := not_forall.1 fun h => e <| DFunLike.ext _ _ fun a => by
    simpa [CM.baseFieldEmbedding₂, complexEmbeddingOver_algebraMap, InfinitePlace.norm_embedding_eq] using congr(‖toC ($(emb_ext (σ := (embeddingQbar p).comp (algebraMap F M)) (τ := CM.baseFieldEmbedding₂) h) a)‖)
  have := eq_zero_of_bounded (c.dense G) (c := fun j => toP c.num (embeddingQbar p (algebraMap F M x) - CM.baseFieldEmbedding₂ x) * Q ((p, t), i) (.inl j)) fun d m => le_trans (le_of_eq (by
    have a (j) : X (x.1 • d) j = c.𝔭.emb x * X d j := by simp [X, SplitPrime.mat_smul]; exact .inl rfl
    have b : toP c.num (CM.baseFieldEmbedding₂ x) = algebraMap _ _ (c.𝔭.emb x) := by rw [toP, RingHom.comp_apply, c.num_embF, ← IsScalarTower.algebraMap_apply]
    simp only [a, coord_eq, map_smul, Matrix.smul_apply]
    simp only [Algebra.smul_def, map_mul, map_sub, b, mul_assoc, mul_left_comm _ (_ - _), ← Finset.mul_sum]; congr 1; simp only [X, RingOfIntegers.val]; ring!))
    (norm_sub_le_of_le (norm_mul_le_of_le (le_refl ‖toP c.num (embeddingQbar p (algebraMap F M x))‖) (l d m)) (l _ (c.smul_mem_wide x.2 m)))
  simpa [Matrix.mul_apply, CM.axes, e] using (mul_eq_zero.1 (congrFun this (j, o))).resolve_left ((map_ne_zero _).2 (sub_ne_zero.2 ne))

theorem continuous_count {V ι J : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Nonempty ι] [Finite J] {A : Torus V ι} [A.Algebraic] (y : Theta.Polarised A) (num) (p : 0 < w)
    (s : J → V) (Y) : Continuous fun ν : J → ℝ => ((y.adic K num w).comap fun j => (s j, ν j)).count Y := by
  have := Fintype.ofFinite J
  obtain ⟨b, R, -, e⟩ := y.exists_adic_eq (σ := σ) K num p
  have anti (a) {ν ν'} (l : ν ≤ max ν' 0) : (y.adic K num w).ker (a, ν') ≤ (y.adic K num w).ker (a, ν) := by
    rw [e]
    refine Theta.Controls.rowKer_le (.of_rows (.of_forall fun i d => (em' (Finsupp.weight y.weight d < ν * σ.N i)).imp (fun h => funext fun _ => ite_eq_right h) fun h =>
      ⟨d, funext fun _ => (ite_eq_left h).trans (ite_eq_left ?_).symm⟩))
    have := Theta.weight_nonneg y.weight_pos d; have := (σ.N i).cast_nonneg (α := ℝ)
    obtain l | l := le_max_iff.1 l <;> dsimp only <;> nlinarith
  let f (ν ν' : ℝ) := (max ν' (max ν 0) - max ν 0) * max ν' (max ν 0) ^ (card ι - 1) / (w ^ card ι * y.size)
  have k (ν ν' : J → ℝ) := ((y.adic K num w).below_sum (fun j => (s j, ν j)) fun j => (s j, ν' j)).mono (δ := ∑ j, f (ν j) (ν' j)) (Finset.sum_le_sum fun j _ =>
    le_trans (excess_mono₃ (anti _ le_rfl) (anti _ (le_max_of_le_left (le_max_left ..)))) (y.excess_adic_ker_le K num p (s j) (le_max_right ..) (le_max_right ..))) Y
  refine continuous_iff_continuousAt.2 fun ν => tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ (fun ν' => sub_le_iff_le_add.2 (k ν ν')) (k · ν) <;>
    exact Continuous.tendsto' (by dsimp only [f]; first | exact .const_add (by fun_prop) _ | exact continuous_const.sub (by fun_prop)) _ _ (by simp [f])

theorem count_le_of_cong {J : Type} [Finite J] {κ κ' : σ → Type} [∀ i, Fintype (κ i)] [∀ i, Fintype (κ' i)] [SteinbergRankThree.HasChart κ] [SteinbergRankThree.HasChart κ'] {ρ ρ' : J → σ → Type}
    {a : ∀ j i, Matrix (ρ j i) (κ i) Cl} {a' : ∀ j i, Matrix (ρ' j i) (κ' i) Cl} {ν ν' : J → ℝ} {C : ℝ} (i : ∀ j, IsInt (a j)) (i' : ∀ j, IsInt (a' j)) (p : 0 < C) (l : ∀ j, ν' j < ν j)
    (h : ∀ ε > 0, ∀ T M θ : ℝ, 0 < θ → θ + 6 * M * C ≤ T → (∀ j, ν' j ≤ 0 ∨ ν j ≤ M ∧ ν' j ≤ M ∧ θ + 6 * M * C ≤ (ν j / 1 - ν' j) * T) → Cong θ (6 * M * C) ε a a') (Y) :
    (config K a).count Y ≤ (config K a').count Y := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨M, z, u⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j => eventually_ge_atTop (ν j))).exists
  have := le_of_tendsto_of_tendsto (tendsto_test a' Y) ((tendsto_id.const_div_atTop (6 * M * C)).const_add (1 - (config K a).count Y + ε)) <| (eventually_gt_atTop 0).mono fun θ t => by
    obtain ⟨T, x, y⟩ := ((eventually_ge_atTop (θ + 6 * M * C)).and
      (eventually_all.2 fun j => (tendsto_id.const_mul_atTop (sub_pos.2 (l j))).eventually_ge_atTop (θ + 6 * M * C))).exists
    have := (h _ (half_pos e) T M θ t x fun j => .inr ⟨u j, (l j).le.trans (u j), (div_one (ν j)).symm ▸ y j⟩).test_le Y i i' t (by positivity)
    dsimp only [id]; linarith [test_le_count a Y (θ := θ + 6 * M * C) (by positivity)]
  linarith

theorem equiv_far (p : 0 < w) (ratio : 1 ≤ modulus G) {g b k} (hg : c.away G = g) (hb : contra (c.𝔭.full.glAt G) = b) (dir : c.IsAlgebraicDirection (B.1 0) (b.1.col o))
    (level : ∀ i j, ‖b⁻¹.1 i j‖ ≤ ℓ ^ k) {J : Type} {s : J → D} {ν : J → ℝ} (prime : ∀ j, CM.PrimeTo ℓ (s j)) {ρ : J → σ → Type} {a : ∀ j i, Matrix (ρ j i) _ Cl} {C} (two : 2 ≤ C)
    (reads : ∀ j T, Reads (columns _ (farTube b.1 o (modulus G))) C T (ν j) ((c.sections σ).fn g w k (s j)) (a j)) :
    (config K a).Equiv (((CM.polarised ∅ G B).adic K c.num w).comap fun j => (CM.torsion G (s j), ν j)) := by
  classical
  intro α _ q Y
  subst hg
  let y := CM.polarised ∅ G B
  have fr : c.setup.Framed (CM.lattice G) (c.frame G 0) := by simpa only [frame, pow_zero, one_smul] using c.framed_of (c.rest_spec (c.away G))
  obtain ⟨Q, co, ⟨Z⟩⟩ := fr.exists_atlas
  obtain ⟨S⟩ := nonempty_system Z σ (y.posDef.smul p) (Submodule.smul_mem _ w y.real)
  let x : c.Data σ G (w • y.pol) 0 := ⟨CM.lattice G, (inf_eq_left.2 fr.int).symm, Q, co, Z, S⟩
  have pos := farWeight_pos (R := Others) (modulus_pos G) o
  have base (ν : α → ℝ) : ∃ a : α → ∀ i, Matrix (Local.Ix n Others →₀ ℕ) (Fin (S.dim i)) Cl, (∀ T j, Reads (columns _ (farTube (1 : GL _ _).1 o (modulus G))) C T (ν j) (x.fn (CM.torsion G (s (q j)))) (a j)) ∧
      ((y.adic K c.num w).comap fun j => (site y.Λ (CM.torsion G (s (q j))), ν j)).count Y = (config K a).count Y := by
    obtain ⟨R, r, r'⟩ := Z.exists_inv
    obtain ⟨N, long⟩ := c.long_columns co (hb ▸ dir)
    obtain ⟨P, e⟩ := (Matrix.mulVec_injective_iff_isUnit.1 y.injective).map (toP c.num).mapMatrix
    rw [← show P.1 = (CM.axes B).map (toP c.num) from e] at long
    have le := inv_le_one_of_one_le₀ ratio
    refine (S.exists_adic (y := y) K p pos (M := P⁻¹.1 * Q) (M' := R * P.1) (by erw [← show P.1 = y.frame.map (toP c.num) from e, ← Matrix.mul_assoc, P.mul_inv, Matrix.one_mul])
      (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, r, Matrix.one_mul, P.inv_mul]) (fun i j l => ?_) (fun j i l => ?_) (fun _ => site_tame) ν).imp fun a h => ⟨fun T j => ?_, h.2 Y⟩
    · obtain ⟨z, j, rfl⟩ : i.1 ≠ CM.column ∧ ∃ t, j = .inl (t, o) := by
        obtain ⟨t, u⟩ | _ := j <;> simp [y, farWeight] at l ⊢ <;> grind
      refine (show (P⁻¹.1 * Q) i (.inl (j, o)) = ((P⁻¹.1 * P.1).submatrix id (CM.column, ·) * N.1) i j from congr((P⁻¹.1 * $long) i j).trans (by rw [← Matrix.mul_assoc]; rfl)).trans ?_
      rw [P.inv_mul]; simp [Matrix.mul_apply, Matrix.one_apply, Prod.ext_iff (x := i), z]
    · obtain ⟨z, i, rfl⟩ : (∀ t, j ≠ .inl (t, o)) ∧ ∃ t, i = (CM.column, t) := by
        obtain ⟨t, u⟩ | _ := j <;> cases i <;> simp [y, farWeight] at l ⊢ <;> grind
      have := congr((R * ($long * N⁻¹.1)) j i)
      rw [Matrix.mul_assoc, N.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc] at this
      refine this.symm.trans (show ((R * Q).submatrix id (fun j => .inl (j, o)) * N⁻¹.1) j i = 0 from ?_)
      rw [r']; simp [Matrix.mul_apply, z]
    · unfold Data.fn
      rw [columns_far]
      simpa only [inv_one, Prod.mk_one_one, _root_.map_one, Units.val_one, val_down, pow_zero, one_smul, preimage, lin_one] using! h.1 C two T j
  have close {ε} (e : 0 < ε) {L L'} (l : L = w • polar ∅ (realMat G.1)) (l' : L' = w • polar ∅ (realMat G.1)) : Close (point ∅) ((mulHom ∅ 1 (1 : Dˣ) (.inl rfl)).cls L) L' ε := by
    obtain ⟨h, _, k⟩ := exists_close e
    rw [l, l', Torus.Hom.cls, Matrix.mul_smul, Matrix.smul_mul, ← Torus.Hom.cls, cls_polar]
    simpa using k.self_of_nhds isUnit_one (G.isUnit.map realMat) p (w' := w) (by nlinarith) (by nlinarith)
  have near (j : α) : CM.torsion G (s (q j)) - CM.torsion (c.full (c.away G)) (s (q j)) ∈ c.wide (c.away G) := by
    have := sub_mem (c.torsion_wide G (s (q j))) (c.torsion_wide (c.full (c.away G)) (s (q j)))
    rwa [away_full, sub_sub_sub_cancel_right, ← sub_mul, ← map_sub] at this
  have tube {b b' d : GL (Fin n) ℚ_[ℓ]} {k T} (l : ∀ i j, ‖b⁻¹.1 i j‖ ≤ (ℓ : ℝ) ^ k) (e : d * b' = b) (t) (m : t ∈ Icc (2 * 1 * C) T) : Periodic k (farTube b.1 o (modulus G) t) ∧
      Bdd (farTube b.1 o (modulus G) t) ∧ farTube b.1 o (modulus G) t ⊆ act d.1 '' farTube b'.1 o (modulus G) (t / 1 - C) :=
    ⟨periodic_farTube l _ _ _, (bdd_preimage (bdd_box (pos <| .inl ⟨o, ·⟩) (by linarith [m.1])) b⁻¹).subset fun _ => mem_farTube.1, fun z m =>
      ⟨act d⁻¹.1 z, mem_farTube.2 (by rw [← act_mul, ← Units.val_mul, ← mul_inv_rev, e]; exact box_anti (pos <| .inl ⟨o, ·⟩) (by linarith) (mem_farTube.1 m)), lin_inv d z⟩⟩
  have t : Continuous fun η : ℝ => ((y.adic K c.num w).comap fun j => (site y.Λ (CM.torsion G (s (q j))), ν (q j) + η)).count Y :=
    (continuous_count K y c.num p _ Y).comp (f := fun η j => ν (q j) + η) (by fun_prop)
  rw [config_comap]
  refine .trans (le_antisymm (ge_of_tendsto (t.continuousWithinAt (s := Iio 0) (x := 0)) (eventually_nhdsWithin_of_forall fun η l => ?_))
    (le_of_tendsto (t.continuousWithinAt (s := Ioi 0) (x := 0)) (eventually_nhdsWithin_of_forall fun η l => ?_))) ?_
  · obtain ⟨a', r, e⟩ := base (fun j => ν (q j) + η)
    refine le_trans (count_le_of_cong K (C := C) (ν := ν ∘ q) (ν' := (fun j => ν (q j) + η)) (fun j => (reads _ 0).int) (fun j => (r 0 j).int) (by linarith) (fun _ => add_lt_of_neg_right _ l) (fun ε e T M θ => ?_) Y) e.ge
    exact (c.data σ _ w k).cong x 1 (by simp [-Units.coe_map]) e (close e (by rw [realMat_away, ite_eq_left p]) (by simp [y])) (by simpa using near) (by linarith) le_rfl (fun j => reads _ T) (r T)
      (tube (fun i j => by by_cases e : i = j <;> simp [e]) (by simp [hb]))
  · obtain ⟨a', r, e⟩ := base (fun j => ν (q j) + η)
    refine e.trans_le (count_le_of_cong K (C := C) (ν' := ν ∘ q) (ν := (fun j => ν (q j) + η)) (fun j => (r 0 j).int) (fun j => (reads _ 0).int) (by linarith) (fun _ => lt_add_of_pos_right _ l) (fun ε e T M θ => ?_) Y)
    exact x.cong (c.data σ _ w k) 1 (by simp [-Units.coe_map]) e (close e (by simp [y]) (by rw [realMat_away, ite_eq_left p])) (fun j => by simpa using neg_mem (near j)) (by linarith) le_rfl (r T)
      (fun j => reads _ T) (tube level (by simp [hb]))
  · simp only [add_zero, fun j => site_eq (Λ := y.Λ) (d := CM.torsion G (s j)) (Tame.mem_iff.2 ((prime j).imp fun _ => .imp_right CM.smul_torsion_mem.2))]; rfl

end SteinbergForms.Local.Choice
