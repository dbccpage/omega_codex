import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.Bounded
import Gln.GaussianModel.SteinbergRankThree.Adic.Lattice.BlockMatrices

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Half.Coef Filter Matrix

variable [Datum] {𝕜 : Coef} {σ : Scale} {ι l m n : σ → Type} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K : Lin} [Tensor K] [ValuedField K]
  [AdicField σ K] (R : Chart ι) [Blocks ι m α] [Blocks ι n β] [Blocks ι l γ] {X Y Z : ∀ i, Submodule 𝕜.int (n i → Cl)}
  {W : ∀ i, Submodule 𝕜.int (m i → Cl)} {a : ∀ i, Matrix (m i) (n i) Cl} {c : σ → Cl} {t : ℝ}

theorem ordLat_congr (e : ∀ᶠ i in σ.𝒰, Y i = Z i) : ordLat K R Y = ordLat K R Z := by
  unfold ordLat; congr 1; exact blockMap_congr R (e.mono fun _ e => by rw [e])

theorem lies_ordLat (Y : ∀ i, Submodule 𝕜.int (n i → Cl)) : Lies R.sites (ordLat K R Y) := Lies.act (lies_ball ..) (on_blockMap ..)

theorem move_ordLat (g) (Y : ∀ i, Submodule 𝕜.int (n i → Cl)) : move g (ordLat K R Y) = ordLat K (R.move g) Y := by simp [ordLat, move_act]

theorem ordLat_within_ball (Y : ∀ i, Submodule 𝕜.int (n i → Cl)) : ordLat K R Y ≲ ball 0 := Bop.act_toMap_within _

variable [∀ i, Fintype (ι i)] [∀ i, Fintype (n i)]

theorem act_blockMap_mono {b : ∀ i, Matrix (m i) (l i) Cl} (h : Ordinary a) (k : ∀ᶠ i in σ.𝒰, 𝕜.columns (b i) ≤ 𝕜.columns (a i)) :
    (blockMap K R b).act (ball 0) ≤ (blockMap K R a).act (ball 0) := by
  obtain ⟨c, e⟩ := skolem.1 (k.mono fun _ => columns_le_columns.1)
  rw [eventually_and] at e
  grw [← blockMap_congr R e.2, blockMap_mul R h (OrdOver.of_int e.1).ordinary, act_comp, act_blockMap_le R (e.1.mono fun _ => Entries.norm_le)]

variable [∀ i, Fintype (m i)]

theorem ordLat_eq (h : OrdOver 𝕜 a) (e : ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) = W i) : ordLat K R W = (blockMap K R a).act (ball 0) := by
  rw [← ordLat_congr R e]
  have y := isOrdLat_columns.2 h
  obtain ⟨b, -, k⟩ := y.exists_columns
  replace k : ∀ᶠ i in σ.𝒰, 𝕜.columns (Classical.epsilon fun b : Matrix (m i) (m i) Cl => 𝕜.columns b = 𝕜.columns (a i)) = 𝕜.columns (a i) :=
    k.mono fun i k => Classical.epsilon_spec (p := fun b : Matrix (m i) (m i) Cl => 𝕜.columns b = 𝕜.columns (a i)) ⟨_, k⟩
  exact (act_blockMap_mono R h.ordinary (k.mono fun _ => le_of_eq)).antisymm
    (act_blockMap_mono R (y.over (k.mono fun _ => le_of_eq)).ordinary (k.mono fun _ => ge_of_eq))

theorem ordLat_columns (h : OrdOver 𝕜 a) : (ordLat K R fun i => 𝕜.columns (a i)) = (blockMap K R a).act (ball 0) := ordLat_eq R h (by simp)

theorem ordLat_eq_lattice {Y : ∀ i, Submodule 𝕜.int (ι i → Cl)} {a : ∀ i, Matrix (ι i) (ι i) Cl} (h : OrdOver 𝕜 a)
    (e : ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) = Y i) : ordLat K R Y = (ordOp K R a).lattice := by rw [ordLat_eq R h e, blockMap_self]; rfl

theorem ordLat_mono (y : IsOrdLat Y) (l : ∀ᶠ i in σ.𝒰, Z i ≤ Y i) : ordLat K R Z ≤ ordLat K R Y := by
  obtain ⟨a, h, e⟩ := y.exists_columns
  obtain ⟨b, k, f⟩ := (y.mono l).exists_columns
  rw [ordLat_eq R h e, ordLat_eq R k f]
  exact act_blockMap_mono (𝕜 := 𝕜) R h.ordinary (by filter_upwards [l, e, f] with i l e f; rwa [e, f])

theorem act_blockMap_le_ordLat (w : IsOrdLat W) (l : ∀ᶠ i in σ.𝒰, 𝕜.columns (a i) ≤ W i) : (blockMap K R a).act (ball 0) ≤ ordLat K R W :=
  (ordLat_columns R (w.over l)).ge.trans (ordLat_mono R w l)

theorem ordLat_sup (y : IsOrdLat Y) (z : IsOrdLat Z) : (ordLat K R fun i => Y i ⊔ Z i) = ordLat K R Y ⊔ ordLat K R Z := by
  refine le_antisymm ?_ (sup_le (ordLat_mono R (y.sup z) (by simp)) (ordLat_mono R (y.sup z) (by simp)))
  obtain ⟨a, h, e⟩ := (y.sup z).exists_columns
  have := e.mono fun _ e => exists_add_of_columns_le e.le
  simp only [skolem, eventually_and] at this
  obtain ⟨b, b', l, l', s⟩ := this
  grw [ordLat_eq R h e, ← blockMap_congr R s, blockMap_add R (y.over l).ordinary (z.over l').ordinary, act_add_le, act_blockMap_le_ordLat R y l,
    act_blockMap_le_ordLat R z l']

theorem ordLat_map (y : IsOrdLat Y) (h : OrdOver 𝕜 a) : (ordLat K R fun i => (Y i).map (𝕜.lin (a i))) = (blockMap K R a).act (ordLat K R Y) := by
  obtain ⟨b, k, e⟩ := y.exists_columns
  rw [ordLat_eq R k e, ordLat_eq R (h.mul k) (e.mono fun _ e => by simp [← e]), blockMap_mul R h.ordinary k.ordinary, act_comp]

theorem act_ordLat_le (y : IsOrdLat Y) (w : IsOrdLat W) (h : OrdOver 𝕜 a) (l : ∀ᶠ i in σ.𝒰, ∀ v ∈ Y i, a i *ᵥ v ∈ W i) :
    (blockMap K R a).act (ordLat K R Y) ≤ ordLat K R W :=
  (ordLat_map R y h).ge.trans (ordLat_mono R w (l.mono fun _ l => Submodule.map_le_iff_le_comap.2 l))

theorem ordLat_inf_comap (y : IsOrdLat Y) (w : IsOrdLat W) (h : OrdOver 𝕜 a) (d : DiscreteMod (fun i => (Y i).map (𝕜.lin (a i))) W) :
    (ordLat K R fun i => Y i ⊓ (W i).comap (𝕜.lin (a i))) = ordLat K R Y ⊓ (blockMap K R a).submodulePreimage (ordLat K R W) := by
  classical
  refine (le_inf (ordLat_mono R y (by simp)) (act_le_iff.1 (act_ordLat_le R (y.inf _) w h (by simp)))).antisymm fun x s => ?_
  obtain ⟨δ, -, z, d⟩ := d.exists_cube
  obtain ⟨g, og, e⟩ := y.exists_columns
  obtain ⟨f, t, -, ot, e'⟩ := (w.sup (isOrdLat_cube (.pow_N δ))).exists_basis ((isFull_pow z).mono (by simp))
  have ob := (ot.mul h).mul og
  obtain ⟨c, k⟩ := skolem.1 (ob.2.mono fun _ => exists_threshold)
  have int := (act_ordLat_le (K := K) R w (isOrdLat_columns.2 .one) ot (e'.mono fun i e v m => by
    obtain ⟨x, k, rfl⟩ := mem_columns.1 (e.1.ge (Submodule.mem_sup_left m))
    exact mem_columns.2 ⟨x, k, by rw [mulVec_mulVec, mul_eq_one_comm.1 e.2]⟩)).trans <| (ordLat_columns R .one).trans_le <|
      act_blockMap_le R (.of_forall fun _ => Entries.norm_le (𝕜 := 𝕜) .one)
  have key {p : ∀ i, Type} [∀ i, Fintype (p i)] {γ} [Fintype γ] [Blocks ι p γ] {c : ∀ i, Matrix (n i) (p i) Cl}
      (k : ∀ᶠ i in σ.𝒰, Entries 𝕜.int (c i) ∧ Entries 𝕜.int (t i * a i * g i * c i)) :
      (blockMap K R fun i => g i * c i).act (ball 0) ≤ ordLat K R fun i => Y i ⊓ (W i).comap (𝕜.lin (a i)) := by
    refine act_blockMap_le_ordLat R (y.inf _) ?_
    filter_upwards [k, d, e, e'] with i k d e e'
    have l := (columns_mul_le k.1).trans e.le
    refine le_inf l (Submodule.map_le_iff_le_comap.1 ((le_inf (Submodule.map_mono l) ?_).trans d))
    simpa [← Matrix.mul_assoc, e'] using columns_mul_le (a := f i) k.2
  have oc := OrdOver.of_int (k.mono fun _ k => k.1)
  have split : blockMap K R g = (blockMap K R fun i => g i * (1 - c i * (t i * a i * g i))) +
      (blockMap K R fun i => g i * c i).comp (((blockMap K R t).comp (blockMap K R a)).comp (blockMap K R g)) := by
    have := og.ordinary; have := oc.ordinary; have := ot.ordinary; have := h.ordinary
    rw [← blockMap_mul R, ← blockMap_mul R, ← blockMap_mul R, ← blockMap_add R]; simp [Matrix.mul_sub, Matrix.mul_assoc]
  rw [Lin.Sub.mem_inf, ordLat_eq R og e, mem_act, mem_preact] at s
  obtain ⟨⟨u, b, rfl⟩, s⟩ := s
  have := add_mem (key (c := fun i => 1 - c i * (t i * a i * g i))
    (k.mono fun _ k => ⟨.sub .one k.2.1, by simpa [Matrix.mul_sub, Matrix.mul_assoc] using k.2.2.2⟩) ((mem_act _).2 ⟨_, b, rfl⟩))
    (key (k.mono fun _ k => ⟨k.1, k.2.2.1⟩) ((mem_act _).2 ⟨_, int ((mem_act _).2 ⟨_, s, rfl⟩), rfl⟩))
  rw [split]; simpa using this

theorem ordLat_inf (y : IsOrdLat Y) (z : IsOrdLat Z) (d : DiscreteMod Y Z) : (ordLat K R fun i => Y i ⊓ Z i) = ordLat K R Y ⊓ ordLat K R Z := by
  classical
  have e (i) : 𝕜.lin (1 : Matrix (n i) (n i) Cl) = .id := LinearMap.ext (by simp)
  refine (le_inf (ordLat_mono R y (by simp)) (ordLat_mono R z (by simp))).antisymm ?_
  have := ordLat_inf_comap (K := K) R y z .one (by simpa [e])
  simp only [e, Submodule.comap_id] at this
  rw [this]; exact inf_le_inf_left _ (act_le_iff.1 (act_ordLat_le R z z .one (by simp)))

theorem ordLat_smul (y : IsOrdLat Y) (k : ∀ i, c i ∈ 𝕜) (e : ‖scalarOp K c‖ = (ℓ : ℝ) ^ (-t)) (h : ∀ᶠ i in σ.𝒰, ∀ w, w ∈ Z i ↔ ∃ v ∈ Y i, c i • v = w)
    (o : OrdScalar c := by fun_prop) : ordLat K R Z = twist t (ordLat K R Y) := by
  obtain ⟨a, b, f⟩ := y.exists_columns
  rw [ordLat_eq R b f, ← act_blockMap_smul R e _ o b.ordinary]
  refine ordLat_eq R (b.smul o k) (h.mp (f.mono fun i f h => ?_))
  ext; simp [h, ← f, mem_columns, smul_mulVec]

theorem twist_ordLat_le (y : IsOrdLat Y) (z : IsOrdLat Z) (k : ∀ i, c i ∈ 𝕜) (e : ‖scalarOp K c‖ = (ℓ : ℝ) ^ (-t))
    (h : ∀ᶠ i in σ.𝒰, ∀ v ∈ Y i, c i • v ∈ Z i) (o : OrdScalar c := by fun_prop) : twist t (ordLat K R Y) ≤ ordLat K R Z := by
  obtain ⟨a, b, f⟩ := y.exists_columns
  rw [ordLat_eq R b f, ← act_blockMap_smul R e _ o b.ordinary]
  exact act_blockMap_le_ordLat R z (h.mp (f.mono fun i f h => columns_le.2 fun u => h _ (f ▸ col_mem (a i) u)))

theorem ellPow_natCast (C : ℕ) (i : σ) : ellPow C i = ℓ ^ (C * σ.N i) := by rw [ellPow, ← Nat.cast_mul, Int.floor_natCast, zpow_natCast]

theorem ordLat_within (y : IsOrdLat Y) (z : IsOrdLat Z) (d : DiscreteMod Y Z) : ordLat K R Y ≲ ordLat K R Z :=
  let ⟨C, h⟩ := d.exists_smul y
  ⟨_, twist_ordLat_le R y z (by simp) (norm_scalarOp_ellPow C) (by simpa [ellPow_natCast, Subring.smul_def] using h)⟩

theorem ordLat_le_ball (y : IsOrdLat Y) (h : ∀ᶠ i in σ.𝒰, ∀ v ∈ Y i, ∀ u, ‖v u‖ ≤ ((ℓ : ℝ) ^ (-t)) ^ σ.N i) : ordLat K R Y ≤ ball t := by
  obtain ⟨a, b, f⟩ := y.exists_columns
  rw [ordLat_eq R b f]
  exact Bop.act_toMap_le (norm_ordBlocks_le R (by positivity) (h.mp (f.mono fun i f h u v => h ((a i).col v) (f.le (col_mem _ v)) u)))

theorem ordLat_cube [∀ i, DecidableEq (ι i)] (one : ordOp K R (fun _ => 1) = 1) (k : ∀ i, c i ∈ 𝕜) (e : ‖scalarOp K c‖ = (ℓ : ℝ) ^ (-t))
    (o : OrdScalar c := by fun_prop) : (ordLat K R fun i => 𝕜.cube (n i) (c i)) = ball t := by
  classical
  have : (blockMap K R fun i => (1 : Matrix (n i) (n i) Cl)) = 1 := by
    ext x u; rw [blockMap, ordBlocks_one, one, Bop.toMap_apply, Fintype.sum_eq_single u fun v h => by simp [h.symm]]; simp
  rw [ordLat_eq R (OrdOver.one.smul o k) (.of_forall fun i => columns_smul_one (k i)), act_blockMap_smul R e _ o, this]; simp

end SteinbergRankThree
