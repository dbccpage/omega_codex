import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.LatticeGradedPieces
import Gln.GaussianModel.Ramanujan.BaseChange.ConstantTerm.Parabolic

noncomputable section
namespace RamanujanBound.Change.Whittaker
open RamanujanBound.Lat Matrix Constant
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  {a b : ℕ} {L : Lat O K (a + b)} {u : Fin a → K} {v : Fin b → K} {x : Fin a × Fin b → K} {m : GL (Fin a) K × GL (Fin b) K}

theorem blocks_mulVec (A B C D) : blocks A B C D *ᵥ Fin.append u v = Fin.append (A *ᵥ u + B *ᵥ v) (C *ᵥ u + D *ᵥ v) := by
  ext i; cases i using Fin.addCases <;> simp [mulVec, dotProduct, Fin.sum_univ_add]

theorem mem_glued : Fin.append u v ∈ (radical x • levi m • std O K (a + b)).sub ↔ u - of x.curry *ᵥ v ∈ (m.1 • std O K a).sub ∧ v ∈ (m.2 • std O K b).sub := by
  have : (radical x)⁻¹.1 = blocks 1 (-of x.curry) 0 1 := rfl
  simp only [mem_smul, ← map_inv, gl_smul, this, coe_levi, blocks_mulVec, mem_std', Fin.forall_fin_add, Fin.append_left, Fin.append_right, zero_mulVec, one_mulVec,
    add_zero, zero_add, neg_mulVec, sub_eq_add_neg, Prod.fst_inv, Prod.snd_inv]

theorem exists_glued (L : Lat O K (a + b)) : ∃ (m : GL (Fin a) K × GL (Fin b) K) (x : Fin a × Fin b → K), radical x • levi m • std O K (a + b) = L := by
  obtain ⟨μ, y, rfl⟩ := exists_iwasawa L
  obtain ⟨A, B, C, D, e⟩ := exists_blocks (upper y * torus fun i => unifUnit O K ^ μ i).1
  obtain rfl : C = 0 := by
    ext i j
    simpa [torus_val, upper_of_lt y (show Fin.castAdd b j < .natAdd a i by grind)] using congr($e (.natAdd a i) (.castAdd b j)).symm
  obtain ⟨m, x, e⟩ := exists_parabolic e
  exact ⟨m, m • x, by rw [Lat.diag, ← mul_smul, ← mul_smul, e, levi_radical]⟩

def part (L : Lat O K (a + b)) : Lat O K a := (exists_glued L).choose.1 • std O K a

def quot (L : Lat O K (a + b)) : Lat O K b := (exists_glued L).choose.2 • std O K b

theorem mem_part : u ∈ (part L).sub ↔ Fin.append u 0 ∈ L.sub := by
  obtain ⟨x, e⟩ := (exists_glued L).choose_spec
  conv_rhs => rw [← e, mem_glued]
  simp [part]

theorem mem_quot : v ∈ (quot L).sub ↔ ∃ u, Fin.append u v ∈ L.sub := by
  obtain ⟨x, e⟩ := (exists_glued L).choose_spec
  conv_rhs => rw [← e]; simp only [mem_glued]
  exact ⟨fun h => ⟨of x.curry *ᵥ v, by simp, h⟩, fun ⟨_, h⟩ => h.2⟩

@[simp] theorem part_glued : part (radical x • levi m • std O K (a + b)) = m.1 • std O K a := by ext; simp [mem_part, mem_glued]

@[simp] theorem quot_glued : quot (radical x • levi m • std O K (a + b)) = m.2 • std O K b := by
  ext v; simp only [mem_quot, mem_glued]
  exact ⟨fun ⟨_, h⟩ => h.2, fun h => ⟨of x.curry *ᵥ v, by simp, h⟩⟩

theorem ext_append {L' : Lat O K (a + b)} (h : ∀ u v, Fin.append u v ∈ L.sub ↔ Fin.append u v ∈ L'.sub) : L = L' := by
  ext z; rw [← Fin.append_castAdd_natAdd (f := z), h]

theorem exists_radical (p : part L = m.1 • std O K a) (q : quot L = m.2 • std O K b) : ∃ x : Fin a × Fin b → K, radical x • levi m • std O K (a + b) = L := by
  obtain ⟨m', x, rfl⟩ := exists_glued L
  exact ⟨x, ext_append fun _ _ => by simp [mem_glued, ← p, ← q]⟩

theorem radical_fix : radical x • std O K (a + b) = std O K (a + b) ↔ ∀ p, x p ∈ ball O K 0 := by
  have (x : Fin a × Fin b → K) : radical x • std O K (a + b) ≤ std O K (a + b) ↔ ∀ p, x p ∈ ball O K 0 := by
    simp [smul_std_le, Fin.forall_fin_add, Matrix.one_apply, ite_mem, mem_ball, -RingHom.mem_range]
  refine ⟨fun e => (this x).1 e.le, fun h => ((this x).2 h).antisymm ((Lat.smul_le_smul (g := (radical x)⁻¹)).1 ?_)⟩
  rw [inv_smul_smul, ← radical_neg, this]
  exact fun p => neg_mem (h p)

theorem levi_glued (m') : levi m • radical x • levi m' • std O K (a + b) = radical (m • x) • levi (m * m') • std O K (a + b) := by
  rw [← mul_smul, levi_radical, map_mul, mul_smul, mul_smul]

@[simp] theorem part_levi : part (levi m • L) = m.1 • part L := by
  obtain ⟨m', x, rfl⟩ := exists_glued L
  rw [levi_glued, part_glued, part_glued, Prod.fst_mul, mul_smul]

@[simp] theorem quot_levi : quot (levi m • L) = m.2 • quot L := by
  obtain ⟨m', x, rfl⟩ := exists_glued L
  rw [levi_glued, quot_glued, quot_glued, Prod.snd_mul, mul_smul]

omit [Field K] in
theorem exists_append {P : (Fin (a + b) → K) → Prop} : (∃ z, P z) ↔ ∃ u v, P (Fin.append u v) :=
  (Fin.appendEquiv a b).surjective.exists.trans Prod.exists

private theorem lt_add (i : Fin a) (j : ℕ) : i < a + j ∧ ¬a + j < i := by omega

theorem gr_part (i) : gr (part L) i = gr L (.castAdd b i) := eq_of_ball (O := O) (K := K) fun t => by
  simp only [mem_gr, exists_append, mem_part, Fin.forall_fin_add, Fin.append_left, Fin.append_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, lt_add, true_implies]
  exact exists_congr fun u => ⟨fun ⟨m, z, e⟩ => ⟨0, m, ⟨z, fun _ => rfl⟩, e⟩, fun ⟨v, m, z, e⟩ => ⟨by rwa [show v = 0 from funext z.2] at m, z.1, e⟩⟩

theorem gr_quot (i) : gr (quot L) i = gr L (.natAdd a i) := eq_of_ball (O := O) (K := K) fun t => by
  rw [mem_gr, mem_gr, exists_append, exists_comm]
  simp only [mem_quot, Fin.forall_fin_add, Fin.append_right, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd, lt_add]
  simp

theorem level_split (L : Lat O K (a + b)) : L.level = (part L).level + (quot L).level := by
  have := sum_gr L
  simp only [Fin.sum_univ_add, ← gr_part, ← gr_quot] at this
  rw [sum_gr, sum_gr] at this; omega

theorem mem_weyl {z} : z ∈ (weyl a b K • L).sub ↔ z ∘ turn a b ∈ L.sub :=
  mem_smul.trans (iff_of_eq (congrArg _ (by ext; simp [weyl, mulVec, dotProduct, Matrix.one_apply, Equiv.eq_symm_apply])))

private theorem exists_weyl (P : Fin (a + b) → Prop) (k t) : (∃ z ∈ (weyl a b K • L).sub, (∀ j, P j → z j = 0) ∧ z (turn a b k) = t) ↔
    ∃ u v, Fin.append u v ∈ L.sub ∧ ((∀ j, P (turn a b (.castAdd b j)) → u j = 0) ∧ ∀ j, P (turn a b (.natAdd a j)) → v j = 0) ∧ Fin.append u v k = t := by
  rw [((turn a b).arrowCongr (.refl K)).surjective.exists, exists_append]
  refine exists₂_congr fun u v => ?_
  rw [(turn a b).surjective.forall, Fin.forall_fin_add, mem_weyl]
  simp [Function.comp_def]

theorem low_part (i) : low (part L) i = low (weyl a b K • L) (turn a b (.castAdd b i)) := eq_of_ball (O := O) (K := K) fun t => by
  rw [mem_low, mem_low, exists_weyl]
  simp only [mem_part, Fin.append_left, Fin.lt_def, turn_castAdd, turn_natAdd, lt_add, true_implies, add_lt_add_iff_left]
  exact exists_congr fun u => ⟨fun ⟨m, z, e⟩ => ⟨0, m, ⟨z, fun _ => rfl⟩, e⟩, fun ⟨v, m, z, e⟩ => ⟨by rwa [show v = 0 from funext z.2] at m, z.1, e⟩⟩

theorem low_quot (i) : low (quot L) i = low (weyl a b K • L) (turn a b (.natAdd a i)) := eq_of_ball (O := O) (K := K) fun t => by
  rw [mem_low, mem_low, exists_weyl, exists_comm]
  simp only [mem_quot, Fin.append_right, Fin.lt_def, turn_castAdd, turn_natAdd, lt_add]
  simp

theorem le_gr_part (i) : gr (weyl a b K • L) (turn a b (.castAdd b i)) ≤ gr (part L) i := ball_le.1 fun _ h => by
  obtain ⟨u, m, z, e⟩ := mem_gr.1 h
  refine mem_gr.2 ((exists_weyl ..).2 ⟨u, 0, mem_part.1 m, ⟨fun j l => z j ?_, by simp⟩, by simpa⟩)
  rwa [Fin.lt_def, turn_castAdd, turn_castAdd, add_lt_add_iff_left] at l

theorem gr_quot_le (i) : gr (quot L) i ≤ gr (weyl a b K • L) (turn a b (.natAdd a i)) := ball_le.1 fun _ h => by
  obtain ⟨u, v, m, z, e⟩ := (exists_weyl ..).1 (mem_gr.1 h)
  exact mem_gr.2 ⟨v, mem_quot.2 ⟨u, m⟩, fun j l => z.2 j (by rwa [Fin.lt_def, turn_natAdd, turn_natAdd]), by simpa using e⟩

@[simp] theorem level_weyl : (weyl a b K • L).level = L.level := by
  have := sum_low (weyl a b K • L)
  rw [← Equiv.sum_comp (turn a b), Fin.sum_univ_add] at this
  simp only [← low_part, ← low_quot, sum_low] at this
  rw [level_split L]; omega

@[simp] theorem weyl_std : weyl a b K • std O K (a + b) = std O K (a + b) := by
  ext z; rw [mem_weyl, mem_std', mem_std']; exact ((turn a b).surjective.forall (p := (z · ∈ ball O K 0))).symm

end RamanujanBound.Change.Whittaker
