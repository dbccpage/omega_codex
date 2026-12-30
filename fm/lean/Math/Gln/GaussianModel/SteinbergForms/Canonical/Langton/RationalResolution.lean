import Gln.GaussianModel.SteinbergForms.Canonical.Langton.BalancedDifference

noncomputable section
namespace SteinbergForms.Canonical.Langton.Fibre
open CategoryTheory Limits Round Finset
open Cx hiding lift desc
open Theory hiding h_tensor rank
open Lifting (Nets)
open RamanujanBound (rank)

variable {n V N : ℕ} {r τ : ℝ} {c : Scale} {ν : Nets.Sides Unit (Fin 2)}

section
variable {𝔅 : Bundles (Fin 2)} {K : Theory 𝔅} {S : Sides 𝔅 r} (Y : Fibre K S n V c ν) (L : Theory Y.𝔉) {F G : Cx 𝔅}

def kos (a : Fin 2 → ℕ) (k : Fin 2) : ℝ := ∑ j ∈ range (n + 1), L.h (faces _ n (c.d a) (c.d (Pi.single k 1)) j) -
  2 * ∑ j ∈ range (n + 1), L.ρ (koszul (fun i => Y.ψ (Y.A.x k i)) (c.d a) (c.d (Pi.single k 1)) j)

theorem kos_twist (a b k) : Y.kos (L.twist 0 (c.d b)) a k = Y.kos L (a + b) k := by
  rw [kos, kos, map_add]; congr 2 <;> [ext j; refine sum_congr rfl fun j _ => ?_]
  · rw [← L.tensor_unit, ← twist_tensor, h_faces, h_faces, twist_twist]; congr 3; abel
  · have m := (show IsNet _ _ fun i => Y.ψ (Y.A.x k i) from Y.net k).mem
    simpa only [Theory.comm _ (𝟙 _), Theory.unit, koszul] using
      twist_arrow Y.scalar L (𝟙 Y.𝔉.unit) (fun _ => add_right_comm ..) (fun _ => add_right_comm ..) (m (c.d a) j) (m (c.d a + c.d b) j)

include Y in
theorem vanishes {j w} (d : ∀ i, F.deg i ≠ j) (p : ∀ i s, 0 < w s + 𝔅.width (F.line i) s) : (K.twist j w).h F ≤ 0 :=
  Y.h_emb j w ▸ h_le_cells _ fun i => by rw [twist_twist, Y.emb.width]; exact Y.acyclic (by have := d i; dsimp; omega) (p i)

theorem twist_rho_coker_emb_map (j w) (f : F ⟶ G) : (Y.L.twist j w).ρ (toMappingCone (Y.emb.map f)) = (K.twist j w).ρ (toMappingCone f) := by
  linarith [(Y.L.twist j w).exact (exact_cokernel₂ (Y.emb.map f)), (K.twist j w).exact (exact_cokernel₂ f), Y.twist_emb j w f, Y.h_emb (F := G) j w]

end

variable {𝔅 : ℕ → Bundles (Fin 2)} {K : ∀ i, Theory (𝔅 i)} {S : ∀ i, Sides (𝔅 i) r} (Y : ∀ i, Fibre (K i) (S i) n V c ν) (e : ℕ → ℝ)

def Reg (j : ℤ) (b : Fin 2 → ℕ) (F : ∀ i, Cx (𝔅 i)) : Prop := Nets.Regular e fun i => ((Y i).M ((Y i).L.twist j (c.d b))).obj ((Y i).emb.obj (F i))

variable {Y e} {E F G : ∀ i, Cx (𝔅 i)} {j : ℤ} {a b : Fin 2 → ℕ}

theorem Reg.mono (h : Reg Y e j a F) (l : a ≤ b) : Reg Y e j b F := fun x k => by
  obtain ⟨b, rfl⟩ := exists_add_of_le l
  refine (h (x + b) k).congr fun i => ?_
  rw [homology_M, homology_M, ← kos, ← kos, ← kos_twist, ← twist_tensor, twist_twist, add_zero, map_add]

theorem reg_cells (d : ∀ i x, (F i).deg x = j) (p : ∀ i x s, 0 < c.d b s + (𝔅 i).width ((F i).line x) s) : Reg Y e j b F := fun a k =>
  Lifting.Tiny.zero.of_le (fun _ => Lifting.Degrees.Mod.homology_nonneg _ (Nets.isChain ..)) fun i => ((Y i).homology_le rfl le_rfl fun _ _ t z _ => by
    rw [← twist, twist_twist, Theory.h, h_emb]
    exact (Y i).vanishes (by simp [d, z]) fun x s => by grw [Pi.add_apply, ← c.d_nonneg (_ + _), add_zero]; exact p ..).trans_eq (by simp)

theorem Reg.kernel (p : Reg Y e j b F) (q : Reg Y e j b G) (f : ∀ i, F i ⟶ G i)
    (h : Nets.Regular e fun i => cokernel (((Y i).M ((Y i).L.twist j (c.d b))).map ((Y i).emb.map (f i))))
    (z : ∀ a, Lifting.Tiny e fun i => ((K i).twist (j + -1) (c.d (b + a))).h (G i)) : Reg Y e (j + -1) b (cone <| f ·) := by
  let M i := (Y i).M ((Y i).L.twist j (c.d b))
  let g i := (Y i).emb.map (f i)
  have n i : (M i).map (Cx.ker (g i)) ≫ Abelian.factorThruImage ((M i).map (g i)) = 0 := by
    rw [← cancel_mono (Abelian.image.ι _), Category.assoc, Abelian.image.fac, ← Functor.map_comp, zero_comp]
    ext; exact RamanujanBound.rank_eq_zero_iff.1 (((Y i).rank_M ..).trans (of_null _ (exact_ker _).null))
  refine fun a k => (Nets.NearShort.left ⟨n, fun a => (z a).of_le (fun i => Lifting.shortError_nonneg congr(($(n i)).app a)) fun i => ?_⟩ p
    ((Nets.nearShort fun _ => Lifting.Degrees.Mod.isShort_kernel _).left q h) a k).congr fun i => ?_
  · have e : rank ((Abelian.factorThruImage ((M i).map (g i))).app a) = rank (((M i).map (g i)).app a) :=
      (RamanujanBound.rank_comp_mono _ ((Abelian.image.ι ((M i).map (g i))).app a)).symm.trans congr(rank (($(Abelian.image.fac ((M i).map (g i)))).app a))
    rw [Lifting.shortError, ← RamanujanBound.rank_of_epi ((Abelian.factorThruImage ((M i).map (g i))).app a), e,
      len_M, len_M, rank_M, rank_M, twist_twist, add_zero, ← map_add]
    have := ρ_fib ((Y i).L.twist j (c.d (b + a))) (g i) (𝟙 _)
    simp only [tw, twist_twist, ← Pi.zero_def, add_zero, h_emb, Category.id_comp] at this
    linarith [((Y i).L.twist j (c.d (b + a))).exact (exact_ker (g i))]
  · rw [homology_M, homology_M, tensor_fib, ← tw_tensor, tensor_like _ ((Y i).emb.coneLike _), tw, twist_twist, ← Pi.zero_def, add_zero]

theorem generated {A : ℕ → Nets (Fin 2) n} {C : ℕ → RamanujanBound.LenCat ℚ} {M Q : ∀ i, (A i).Mod (C i)} [NeZero n] (h : Nets.Regular e M) (u : ∀ i, M i ⟶ Q i)
    (z : Lifting.Tiny e fun i => rank ((u i).app fun _ => n)) (a) : Lifting.Tiny e fun i => rank ((u i).app ((fun _ => n) + a)) := by
  induction a using Lifting.degree_induction with
  | zero => exact z
  | step a k z =>
    obtain ⟨b, p⟩ := exists_add_of_le (show Pi.single k (n - 1) ≤ (fun _ => n) + a from fun s => by simp [Pi.single_apply]; split <;> omega)
    have q : b + Pi.single k (n - 1) + Pi.single k 1 = b + Pi.single k n := by rw [add_assoc, ← Pi.single_add, Nat.sub_add_cancel NeZero.one_le]
    rw [p, add_comm] at z; rw [← add_assoc, p, add_comm _ b, q]
    refine ((z.mul n).add (h b k)).of_le (fun _ => RamanujanBound.rank_nonneg _) fun i => ((M i).rank_le_sum' ((A i).isChain b k) _).trans ?_
    simp only [(u i).comm (Lifting.Forms.mem_hom ((A i).x_mem k _) q)]; grw [RamanujanBound.rank_comp_le_left]; simp

def _root_.SteinbergForms.Canonical.Langton.Keeps {𝔅 : Bundles (Fin 2)} (K : Theory 𝔅) (t : ℝ) {E F : Cx 𝔅} (v : E ⟶ F) : Prop :=
  ∀ w : Fin 2 → ℝ, (∀ s, t ≤ w s) → (K.twist 0 w).h E ≤ (K.twist 0 w).ρ v ∧ (K.twist 0 w).h F ≤ (K.twist 0 w).ρ v

variable [NeZero n] (pos : ∀ i, 0 < e i) (cells : ∀ i, (K i).Cells) (step : ∀ s, c.step s = τ) (born : ∀ i x s, 0 < (𝔅 i).width ((E i).line x) s)
  (deg : ∀ i x, (E i).deg x = 0 ∨ (E i).deg x = -1) (reg : Reg Y e (-1) 0 E)
include pos cells step born deg reg

theorem exists_resolution (k : ℕ) : ∃ (T : ℕ) (F : ∀ i, Cx (𝔅 i)) (v : ∀ i, E i ⟶ F i), (∀ i x s, 0 < T * τ + (𝔅 i).width ((F i).line x) s) ∧
    (∀ i, Keeps (K i) (T * τ) (v i)) ∧ Reg Y e (-1 - k) (fun _ => T) F ∧
      ∀ j : ℤ, j ≠ 0 → j ≠ -1 - k → ∀ a, (∀ s, T ≤ a s) → Lifting.Tiny e fun i => ((K i).twist j (c.d a)).h (F i) := by
  have o : 0 < τ := step 0 ▸ c.pos 0
  induction k with
  | zero => exact ⟨0, E, fun _ => 𝟙 _, by simpa [-Fin.forall_fin_two], by simp [Keeps], reg, fun j _ _ a _ => Lifting.Tiny.zero.of_le (by simp) fun i =>
      (Y i).vanishes (fun x => by have := deg i x; omega) fun x s => add_pos_of_nonneg_of_pos (c.d_nonneg ..) (born ..)⟩
  | succ k h =>
    obtain ⟨T, F, v, b, keeps, R, t⟩ := h
    rw [show (-1 - (k + 1 : ℕ) : ℤ) = -1 - k + -1 by omega]
    have neg : (-1 - k : ℤ) < 0 := by omega
    generalize (-1 - k : ℤ) = j at *
    choose p _ small new using fun i => cells i j ((T + n) * τ) (F i) _ (mul_pos (η_pos i) (pos i))
    replace new i := new i fun x s => by linarith [b i x s, show 0 ≤ n * τ by positivity]
    have B i x s : 0 < (T + n + 1 : ℕ) * τ + (𝔅 i).width ((p i).X.line x) s := by push_cast; linarith [(new i).1 x s]
    have X (i) {l w} (z : j ≠ l) (u : ∀ s, (T + n + 1 : ℕ) * τ ≤ w s) : ((K i).twist l w).h (p i).X ≤ 0 :=
      (Y i).vanishes (by simp [(new i).2, z]) fun x s => by grw [← u]; exact B ..
    have gen (a) (l : ∀ s, T + n ≤ a s) : Lifting.Tiny e fun i => ((K i).twist j (c.d a)).ρ (toMappingCone (p i).b) := by
      obtain ⟨a, rfl⟩ := exists_add_of_le (show (fun _ => T) + (fun _ => n) ≤ a from l)
      have := generated R fun i => ((Y i).M _).map (toMappingCone ((Y i).emb.map (p i).b))
      simp only [rank_Φ, ρ_cell, twist_twist, twist_rho_coker_emb_map, add_zero, ← map_add, ← add_assoc] at this
      refine this (.of_le (g := fun i => η i * e i) ?_ (by simp) fun i => le_of_eq_of_le (congrArg (fun w => ((K i).twist j w).ρ (toMappingCone (p i).b)) (by ext; simp [step])) (small i)) a
      simpa [Lifting.Tiny] using ((Asymptotics.isLittleO_one_iff ℝ).2 tendsto_η).mul_isBigO (Asymptotics.isBigO_refl e _)
    have x : Reg Y e j (fun _ => T + n + 1) (p · |>.X) := reg_cells (fun i => (new i).2) (by simpa only [Scale.d_apply, step])
    have y : Reg Y e j (fun _ => T + n + 1) F := R.mono fun _ => by dsimp; omega
    refine ⟨T + n + 1, fun i => cone (p i).b, fun i => v i ≫ toMappingCone (p i).b, fun i => Sum.rec (fun x s => (b i x s).trans_le (by dsimp; gcongr; omega)) (B i),
      fun i w u => ?_, x.kernel y (p · |>.b) (Nets.Null.regular fun a => ?_) fun a => t _ (by omega) (by omega) _ fun _ => by dsimp; omega, fun l x y a u => ?_⟩
    · have a := keeps i w fun s => le_trans (by gcongr; omega) (u s)
      have x := X i (l := 0) (by omega) u
      have y := X i (l := 1) (by omega) u
      rw [twist_eq] at y; generalize (K i).twist 0 w = L at *
      constructor <;> linarith [sylvester L (v i) (toMappingCone (p i).b), L.exact (exact_cokernel₂ (p i).b), L.le_source (p i).b, h_cone_le L (p i).b]
    · refine (gen ((fun _ => T + n + 1) + a) fun _ => by dsimp; omega).congr fun i => ?_
      rw [Lifting.Degrees.Mod.len_cokernel, len_M, rank_M, twist_twist, add_zero, ← map_add, ← Theory.exact _ (exact_cokernel₂ ((Y i).emb.map (p i).b)), twist_rho_coker_emb_map]; simp
    have : Lifting.Tiny e fun i => ((K i).twist l (c.d a)).ρ (toMappingCone (p i).b) := by
      obtain rfl | z := eq_or_ne l j; exacts [gen a (by grind), (t l x z a (by grind)).of_le (by simp) fun _ => le_source ..]
    refine this.of_le (by simp) fun i => ?_
    grw [h_cone_le, tw, twist_twist, X i (by omega) fun s => by grw [u (c.swap s)]; simp [step], add_zero]

theorem exists_flat (d : ∀ i, (K i).Dim N) (k : ℕ) (R : ℝ) : ∃ t ≥ 0, ∃ (F : ∀ i, Cx (𝔅 i)) (v : ∀ i, E i ⟶ F i) (m : ℕ → ℝ), Lifting.Tiny e m ∧ ∀ i,
    0 ≤ m i ∧ Keeps (K i) (t - R) (v i) ∧ (∀ x s, 1 ≤ t - R + (𝔅 i).width ((F i).line x) s) ∧ Flat ((K i).tw 0 t) (F i) k R (m i) := by
  have o : 0 < τ := step 0 ▸ c.pos 0
  obtain ⟨T, F, v, b, keeps, -, t⟩ := exists_resolution pos cells step born deg reg (k + N)
  obtain ⟨P, l⟩ := exists_nat_ge ((R + 1) / τ)
  rw [div_le_iff₀ o] at l
  have u : T * τ + 1 ≤ (T + (2 * N + 1) * P) * τ - R := by linarith [show 0 ≤ N * P * τ by positivity]
  let m i := ∑ p ∈ ((Icc (-(k + N) : ℤ) (k + N)).erase 0) ×ˢ Iic (2 * (2 * N + 1)), ((K i).twist p.1 (c.d fun _ => T + p.2 * P)).h (F i)
  have z i : 0 ≤ m i := sum_nonneg (by simp)
  refine ⟨(T + (2 * N + 1) * P) * τ, by positivity, F, v, (3 ^ N * m ·), .mul (.sum fun p h =>
    have ⟨x, y⟩ := mem_erase.1 (mem_product.1 h).1; t _ x (by rw [mem_Icc] at y; omega) _ (by simp)) _, fun i =>
    ⟨mul_nonneg (by simp) (z i), fun w h => keeps i w fun s => by linarith [h s], fun x s => by linarith [b i x s], fun j x y w h =>
      flat (ρ := P * τ) ((d i).tw _ _) (z i) (fun j _ _ a _ => ?_) j x y w fun s => by linarith [h s]⟩⟩
  obtain ⟨a, rfl⟩ : ∃ b : ℕ, a = b - (2 * N + 1) := ⟨(a + (2 * N + 1)).toNat, by omega⟩
  dsimp only [m]; grw [← single_le_sum (a := (j, a)) (by simp) (by simp; omega), tw_tw, zero_add, tw]
  exact (congrArg (fun w => ((K i).twist j w).h (F i)) (by ext; simp [step]; ring)).le

end SteinbergForms.Canonical.Langton.Fibre
