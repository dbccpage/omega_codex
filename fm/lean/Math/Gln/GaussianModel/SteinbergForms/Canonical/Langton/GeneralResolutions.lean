import Gln.GaussianModel.SteinbergForms.Canonical.Langton.RationalResolution
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.NearlyFreeCokernels

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Finset
open Theory hiding h_tensor
open Lifting.Nets (window mem_window)

section
variable {𝔅 : Bundles (Fin 2)} {K : Theory 𝔅} {N : ℕ} {e T : ℕ → ℝ}

theorem tiny_η : Lifting.Tiny e fun i => η i * e i := by
  simpa [Lifting.Tiny] using ((Asymptotics.isLittleO_one_iff ℝ).2 tendsto_η).mul_isBigO (Asymptotics.isBigO_refl e _)

def IsAdmissibleLevel₅ (F : Cx 𝔅) (t : ℝ) : Prop := ∀ x s, 0 < t + 𝔅.width (F.line x) s
theorem IsAdmissibleLevel₅.mono {F : Cx 𝔅} {t u} (h : IsAdmissibleLevel₅ F t) (l : t ≤ u) : IsAdmissibleLevel₅ F u := fun x s => by linarith [h x s]

theorem exists_isAdmissibleLevel (F : Cx 𝔅) : ∃ t : ℕ, IsAdmissibleLevel₅ F t := have ⟨m, l⟩ := Finite.exists_le fun p : F.ι × Fin 2 => -𝔅.width (F.line p.1) p.2
  (exists_nat_gt m).imp fun _ _ x s => by linarith [l (x, s)]

theorem exists_diagonal (Z : ∀ i, Sec 𝔅 (T i) 1) (o : ∀ i, 0 < T i) (nil : ∀ i, Nil (Z i) (N + 1) K) (cells : K.Cells) (pos : ∀ i, 0 < e i)
    (van : ∀ {F : Cx 𝔅} {j w}, (∀ x, F.deg x ≠ j) → (∀ x s, 0 < w s + 𝔅.width (F.line x) s) → (K.twist j w).h F ≤ 0)
    {E : ℕ → Cx 𝔅} {a : ℕ} (born : ∀ i, IsAdmissibleLevel₅ (E i) (a * T i))
    (deg : ∀ i x, (E i).deg x = 0 ∨ (E i).deg x = -1) (null : ∀ r, ∀ k ≥ a, Lifting.Tiny e fun i => ((cuts K (Z i) r).tw 0 (k * T i)).nullity (𝟙 (E i)) (Z i)) (c : ℕ) :
    ∃ (b : ℕ) (F : ℕ → Cx 𝔅) (v : ∀ i, E i ⟶ F i), (∀ i, IsAdmissibleLevel₅ (F i) (b * T i)) ∧ (∀ i, Keeps K (b * T i) (v i)) ∧
      (∀ r, ∀ k ≥ b, Lifting.Tiny e fun i => ((cuts K (Z i) r).tw 0 (k * T i)).nullity (𝟙 (F i)) (Z i)) ∧
        ∀ j : ℤ, j ≠ 0 → j ≠ -1 - c → ∀ k ≥ b, Lifting.Tiny e fun i => (K.tw j (k * T i)).h (F i) := by
  have le (i) {a b : ℕ} (l : a ≤ b) : a * T i ≤ b * T i := mul_le_mul_of_nonneg_right (mod_cast l) (o i).le
  induction c with
  | zero => exact ⟨a, E, fun _ => 𝟙 _, born, by simp [Keeps], null, fun j _ _ k l => Lifting.Tiny.zero.of_le (by simp) fun i =>
      van (fun x => by have := deg i x; omega) ((born i).mono (le i l))⟩
  | succ c h =>
    obtain ⟨b, F, v, born, keeps, null, t⟩ := h
    rw [show (-1 - (c + 1 : ℕ) : ℤ) = -1 - c + -1 by omega]
    have neg : (-1 - c : ℤ) < 0 := by omega
    generalize (-1 - c : ℤ) = j at *
    choose p _ small new using fun i => cells j ((b + N : ℕ) * T i) (F i) _ (mul_pos (η_pos i) (pos i))
    replace new i := new i fun x s => by linarith [born i x s, le i (b.le_add_right N)]
    have B i : IsAdmissibleLevel₅ (p i).X ((b + N + 1 : ℕ) * T i) := fun x s => by rw [Nat.cast_succ]; linarith [(new i).1 x s, o i]
    have X (i) {l t} (z : j ≠ l) (u : (b + N + 1 : ℕ) * T i ≤ t) : (K.tw l t).h (p i).X ≤ 0 := van (by simp [(new i).2, z]) ((B i).mono u)
    have step {r} (h : ∀ l > j, l < 0 → ∀ k ≥ b, Lifting.Tiny e fun i => ((cuts K (Z i) r).tw l (k * T i)).h (F i)) (l) (x : j < l) (y : l ≤ 0) (k) (u : b ≤ k) :
        Lifting.Tiny e fun i => ((cuts K (Z i) r).tw l (k * T i)).nullity (𝟙 (F i)) (Z i) := y.eq_or_lt.elim (· ▸ null r k u) fun y =>
      (h l x y k u).of_le (fun _ => nullity_nonneg ..) fun _ => by simpa [nullity] using rank_nonneg ..
    replace step (r) := @step r <| by
      induction r with
      | zero => exact fun l x y => t l y.ne x.ne'
      | succ r h =>
        refine fun l x y k u => ((h l x y (k + 1) (by omega)).add (step h (l + 1) (by omega) y k u)).of_le (by simp) fun i => ?_
        grw [cuts, ← tw_cut, h_cut, corank, ← rank_nonneg]; simp [add_mul]
    have gen (k : ℕ) : Lifting.Tiny e fun i => (K.tw j ((b + N + k : ℕ) * T i)).ρ (toMappingCone (p i).b) := by
      induction k with
      | zero => exact tiny_η.of_le (by simp) small
      | succ k h =>
        refine ((h.mul (N + 1)).add ((Lifting.Tiny.sum (S := Iic (N, N)) fun x _ => step x.1 (j + 1) (by simp) neg (b + k + x.2) (by omega)).mul ((N + 1) ^ 2))).of_le
          (by simp) fun i => ?_
        have := ρ_le_earlier ((nil i).tw j ((b + k : ℕ) * T i)) (sum_nonneg (s := Iic (N, N)) fun x _ =>
          ((cuts K (Z i) x.1).tw (j + 1) ((b + k + x.2 : ℕ) * T i)).nullity_nonneg (𝟙 (F i)) (Z i)) (fun x u y v => by
            grw [← single_le_sum (a := (x, y)) (fun _ _ => nullity_nonneg ..) (mem_Iic.2 (Prod.mk_le_mk.2 ⟨u, v⟩))]; simp [add_mul]) (toMappingCone (p i).b)
        simpa only [tw_tw, add_zero, ← add_assoc, add_right_comm b N, Nat.cast_add, add_mul, Nat.cast_one, one_mul, add_right_comm _ (T i)] using this
    have iso (i) {L : Theory 𝔅} (x : L.h (p i).X ≤ 0) (y : (L.tw 1 0).h (p i).X ≤ 0) : L.ρ (toMappingCone (p i).b) = L.h (F i) ∧ L.h (cone (p i).b) ≤ L.h (F i) := by
      constructor <;> linarith [L.exact (exact_cokernel₂ (p i).b), L.le_source (p i).b, L.nonneg (p i).b, h_cone_le L (p i).b]
    refine ⟨b + N + 1, fun i => cone (p i).b, fun i => v i ≫ toMappingCone (p i).b, fun i => Sum.rec ((born i).mono (le i (by omega))) (B i), fun i w u => ?_,
      fun r k u => (null r k (by omega)).of_le (fun _ => nullity_nonneg ..) fun i => ?_, fun l x y k u => ?_⟩
    · have a := keeps i w fun s => (le i (by omega)).trans (u s)
      have z {l} (z : j ≠ l) := van (F := (p i).X) (j := l) (w := w) (by simp [(new i).2, z]) fun x s => by grw [← u]; exact B ..
      have := iso i (z (l := 0) (by omega)) (by rw [← twist_eq]; exact z (by omega))
      constructor <;> linarith [sylvester (K.twist 0 w) (v i) (toMappingCone (p i).b)]
    · have z : Up (K.tw (-1) (k * T i)) (p i).X := fun l _ t _ => by rw [tw_tw]; exact X i (by omega) (by linarith [le i u])
      replace z := z.cuts (Z i) (o i).le r
      have y (t) (u : 0 ≤ t) := iso i (L := ((cuts K (Z i) r).tw 0 (k * T i)).tw 0 t) (by simpa using z 1 one_pos t u) (by simpa using z 2 two_pos t u)
      generalize (cuts K (Z i) r).tw 0 (k * T i) = L at y
      have a := y 0 le_rfl; have b := L.corank_comp (𝟙 _) (toMappingCone (p i).b) (Z i); have c := L.rank_le_right (toMappingCone (p i).b) (𝟙 _) (Z i)
      simp [nullity, corank] at a b c ⊢; linarith [y _ (o i).le]
    have : Lifting.Tiny e fun i => (K.tw l (k * T i)).ρ (toMappingCone (p i).b) := by
      obtain ⟨k, rfl⟩ := exists_add_of_le (Nat.le_of_succ_le u)
      obtain rfl | z := eq_or_ne l j; exacts [gen k, (t l x z _ (by omega)).of_le (by simp) fun _ => le_source ..]
    exact this.of_le (by simp) fun i => by grw [h_cone_le, tw_tw, add_zero, X i (by omega) (le i u), add_zero]

theorem Sides.exists_full {r} (S : Sides 𝔅 r) (K : Theory 𝔅) (W p) {ε} (z : 0 < ε) :
    ∃ a : S.Row p, ∀ {G} (g : _ ⟶ G), Null (a.x ≫ g) → ∀ b : S.Row p, level K W 0 (g ⊡ b.x) ≤ ε := by
  obtain ⟨a, h⟩ := exists_best (pure ()) (fun (a : S.Row p) _ => level K W 0 (𝟙 𝔅.unit ⊡ a.x)) (level K W 0 (𝟙 _)) z (fun _ _ => level_nonneg ..)
    fun a => .zero fun _ => sub_nonpos.2 (sum_le_sum fun _ _ => le_target ..)
  let e : Like (𝔅.unit ⊠ 𝔅.unit) 𝔅.unit := { e := .prodPUnit _, line := by simp, deg := by simp, d := by simp }
  refine ⟨⟨𝟙 _ ⊡ a.x ≫ e.map, pure_unit.tensor a.pure, fun j => by
    simpa [Matrix.mul_apply, Like.map, Like.matrix, e, Fintype.sum_prod_type] using S.smul_mem .right (a.mem j.2)⟩, fun g n b => ?_⟩
  obtain ⟨c, l⟩ := S.ρ_inside a b
  refine le_trans ?_ (sub_nonpos.1 (le_of_forall_gt_imp_ge_of_dense (h c)))
  simp only [level, ← sum_sub_distrib]; gcongr
  grw [← l _ (e.map ≫ g) (by simpa using n), ← le_right₁ _ (inv e.map) (e.map ≫ g), IsIso.inv_hom_id_assoc]

theorem Fibre.fill_le {r S n V c ν} (Y : @Fibre 𝔅 K r S n V c ν) {p d s f y e q m} (i : s ∈ Y.ideal p d) (h : y ∈ Y.A.sec f) (o : c.d (f + d) = e)
    (l : ∀ s, c.d d s < r / 2 ∧ e s ∈ Set.Ioc (r / 2) r) (a : ∀ s, e s + 1 / 2 ≤ q s) {F} (g : 𝔅.unit ⟶ F) (onto : (K.twist 0 (q + -e)).h F ≤ (K.twist 0 (q + -e)).ρ g)
    (small : ∀ b : S.Row p, (K.twist 0 q).ρ (g ⊡ b.x) ≤ m) : (Y.L.twist 0 q).ρ (𝟙 (Y.emb.obj F) ⊡ arrow₁ (-e) 0 (Y.ψ y * s)) ≤ m := by
  refine le_of_forall_pos_le_add fun ε z => ?_
  have := Y.fill p d h; rw [o] at this
  obtain ⟨R, le⟩ := Finite.exists_le q
  obtain ⟨δ, -, b, h⟩ := this l R ε z
  obtain ⟨z, u, v, eq, h⟩ := h s i
  generalize arrow₁ (-e) 0 _ = s at *
  have x := sylvester (Y.L.twist 0 q) (Y.emb.map g ⊡ 𝟙 _) (𝟙 _ ⊡ s)
  have t := (Y.L.twist 0 q).ghost ((exact_cokernel₂ z).tensor _) (𝟙 _) (s ⊡ Y.emb.map g)
  rw [Theory.h, ← tensor_id, ρ_cell, ρ_cell, twist_twist, h_emb, twist_emb] at x
  simp only [tensor_comp, Category.id_comp, Category.comp_id, Theory.comm _ _ (Y.emb.map g), add_zero] at x t
  grw [eq, le_right₂, le_left₂, Y.emb.ρ_tensor, twist_emb, small, ← tensor_ρ, tensor_pure (w := 0) (n := 0) _ ⟨by simp, by simp⟩, le_target _ (toMappingCone z)] at t
  simp at t; linarith [h 0 (by simp) q fun s => ⟨a s, le s⟩]

end

theorem exists_killed (n V : ℕ) (f : Fin 2 → ℕ) : ∃ U C, ∀ {𝔅 K r S c ν} (_ : @Fibre 𝔅 K r S n V c ν), 
    (∀ d ∈ window _ V, ∀ s, c.d d s < r / 2 ∧ c.d (f + d) s ∈ Set.Ioc (r / 2) r) →
    ∀ {F x m} (g : 𝔅.unit ⟶ F), 0 ≤ m → 1 ≤ x → (∀ w ≥ x - c.step, (K.twist 0 w).h F ≤ (K.twist 0 w).ρ g) →
      (∀ a ∈ window _ U, ∀ j ≠ 0, Int.natAbs j ≤ n + 2 → (K.twist j (x + c.d a)).h F ≤ m) → (∀ a ∈ window _ U, ∀ p (b : S.Row p), (K.twist 0 (x + c.d a)).ρ (g ⊡ b.x) ≤ m) →
        |(ν (fun _ => true) - ν fun _ => false) fun a => (K.twist 0 (x + c.d a)).h F| ≤ C * m := by
  obtain ⟨ι, _, E, h⟩ := exists_socle n f
  obtain ⟨U, u⟩ := Finite.exists_le f
  obtain ⟨H, e⟩ : ∃ H : ℝ, ∀ m, (n + 1 : ℕ) * (2 * ((n + 1 : ℕ) * (2 ^ n * m))) = H * m := ⟨_, fun _ => by simp only [← mul_assoc]; rfl⟩
  refine ⟨V + U + n, 2 * V * (#(window (Fin 2) V) * 2 * H + (Fintype.card ι + E * H)), fun {𝔅 K r S c ν} Y l F x m g z one onto flat small => ?_⟩
  obtain ⟨y, mem, h⟩ := h Y.A
  have reg (b : Fin 2 → ℕ) (l : ∀ s, b s ≤ V + U) (k) := (Y.homology_le (L := Y.L.twist 0 x) (F := Y.emb.obj F) (a := b) (k := k) rfl z fun j _ i p q => by
    rw [twist_twist, zero_add, Theory.h, Y.h_emb]
    exact flat _ (mem_window.2 fun s => add_le_add (l s) (by by_cases s = k <;> simp [*])) i p q).trans_eq (e m)
  let P := (Y.M (Y.L.twist 0 x)).obj (Y.emb.obj F)
  have side (p) := (Y.side p (beside (Y.emb.obj F) ⋙ Y.Φ (Y.L.twist 0 x)) Y.mem (e := ∑ _ : ι, m + E * (H * m)) (Y.tors _ ()) fun a d w s i => by
    have t s : (a + d + f) s ≤ V + U := add_le_add (mem_window.1 w s) (u s)
    refine (h P (a := a + d) _ fun b l => reg b fun s => (l s).trans (t s)).trans (add_le_add (sum_le_sum fun j _ => (Y.rank_fill _ _ (mem j) i a).trans_le ?_) le_rfl)
    rw [twist_twist]
    refine Y.fill_le i (mem j) rfl (l d (mem_Iic.2 (le_add_self.trans (mem_Iic.1 w)))) (fun s => by
      simp only [map_add, Pi.add_apply]; linarith [show 1 ≤ x s from one s, c.d_nonneg a s]) g (onto _ fun s => ?_)
      (small _ (mem_window.2 fun s => le_add_right (t s)) p)
    simp only [map_add, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; linarith [c.pos s, c.d_nonneg a s]).trans (mul_le_mul_of_nonneg_left (add_le_add
      (sum_le_sum fun a w => sum_le_sum fun k _ => reg a (fun s => le_add_right (mem_window.1 w s)) k) le_rfl) V.cast_nonneg)
  have len (a : Fin 2 → ℕ) : (K.twist 0 (x + c.d a)).h F = RamanujanBound.len (P.obj a) := .trans (by simp) (Y.len_M _ _ a).symm
  simp only [len, LinearMap.sub_apply]
  refine ((abs_sub_le ..).trans (add_le_add ((abs_sub_comm ..).trans_le (side true)) (side false))).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end SteinbergForms.Canonical.Langton
