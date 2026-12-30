import Gln.GaussianModel.SteinbergForms.Canonical.Langton.RationalResolution
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.CutsUnderTwist

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Finset

variable {n V N : ℕ} {r : ℝ} {c : Scale} {ν : Lifting.Nets.Sides Unit (Fin 2)} {e : ℕ → ℝ}

section
open Lifting Degrees Nets RamanujanBound

abbrev shifted {A : Nets (Fin 2) n} {C : LenCat ℚ} (M : A.Mod C) (a : Fin 2 → ℕ) : A.Mod C := M.comap _ (.id _) (· + a) (A.grid.hom_le a ·)

abbrev shiftedDiff {A : Nets (Fin 2) n} {C : LenCat ℚ} (M : A.Mod C) (a : Fin 2 → ℕ) (k : Fin 2) (j : ℕ) :
    (shifted M (a + Pi.single k j)).map (copies C (Koszul.Face n j)) ⟶ (shifted M (a + Pi.single k (j + 1))).map (copies C (Koszul.Face n (j + 1))) where
  app b := M.diff (fun j => b + (a + Pi.single k j)) (A.x k) j
  comm {b b' s} m := by
    have y (b l) : A.x k l ∈ A.hom (b + (a + Pi.single k j)) (b + (a + Pi.single k (j + 1))) := Forms.mem_hom (A.x_mem k l) (by simp [Pi.single_add, add_assoc])
    have z (d) : s ∈ A.hom (b + d) (b' + d) := A.grid.hom_le d m
    exact (Koszul.up_comm (fun l => M.act_comm (A.x_comm k l s) (y b l) (z _) (z _) (y b' l)) j).symm

theorem tiny_shifted {A : ℕ → Nets (Fin 2) n} {S : ∀ i, Unit → (A i).Parts} (F : ∀ i, Functional (S i) ν V) {C : ℕ → LenCat ℚ} {M : ∀ i, (A i).Mod (C i)}
    (h : Nets.Regular e M) (t : ∀ i, Tors (S i) (M i)) (a : Fin 2 → ℕ) (k : Fin 2) :
    Lifting.Tiny e fun i => alt n fun j => F i (shifted (M i) (a + Pi.single k j)).ranks := by
  have x (i) (b : Fin 2 → ℕ) : (A i).degrees.IsChain (fun j => b + (a + Pi.single k j)) ((A i).x k) := by simpa only [add_assoc] using (A i).isChain (b + a) k
  have r (a) : Nets.Regular e fun i => shifted (M i) a := fun b l => by have := h (b + a) l; simp only [add_right_comm b a] at this; exact this
  have g (j) (b : Fin 2 → ℕ) : Lifting.Tiny e fun i => gap ((M i).diff (fun j => b + (a + Pi.single k j)) ((A i).x k)) j :=
    .of_le (by simpa only [add_assoc] using h (b + a) k) (fun i => gap_nonneg ((M i).diff_diff (x i b)) j) fun i => (M i).gap_le' (x i b) j
  refine (Nets.Regular.euler (fun i => ((F i).valid (C := C i)).1) (k := n + 1) (d := fun i => shiftedDiff (M i) a k)
    (fun i j => Mod.hom_ext fun b => (M i).diff_diff (x i b) j) (fun j => (r _).map _ (Fintype.card (Koszul.Face n j))) g
    (fun i j => Tors.map (N := shifted (M i) _) (fun u => (t i u).imp fun _ h _ => h _) _)
    fun b => Lifting.Tiny.zero.congr fun _ => len_of_isZero (Koszul.isZero_face n.lt_add_one _)).congr fun i => ?_
  simp only [fun j N => Mod.ranks_map (A := (A i).degrees) N (copies (C i) (Koszul.Face n j)) (c := Fintype.card (Koszul.Face n j)), Functional.smul]; simp [alt]

end

theorem alt_polys {G} (m : G ∈ polys n) (x : Fin 2 → ℝ) (k) : alt n (fun j => G (x + c.d (Pi.single k j))) = 0 := by
  have z {i} (l : i < n) (b y t : ℝ) : alt n (fun j => b * (y + j * t) ^ i) = 0 := by
    rw [← alt_sub (P := .monomial i b) ((Polynomial.natDegree_monomial_le _).trans_lt l) _ y t]; simp [alt]
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨i, a, j, b, rfl⟩ := m
    obtain ⟨k, rfl⟩ := c.swap.surjective k
    fin_cases k <;> simp
    exacts [by simpa only [mul_comm (x 1 ^ j)] using z a (x 1 ^ j) _ _, z b ..]
  | zero => simp [alt]
  | add _ _ _ _ a b => simp_all only [alt, Pi.add_apply, mul_add, sum_add_distrib, add_zero]
  | smul t _ _ a => simp_all only [alt, Pi.smul_apply, smul_eq_mul, mul_left_comm _ t, ← mul_sum, mul_zero]

theorem tiny_back {f : ℕ → ℕ → ℝ} (a : ∀ k, Lifting.Tiny e fun i => alt n fun j => f (k + j) i) (T) (h : ∀ j < n, Lifting.Tiny e (f (T + (j + 1)))) : Lifting.Tiny e (f 0) := by
  have z T (h : ∀ j < n, Lifting.Tiny e (f (T + (j + 1)))) : Lifting.Tiny e (f T) :=
    ((a T).sub (.sum fun j m => ((h j (mem_range.1 m)).mul (n.choose (j + 1))).mul ((-1) ^ (j + 1)))).congr (by simp [alt, sum_range_succ'])
  induction T with
  | zero => exact z 0 h
  | succ T r => exact r fun | 0, _ => z _ h | j + 1, l => by convert h j (by omega) using 2; ring

open Round Cx
open Theory hiding h_tensor rank
open Lifting (Nets)

def Lines {𝔅 : Bundles (Fin 2)} (F : Cx 𝔅) : Prop := (∀ x, F.deg x = 0) ∧ ∀ x s, 0 < 𝔅.width (F.line x) s

namespace Fibre

section
variable {𝔅 : Bundles (Fin 2)} {K : Theory 𝔅} {S : Sides 𝔅 r} (Y : Fibre K S n V c ν) {F G : Cx 𝔅}

def value (F : Cx 𝔅) (x : Fin 2 → ℝ) : ℝ := Y.number (Y.L.twist 0 x) (Y.emb.obj F)

abbrev image (h : F ⟶ G) := Abelian.image ((Y.M (Y.L.twist 0 (c.d 0))).map (Y.emb.map h))

theorem image_ranks (h : F ⟶ G) : (Y.image h).ranks = Y.ranks Y.L (Y.emb.map h) := by rw [Y.ranks_image _ _ _ _ (Abelian.image.fac _), map_zero, twist_zero]

theorem number_tensor (L F Z) : Y.number L (F ⊠ Z) = Y.number (L.tensor Z) F := congrArg _ (funext fun m => by rw [ranks, ← tensor_id, Theory.right_comm]; rfl)

theorem value_cell (t x) : Y.value (F ⊠ cell 𝔅 t) x = Y.value F (x + t) := by
  rw [value, Invariant.like _ (Y.emb.tensorLike ..), number_tensor, tensor_pure (w := t) (n := 0) _ ⟨by simp [Y.emb.width], by simp⟩]; simp [value]

theorem value_keeps {t x} {v : F ⟶ G} (h : Keeps K t v) (l : ∀ s, t ≤ x s) : Y.value F x = Y.value G x := by
  have := Lifting.Degrees.Mod.isIso_of_app ((Y.M (Y.L.twist 0 x)).map (Y.emb.map v)) fun a => RamanujanBound.isoError_eq_zero_iff.1 <| by
    have := h (x + c.d a) fun s => le_add_of_le_of_nonneg (l s) (c.d_nonneg ..)
    rw [RamanujanBound.isoError, RamanujanBound.len_kernel, RamanujanBound.len_cokernel, len_M, len_M, rank_M, twist_twist, Theory.h, Theory.h, h_emb, h_emb, twist_emb, add_zero]
    linarith [(K.twist 0 (x + c.d a)).le_source v, (K.twist 0 (x + c.d a)).le_target v]
  rw [value, value, number_eq, number_eq, Lifting.Degrees.Mod.ranks_congr (@asIso _ _ _ _ _ this)]

end

variable (n V c) in
theorem exists_values [NeZero n] (ρ₀ : ℝ) : ∃ k R C, ∀ {𝔅 K r S ν} (Y : @Fibre 𝔅 K r S n V c ν) {F m}, 0 ≤ m → Flat K F k R m →
    ∃ G ∈ polys n, ∀ x : Fin 2 → ℝ, (∀ s, |x s| ≤ ρ₀) → |Y.value F x - G x| ≤ C * m := by
  obtain ⟨U, -, C, p, adds⟩ := exists_adds n V
  let W : Window (Fin 2) := Icc (-(n + 2) : ℤ) (n + 2) ×ˢ (Nets.window _ U).image c.d
  obtain ⟨ρ, l⟩ := Finite.exists_le fun q : W × Fin 2 => |q.1.1.2 q.2|
  obtain ⟨P, poly⟩ := exists_poly n (W := W) (k := n + 2) (ρ := 1 ⊔ ρ ⊔ ρ₀) (by simp) (fun q m s => (l (⟨q, m⟩, s)).trans (by simp))
    fun q m => by have := mem_Icc.1 (mem_product.1 m).1; omega
  refine ⟨n + 2 + n + 1, 2 * (1 ⊔ ρ ⊔ ρ₀), C * P, fun Y F m z f => ?_⟩
  have := (adds Y (W := W) fun j _ a m => mk_mem_product (by rw [mem_Icc]; omega) (mem_image_of_mem _ m)).2.smul C⁻¹
  rw [inv_smul_smul₀ p.ne'] at this
  obtain ⟨G, a, b⟩ := poly Y (F := Y.emb.obj F) this z (by simpa only [Flat, h_emb] using f)
  refine ⟨(C : ℝ) • G, Submodule.smul_mem _ _ a, fun x u => ?_⟩
  grw [mul_assoc, ← b x fun s => le_sup_of_le_right (u s), Invariant.smul_val, number_tensor]
  nth_rw 2 [← C.abs_eq]; simp [← abs_mul, mul_sub, p.ne', -NNReal.abs_eq]; rfl

variable {𝔅 : ℕ → Bundles (Fin 2)} {K : ∀ i, Theory (𝔅 i)} {S : ∀ i, Sides (𝔅 i) r} {Y : ∀ i, Fibre (K i) (S i) n V c ν} {E A B : ∀ i, Cx (𝔅 i)}

theorem extrapolate {C : ℕ → RamanujanBound.LenCat ℚ} {M : ∀ i, (Y i).A.Mod (C i)} (R : Nets.Regular e M) (t : ∀ i, Nets.Tors (fun _ : Unit => (Y i).parts) (M i)) {G : ℕ → _}
    (m : ∀ i, G i ∈ polys n) (x) (T : Fin 2 → ℕ)
    (h : ∀ a : Fin 2 → ℕ, (∀ k, T k ≤ a k ∧ a k ≤ T k + n) → Lifting.Tiny e fun i => (Y i).α (shifted (M i) a).ranks - G i (x + c.d a)) :
    Lifting.Tiny e fun i => (Y i).α (M i).ranks - G i x := by
  obtain ⟨f, d⟩ : ∃ f : _ → ℕ → ℝ, ∀ a i, f a i = (Y i).α (shifted (M i) a).ranks - G i (x + c.d a) := ⟨_, fun _ _ => rfl⟩
  have z (a : Fin 2 → ℕ) (k : Fin 2) : Lifting.Tiny e fun i => alt n fun j => f (a + Pi.single k j) i :=
    (tiny_shifted (Y · |>.α) R t a k).congr fun i => by
      refine (add_zero _).symm.trans ?_
      rw [← alt_polys (c := c) (m i) (x + c.d a) k]; simp only [alt, d, ← sum_add_distrib, ← mul_add, map_add, add_assoc, sub_add_cancel]
  have b a l (_ : 1 ≤ n) := (h a l).congr (d a)
  refine (tiny_back (f := fun x => f ![x, 0]) (fun x => by convert z ![x, 0] 0 using 4; simp [Matrix.vecHead, Matrix.vecTail]) (T 0) fun x _ =>
    tiny_back (f := fun y => f ![T 0 + (x + 1), y]) (fun y => by convert z ![T 0 + (x + 1), y] 1 using 4; simp [Matrix.vecHead, Matrix.vecTail]) (T 1)
      fun y _ => b _ (by simp; omega) (by omega)).congr fun i => ?_
  rw [d, show ![0, 0] = (0 : Fin 2 → ℕ) by simp, map_zero, add_zero]; rfl

variable (Y) in
abbrev images (x : Fin 2 → ℝ) {F G : ∀ i, Cx (Y i).𝔉} (f : ∀ i, F i ⟶ G i) (i) := Abelian.image (((Y i).M ((Y i).L.twist 0 x)).map (f i))

theorem ranks_images (x) {F G : ∀ i, Cx (Y i).𝔉} (f : ∀ i, F i ⟶ G i) (i) : (images Y x f i).ranks = (Y i).ranks ((Y i).L.twist 0 x) (f i) :=
  (Y i).ranks_image _ _ _ _ (Abelian.image.fac _)

theorem ranks_shifted (x) {F G : ∀ i, Cx (Y i).𝔉} (f : ∀ i, F i ⟶ G i) (a i) : (shifted (images Y x f i) a).ranks = (images Y (x + c.d a) f i).ranks := by
  ext m; let _ := m.left; let _ := m.right
  have k x y := (Y i).A.grid.hom_le a (m.mem x y)
  refine (congrFun (ranks_images x f i) ⟨_, _, _, k⟩).trans ?_
  rw [ranks_images, show (Y i).L.twist 0 (x + c.d a) = ((Y i).L.twist 0 x).twist 0 (c.d a) by simp]
  exact (twist_arrow (Y i).scalar _ _ (fun _ => (map_add ..).symm) (fun _ => (map_add ..).symm) (fun x y => (Y i).mem (m.mem x y)) fun x y => (Y i).mem (k x y)).symm

theorem rank_image {A : Nets (Fin 2) n} {C : RamanujanBound.LenCat ℚ} {M N : A.Mod C} (u : M ⟶ N) (a) : RamanujanBound.rank ((Abelian.image.ι u).app a) = RamanujanBound.rank (u.app a) ∧
    RamanujanBound.len ((Abelian.image u).obj a) = RamanujanBound.rank (u.app a) :=
  have e := (RamanujanBound.rank_epi_comp ((Abelian.factorThruImage u).app a) _).symm.trans congr(RamanujanBound.rank (($(Abelian.image.fac u)).app a)); ⟨e, (RamanujanBound.rank_of_mono _).symm.trans e⟩

theorem reg_free (b : ∀ i j, (B i).deg j = 0) {x} (l : ∀ i j s, 0 ≤ x s + (𝔅 i).width ((B i).line j) s) :
    Nets.Regular e fun i => ((Y i).M ((Y i).L.twist 0 x)).obj ((Y i).emb.obj (B i)) := fun a k =>
  Lifting.Tiny.zero.of_le (fun _ => Lifting.Degrees.Mod.homology_nonneg _ (Nets.isChain ..)) fun i => ((Y i).homology_le rfl le_rfl fun _ _ t z _ =>
    h_le_cells _ fun j => by
      rw [← twist, twist_twist, twist_twist]; exact (Y i).nef (by simpa [b]) fun s => by grw [Pi.add_apply, Pi.add_apply, ← c.d_nonneg, zero_add, (Y i).emb.width, ← l]).trans (by simp)

theorem reg_lines (b : ∀ i, Lines (B i)) : Reg Y e 0 0 B ∧ Reg Y e (-1) 0 B := ⟨reg_cells (b · |>.1) fun i x s => by simpa using (b i).2 x s,
  Nets.Null.regular fun a => Lifting.Tiny.zero.of_le (fun _ => RamanujanBound.len_nonneg _) fun i => by
    rw [len_M, twist_twist, ← map_add, Theory.h, h_emb]; exact (Y i).vanishes (by simp [(b i).1]) fun x s => add_pos_of_nonneg_of_pos (c.d_nonneg ..) ((b i).2 ..)⟩

theorem reg_cone (a : ∀ i, Lines (A i)) (b : ∀ i, Lines (B i)) {h : ∀ i, A i ⟶ B i} {w} (nef : 0 ≤ w)
    (R : Nets.Regular e (images Y w fun i => (Y i).emb.map (h i))) :
    Lifting.Tiny e fun i => (Y i).value (B i) w - (Y i).α (images Y w (fun i => (Y i).emb.map (h i)) i).ranks - (Y i).value (cone (h i)) w := by
  let M i := (Y i).M ((Y i).L.twist 0 w)
  let g i := (Y i).emb.map (h i)
  have z i : Abelian.image.ι ((M i).map (g i)) ≫ (M i).map (toMappingCone (g i)) = 0 := Abelian.image_ι_comp_eq_zero <| by
    rw [← Functor.map_comp]; ext; exact RamanujanBound.rank_eq_zero_iff.1 (((Y i).rank_M ..).trans (of_null _ (exact_cokernel₂ _).null))
  have s : Nets.NearShort e _ _ := ⟨z, fun x => Lifting.Tiny.zero.of_le (fun i => Lifting.shortError_nonneg congr(($(z i)).app x)) fun i => by
    rw [Lifting.shortError, (rank_image ..).1, (rank_image ..).2, len_M, len_M, rank_M, rank_M, twist_twist, add_zero]
    have := h_cone_le ((Y i).L.twist 0 (w + c.d x)) (g i)
    grw [← twist_eq, Theory.h.eq_1 _ (Embedding.obj ..), h_emb,
      (Y i).vanishes (w := w + c.d x) (by simp [(a i).1]) fun x s => add_pos_of_nonneg_of_pos (add_nonneg (nef s) (c.d_nonneg ..)) ((a i).2 ..)] at this
    linarith [((Y i).L.twist 0 (w + c.d x)).exact (exact_cokernel₂ (g i))]⟩
  refine (s.adds (fun i => (Y i).α.valid.1) R (s.right R (reg_free (b · |>.1) fun i j s => add_nonneg (nef s) ((b i).2 j s).le))
    (fun i => ((Y i).tors _).sub (Abelian.image.ι _)) (fun i => (Y i).tors _) fun i => (Y i).tors _).congr fun i => ?_
  rw [← number_eq, ← number_eq, value, value, Invariant.like _ ((Y i).emb.coneLike _)]

variable (Y e) in
structure Presents (x : Fin 2 → ℝ) (h : ∀ i, A i ⟶ B i) {G : ∀ i, Cx (Y i).𝔉} (β : ∀ i, (Y i).emb.obj (B i) ⟶ G i) : Prop where
  regular : Nets.Regular e (images Y x β)
  kills {w} : 0 ≤ w → Lifting.Tiny e fun i => ((Y i).L.twist 0 w).ρ ((Y i).emb.map (h i) ≫ β i)
  spans : Lifting.Tiny e fun i => ((Y i).L.twist 0 (x + c.d fun _ => n)).ρ (ker (β i) ≫ toMappingCone ((Y i).emb.map (h i)))

theorem Presents.shifted_ranks_sub_value_small [NeZero n] {x} {h : ∀ i, A i ⟶ B i} {G : ∀ i, Cx (Y i).𝔉} {β : ∀ i, _ ⟶ G i} (P : Presents e Y x h β) (a : ∀ i, Lines (A i)) (b : ∀ i, Lines (B i))
    (l : ∀ i j s, 0 ≤ x s + (𝔅 i).width ((B i).line j) s) {T} (late : ∀ k, n ≤ T k) {w} (eq : x + c.d T = w) (nef : 0 ≤ w) :
    Nets.Regular e (images Y w fun i => (Y i).emb.map (h i)) ∧ Lifting.Tiny e fun i => (Y i).α (shifted (images Y x β i) T).ranks - (Y i).value (cone (h i)) w := by
  let M x i := (Y i).M ((Y i).L.twist 0 x)
  let g i := (Y i).emb.map (h i)
  have z i : Abelian.image.ι ((M x i).map (ker (β i))) ≫ Abelian.factorThruImage ((M x i).map (β i)) = 0 := Limits.zero_of_comp_mono (Abelian.image.ι _) <| by
    rw [Category.assoc, Abelian.image.fac]; refine Abelian.image_ι_comp_eq_zero ?_
    rw [← Functor.map_comp]; ext; exact RamanujanBound.rank_eq_zero_iff.1 (((Y i).rank_M ..).trans (of_null _ (exact_ker _).null))
  have s : Nets.NearShort e _ _ := ⟨z, fun a => Lifting.Tiny.zero.congr fun i => by
    rw [Lifting.shortError, RamanujanBound.rank_of_epi ((Abelian.factorThruImage ((M x i).map (β i))).app a), (rank_image ..).1, (rank_image ..).2, (rank_image ..).2, len_M, rank_M, rank_M]
    linarith [(((Y i).L.twist 0 x).twist 0 (c.d a)).exact (exact_ker (β i))]⟩
  have rank i a : RamanujanBound.rank ((Abelian.image.ι ((M x i).map (ker (β i))) ≫ (M x i).map (toMappingCone (g i))).app a) = ((Y i).L.twist 0 (x + c.d a)).ρ (ker (β i) ≫ toMappingCone (g i)) := by
    rw [← RamanujanBound.rank_epi_comp ((Abelian.factorThruImage ((M x i).map (ker (β i)))).app a), ← Lifting.Degrees.Mod.comp_app, ← Category.assoc, Abelian.image.fac, ← Functor.map_comp, rank_M, twist_twist, add_zero]
  have gen a : Lifting.Tiny e fun i => ((Y i).L.twist 0 (w + c.d a)).ρ (ker (β i) ≫ toMappingCone (g i)) := by
    obtain ⟨T, rfl⟩ := exists_add_of_le (a := fun _ => n) (b := T) late
    exact (generated (s.left (reg_free (b · |>.1) l) P.regular) _ (P.spans.congr (rank · _)) (T + a)).congr fun i => by simp only [rank, ← eq, map_add, add_assoc]
  have R : Nets.Regular e (images Y w β) := Nets.regular_iff.2 fun W =>
    (Nets.Regular.defect (N := fun i => shifted (images Y x β i) T) (fun a k => (P.regular (a + T) k).congr fun i => by simp only [add_right_comm a T]; rfl) W).congr fun i =>
      (Nets.defect_of_ranks (c := 1) (by rw [ranks_shifted, eq, one_smul]) W).trans (one_mul _)
  let f i := (M w i).map (g i) ≫ Abelian.factorThruImage ((M w i).map (β i))
  have small a : Lifting.Tiny e fun i => RamanujanBound.rank ((f i).app a) := (P.kills (add_nonneg nef (c.d_nonneg a))).congr fun i => by
    rw [← RamanujanBound.rank_comp_mono _ ((Abelian.image.ι ((M w i).map (β i))).app a), ← Lifting.Degrees.Mod.comp_app, Category.assoc, Abelian.image.fac, ← Functor.map_comp, rank_M, twist_twist, add_zero]
  have q : Nets.NearIso e (Limits.cokernel.π <| f ·) := fun a => (small a).congr fun i => by
    rw [RamanujanBound.isoError, RamanujanBound.len_kernel, RamanujanBound.len_cokernel, RamanujanBound.rank_of_epi, Lifting.Degrees.Mod.len_cokernel]; ring
  have z i : Abelian.image.ι ((M w i).map (g i)) ≫ Abelian.factorThruImage _ ≫ Limits.cokernel.π (f i) = 0 :=
    Abelian.image_ι_comp_eq_zero ((Category.assoc ..).symm.trans (Limits.cokernel.condition _))
  have s : Nets.NearShort e _ _ := ⟨z, fun a => ((gen a).add (small a)).of_le (fun i => Lifting.shortError_nonneg congr(($(z i)).app a)) fun i => by
    rw [Lifting.shortError, RamanujanBound.rank_of_epi ((_ ≫ Limits.cokernel.π (f i)).app a), Lifting.Degrees.Mod.len_cokernel, (rank_image ..).1, (rank_image ..).2, (rank_image ..).2, len_M, rank_M,
      rank_M, twist_twist, add_zero]
    set L := (Y i).L.twist 0 (w + c.d a)
    linarith [L.exact (exact_ker (β i)), L.exact (exact_cokernel₂ (g i)), sylvester L (ker (β i)) (toMappingCone (g i))]⟩
  have Q := q.regular.1 R
  have I := s.left (reg_free (b · |>.1) fun i j s => add_nonneg (nef s) ((b i).2 j s).le) Q
  have t i := ((Y i).tors _).sub (Abelian.image.ι ((M w i).map (β i)))
  refine ⟨I, (((q.adds (fun i => (Y i).α.valid.1) Q t fun i => (t i).quot (Limits.cokernel.π _)).add (reg_cone a b nef I)).sub (s.adds (fun i => (Y i).α.valid.1) I Q
    (fun i => ((Y i).tors _).sub (Abelian.image.ι _)) (fun i => (Y i).tors _) fun i => (t i).quot (Limits.cokernel.π _))).congr fun i => ?_⟩
  rw [ranks_shifted, eq, ← number_eq, value.eq_1 _ (B i)]; ring

end Fibre

variable (n N) in
theorem compare [NeZero n] : ∃ r > 0, ∀ V, ∃ r₀ > 0, ∀ {c₁ c₂ ν₁ ν₂}, Agree n c₁ c₂ ν₁ ν₂ → c₁.step 1 = c₁.step 0 → (∀ s, c₁.step s ≤ r₀) → (∀ s, c₂.step s ≤ r₀) →
    (∀ p, ν₁ p ∈ Nets.within _ V) → (∀ p, ν₂ p ∈ Nets.within _ V) → ∀ {𝔅 : ℕ → Bundles (Fin 2)} {K : ∀ i, Theory (𝔅 i)} {S : ∀ i, Sides (𝔅 i) r} [∀ i, (𝔅 i).Perfect]
      {Y₁ : ∀ i, Fibre (K i) (S i) n V c₁ ν₁} {Y₂ : ∀ i, Fibre (K i) (S i) n V c₂ ν₂}, (∀ i, Divisible (𝔅 i)) → (∀ i, (K i).Cells) → (∀ i, (K i).Passes N) →
      (∀ i, (Y₁ i).L.Dim N) → (∀ i, (Y₂ i).L.Dim N) → ∀ {e : ℕ → ℝ} {A B : ∀ i, Cx (𝔅 i)} {h : ∀ i, A i ⟶ B i} {T}
      {G₁ : ∀ i, Cx (Y₁ i).𝔉} {G₂ : ∀ i, Cx (Y₂ i).𝔉} {β₁ : ∀ i, _ ⟶ G₁ i} {β₂ : ∀ i, _ ⟶ G₂ i},
        (∀ i, 0 < e i) → (∀ k, n ≤ T k) → (∀ i, Lines (A i)) → (∀ i, ∃ u ≥ c₁.d T, (B i).Pure u 0) → Fibre.Presents e Y₁ (-c₁.d T) h β₁ → Fibre.Presents e Y₂ (-c₁.d T) h β₂ →
          Lifting.Tiny e fun i => (Y₁ i).α (Fibre.images Y₁ (-c₁.d T) β₁ i).ranks - (Y₂ i).α (Fibre.images Y₂ (-c₁.d T) β₂ i).ranks := by
  obtain ⟨r, z, main⟩ := langton (Fin 2) N
  refine ⟨r, z.1, fun V => (exists_balanced n N V z).imp fun r₀ ⟨p, bal⟩ => ⟨p, fun {c₁ c₂ ν₁ ν₂} agree eq s₁ s₂ w₁ w₂ => ?_⟩⟩
  obtain ⟨W, C, p, w, bal⟩ := bal agree s₁ s₂ w₁ w₂
  obtain ⟨U, M, main⟩ := main W w
  obtain ⟨ρ, le⟩ := Finite.exists_le fun q : U × Fin 2 => |q.1.1.2 q.2|
  intro 𝔅 K S _ Y₁ Y₂ Q cells d d₁ d₂ e A B h T _ _ β₁ β₂ pos late a pure P₁ P₂
  choose _ wide pure using pure
  have b i : Lines (B i) := ⟨(pure i).deg, fun j s => (pure i).width j ▸ (wide i s).trans_lt' (mul_pos (Nat.cast_pos.2 ((NeZero.pos n).trans_le (late _))) (c₁.pos s))⟩
  have start i j s : 0 ≤ (-c₁.d T) s + (𝔅 i).width ((B i).line j) s := by simpa [(pure i).width] using wide i s
  have u : Fibre.Reg Y₁ e (-1) 0 (cone <| h ·) := (Fibre.reg_lines a).1.kernel (Fibre.reg_lines b).1 h ((Nets.nearShort fun _ => Lifting.Degrees.Mod.isShort_kernel _).right
    (P₁.shifted_ranks_sub_value_small a b start late (w := c₁.d 0) (by simp) (by simp)).1 (Fibre.reg_lines b).1) fun x => Lifting.Tiny.zero.of_le (by simp) fun i =>
      (Y₁ i).vanishes (by simp [(b i).1]) fun x s => add_pos_of_nonneg_of_pos (c₁.d_nonneg ..) ((b i).2 ..)
  obtain ⟨X, room⟩ : ∃ X, (2 * n + 1) * r₀ = X := ⟨_, rfl⟩
  obtain ⟨k, R, P, poly⟩ := Fibre.exists_values n V c₁ X
  obtain ⟨t, o, F, v, m, tiny, f⟩ := Fibre.exists_flat (E := (cone <| h ·)) pos cells (Fin.forall_fin_two.2 ⟨rfl, eq⟩) (fun i => Sum.rec (b i).2 (a i).2)
    (fun i => by rintro (x | x) <;> simp [(a i).1, (b i).1]) u (d · |>.dim) (k ⊔ U.sup (·.1.natAbs)) (R ⊔ (ρ + X) ⊔ X)
  choose G mem g using fun i => poly (Y₁ i) (F := F i ⊠ cell _ fun _ => t) (f i).1 fun j a b w l => by
    simpa [h_cell, tw, add_comm] using (f i).2.2.2 j a (le_sup_of_le_left b) w fun s => (l s).trans (by simp)
  have near (x : Fin 2 → ℝ) (l : ∀ s, |x s| ≤ X) : (Lifting.Tiny e fun i => (Y₁ i).value (cone (h i)) (x + fun _ => t) - G i x) ∧
      Lifting.Tiny e fun i => (Y₁ i).value (cone (h i)) (x + fun _ => t) - (Y₂ i).value (cone (h i)) (x + fun _ => t) := by
    have b s : t - (R ⊔ (ρ + X) ⊔ X) ≤ (x + fun _ : Fin 2 => t) s := by grw [← le_sup_right]; dsimp; linarith [(abs_le.1 (l s)).1]
    simp only [fun i => (Y₁ i).value_keeps (f i).2.1 b, fun i => (Y₂ i).value_keeps (f i).2.1 b]
    refine ⟨(tiny.mul P).of_abs_le fun i => (Y₁ i).value_cell .. ▸ g i x l, (((tiny.mul #U).mul M).mul C⁻¹).of_abs_le fun i => ?_⟩
    have := main (Q i) (cells i) (d i) (bal (Y₁ i) (Y₂ i) (d₁ i) (d₂ i)) (F i ⊠ cell _ (x + fun _ => t)) fun c s => by grw [(f i).2.2.1 c.1 s, b s]; simp [add_comm]
    have z := (f i).1
    grw [defect, size, sum_le_card_nsmul _ _ (m i), nsmul_eq_mul, card_filter_le] at this
    · rw [← zero_add (x + _), ← Fibre.value_cell, ← Fibre.value_cell]
      exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 p)).2 (by simpa [Fibre.value, sub_eq_add_neg] using this)
    intro q u; rw [mem_filter] at u
    simpa [h_cell, tw, add_comm (fun _ => t), add_assoc] using (f i).2.2.2 q.1 u.2 (le_sup_of_le_right (le_sup (f := (·.1.natAbs)) u.1)) (q.2 + x) fun s => by
      grw [Pi.add_apply, abs_add_le, le (⟨q, u.1⟩, s), l]; simp
  have back {c ν} {Y : ∀ i, Fibre (K i) (S i) n V c ν} {H : ∀ i, Cx (Y i).𝔉} {β : ∀ i, _ ⟶ H i} (P : Fibre.Presents e Y (-c₁.d T) h β) (small : ∀ s, c.step s ≤ r₀)
      (near : ∀ x : Fin 2 → ℝ, (∀ s, |x s| ≤ X) → Lifting.Tiny e fun i => (Y i).value (cone (h i)) (x + fun _ => t) - G i x) :=
    Fibre.extrapolate P.regular (fun i => ((Y i).tors _).sub (Abelian.image.ι _)) mem (-c₁.d T - fun _ => t)
      (fun k => ⌈(t + c₁.d T (c.swap.symm k)) / c.step (c.swap.symm k)⌉₊ + n) fun y l => by
        have bound s : c.d y s - (t + c₁.d T s) ∈ Set.Icc 0 X := by
          have q := c.pos s
          have x := l (c.swap s); simp only [Equiv.symm_apply_apply] at x; rify at x
          have u := Nat.le_ceil ((t + c₁.d T s) / c.step s); have v := Nat.ceil_lt_add_one (div_nonneg (add_nonneg o (c₁.d_nonneg T s)) q.le)
          rw [c.d_apply, ← div_mul_cancel₀ (t + _) q.ne', ← sub_mul, ← room]
          exact ⟨mul_nonneg (by linarith) q.le, mul_le_mul (by linarith) (small s) q.le (by positivity)⟩
        exact ((P.shifted_ranks_sub_value_small a b start (T := y) (fun k => by have := l k; omega) (w := (-c₁.d T - fun _ => t) + c.d y + fun _ => t) (by abel) fun s => by
          dsimp [-Scale.d_apply]; linarith [(bound s).1]).2.add (near ((-c₁.d T - fun _ => t) + c.d y) fun s => by
            rw [abs_le]; dsimp [-Scale.d_apply]; constructor <;> linarith [(bound s).1, (bound s).2])).congr fun _ => (sub_add_sub_cancel ..).symm
  exact ((back P₁ s₁ (near · · |>.1)).sub (back P₂ s₂ fun x l => ((near x l).1.sub (near x l).2).congr (by simp))).congr (by simp)

end SteinbergForms.Canonical.Langton
