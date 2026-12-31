import Gln.GaussianModel.SteinbergForms.Canonical.Langton.VanishingCohomology

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Theory Filter Matrix

variable {σ : Type} {𝔅 : Bundles σ} {r m T T' : ℝ}

section
variable {A B F G H : Cx 𝔅}

theorem exists_factor {φ : F ⟶ G} (f : A ⟶ fib φ) : ∃ u, toMappingCone (f ≫ Cx.ker φ) ≫ u = φ ∧ ∀ K : Theory 𝔅, K.h (cone u) = (K.tw 1 0).h (cone f) := by
  obtain ⟨h, x, a, -, e⟩ := exists_rows (mat_maps f)
  have d := d_mat f
  simp only [e, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at d
  refine ⟨hom (fromCols (mat φ) h) (cols_maps (mat_maps φ) fun i j => Bundles.When.mono (x i j) (by dsimp; omega))
    (by blocks [e, d_mat, ← d.1]), by ext1; simp, fun K => .trans (K.h_like ?_) (h_shift ..)⟩
  exact { e := (Equiv.sumAssoc ..).symm, s := Sum.elim (-1) 1, line := by rintro (i | i | i) <;> rfl, deg := by rintro (i | i | i) <;> simp
          d := by rintro (i | i | i) (j | j | j) <;> simp [e] }

theorem ρ_tensor_le (K : Theory 𝔅) (f : F ⟶ G) (g : G ⟶ H) {S : Sides 𝔅 r} {p} (b : S.Row p) {c} (h : (K.twist 0 S.w).h G ≤ (K.twist 0 S.w).ρ f + c) :
    K.ρ (g ⊡ b.x) ≤ K.ρ ((f ≫ g) ⊡ b.x) + Fintype.card b.A.ι * c := by
  have := sylvester K (f ⊡ 𝟙 _) (g ⊡ b.x)
  simp [h_tensor, ← tensor_ρ, K.tensor_pure b.pure] at this
  linarith [mul_le_mul_of_nonneg_left h (Fintype.card b.A.ι).cast_nonneg]

theorem ρ_tensor_le' (K : Theory 𝔅) (g : G ⟶ H) (x : A ⟶ 𝔅.unit) : K.ρ (𝟙 G ⊡ x) ≤ K.ρ (g ⊡ x) + (K.tw (-1) 0).h (cone g) := by
  have := sylvester K (𝟙 G ⊡ x) (g ⊡ 𝟙 _)
  simp [h_tensor] at this; linarith [h_le_fibre K g]

namespace Sides
variable (S : Sides 𝔅 r) (K : Theory 𝔅) (k : ℕ) (f : F ⟶ G) (g : G ⟶ H)

theorem comm (x) : Commute S.ϖ x := by
  obtain ⟨g, e⟩ := (𝔅.fixed x).back.exists
  simpa [S.fixed, e] using (𝔅.commute x S.ϖ).symm.map (MulSemiringAction.toRingHom _ _ g)

def times : F ⟶ G := hom (S.ϖ ^ k • mat f) (fun i j => ⟨by
    induction k with
    | zero => simpa using (mat_maps f i j).1
    | succ k h => simpa [pow_succ', mul_assoc] using 𝔅.comp_mem (S.mem (G.one_mem i)) h, fun n => (mat_maps f i j).2 (right_ne_zero_of_mul n)⟩) <| by
  rw [Matrix.smul_mul, ← d_mat]; ext; simp [mul_apply, Finset.mul_sum, ((S.comm _).pow_left k).left_comm]

@[simp] theorem mat_times : mat (S.times k f) = S.ϖ ^ k • mat f := rfl
theorem comp_times : f ≫ S.times k g = S.times k (f ≫ g) := by ext1; simp
theorem times_comp : S.times k f ≫ g = S.times k (f ≫ g) := by ext; simp [mul_apply, Finset.mul_sum, ((S.comm _).pow_left k).left_comm]
@[simp] theorem times_zero : S.times 0 f = f := by ext1; simp
theorem times_succ : S.times (k + 1) f = S.times k (S.times 1 f) := by ext1; simp [smul_smul, pow_succ]

instance (p) : Inhabited (S.Row p) := ⟨(0 : free (𝔅.O S.w) Empty 0 ⟶ _), pure_free .., nofun⟩

variable {S} in
abbrev Row.join {p} (a b : S.Row p) : S.Row p := ⟨desc a.x b.x, ⟨Sum.rec a.pure.1 b.pure.1, Sum.rec a.pure.2 b.pure.2⟩, Sum.rec a.mem b.mem⟩

theorem ρ_inside {p} (a b : S.Row p) : ∃ c : S.Row p, ∀ (K : Theory 𝔅) {F G} (g : F ⊠ 𝔅.unit ⟶ G), Null (𝟙 F ⊡ a.x ≫ g) →
    K.ρ (g ⊡ b.x) ≤ K.ρ (𝟙 F ⊡ c.x) - K.ρ (𝟙 F ⊡ a.x) := by
  let e : Like (𝔅.unit ⊠ 𝔅.unit) 𝔅.unit := { e := .prodPUnit _, line := by simp, deg := by simp, d := by simp }
  refine ⟨.join ⟨a.x ⊡ 𝟙 _ ≫ e.map, a.pure.tensor pure_unit, fun j => by simpa [mul_apply, Like.map, Like.matrix, e, Fintype.sum_prod_type] using S.smul_mem .left (a.mem j.1)⟩
    ⟨𝟙 _ ⊡ b.x ≫ e.map, pure_unit.tensor b.pure, fun j => by simpa [mul_apply, Like.map, Like.matrix, e, Fintype.sum_prod_type] using S.smul_mem .right (b.mem j.2)⟩, fun K F G g n => ?_⟩
  obtain ⟨h, k⟩ : ∃ h : _ ⟶ (G ⊠ 𝔅.unit).move α, ∀ {A B} (x : A ⟶ _) (y : B ⟶ 𝔅.unit), K.ρ (𝟙 F ⊡ (x ⊡ y) ≫ h) = K.ρ ((𝟙 F ⊡ x ≫ g) ⊡ y) :=
    ⟨CategoryTheory.inv (Cx.assoc ..).map ≫ moveMap α (g ⊡ 𝟙 _), fun {A B} x y => by
      rw [← K.iso_comp (Cx.assoc F A B).map, reassoc_of% assoc_comm]; simp [← moveMap_comp]⟩
  have u := K.frobenius (𝟙 F ⊡ lift (𝟙 _) 0) (𝟙 F ⊡ desc (a.x ⊡ 𝟙 _) (𝟙 _ ⊡ b.x)) h
  have v := K.le_right (𝟙 F ⊡ lift 0 (𝟙 _)) (𝟙 F ⊡ desc (a.x ⊡ 𝟙 _) (𝟙 _ ⊡ b.x) ≫ h)
  have w := K.le_left₂ (𝟙 F) (desc (a.x ⊡ 𝟙 _) (𝟙 _ ⊡ b.x) ≫ e.map) (CategoryTheory.inv e.map)
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, desc_comp] at w
  simp [← Category.assoc, k, K.of_null (null_tensor n _), K.assoc] at u v
  linarith

theorem ρ_outside (a : S.Row true) (b : S.Row false) : K.ρ (𝟙 F ⊡ a.x ⊡ b.x) ≤ K.ρ (S.times 1 (𝟙 F)) := by
  choose c m e using fun j : a.A.ι × b.A.ι => S.cover (a.mem j.1) (b.mem j.2)
  obtain ⟨c, e⟩ : ∃ c : a.A ⊠ b.A ⟶ 𝔅.unit ⊠ 𝔅.unit, mat (a.x ⊡ b.x) = S.ϖ • mat c :=
    ⟨hom (.of fun _ => c) (fun _ j => ⟨by simpa using m j, by simp [a.pure.deg, b.pure.deg]⟩) (by simp [a.pure.d, b.pure.d]), Matrix.ext fun _ => e⟩
  have : 𝟙 F ⊡ (a.x ⊡ b.x) = S.times 1 (𝟙 F) ⊡ c := by ext1; rw [mat_tensor, e]; ext; simp [S.fixed, (S.comm _).left_comm, mul_assoc]
  grw [← K.assoc, this, le_tensor_target]; simp [tensor_tensor]

end Sides

@[simp] theorem Invariant.unit (δ : Invariant 𝔅) : δ (F ⊠ 𝔅.unit) = δ F := by simpa using δ.copies F Unit

@[simps] def probe (K : Theory 𝔅) (x : A ⟶ B) : Invariant 𝔅 where
  val F := K.ρ (𝟙 F ⊡ x)
  iso e := (K.le_of_comp (e.hom ⊡ 𝟙 _) (e.inv ⊡ 𝟙 _) (by simp)).antisymm (K.le_of_comp (e.inv ⊡ 𝟙 _) (e.hom ⊡ 𝟙 _) (by simp))
  move g F := by rw [← moveMap_id, move_tensor]
  copies F a := by intros; rw [← tensor_id, Theory.right_comm, ← tensor_ρ, K.tensor_pure (w := 0) (n := 0) ⟨by simp, by simp⟩]; simp

theorem le_level (K : Theory 𝔅) {W : Window σ} {q} (n : q ∈ W) (j) (f : F ⟶ G) : ((K.twist 0 q.2).tw j 0).ρ f ≤ level K W j f := by
  grw [← twist_eq, level, ← Finset.single_le_sum (by simp) n]

end

variable [Finite σ] {K : Theory 𝔅} {W : Window σ} {δ : Invariant 𝔅} {S : Sides 𝔅 r} {P F G : ℕ → Cx 𝔅}

theorem HasCuts.image (c : HasCuts K m) (φ : ∀ i, F i ⟶ G i) (T) (h : Low late (fun _ => K) F 0 T') (b : T - 20 * m ≤ T' := by linarith) :
    ∃ (A I : ℕ → Cx 𝔅) (p : ∀ i, F i ⟶ I i) (u : ∀ i, I i ⟶ G i), (∀ i, p i ≫ u i = φ i) ∧ Low late (fun _ => K) I 0 T' ∧
      High late (fun _ => K) (fun i => cone (u i)) 0 (T - m) ∧ Low late (fun _ => K) A 0 (T + m) ∧ ∀ i (K : Theory 𝔅), K.h (I i) ≤ K.ρ (p i) + (K.tw 1 0).h (A i) := by
  obtain ⟨A, f, c⟩ := c 0 T fun i => fib (φ i)
  choose u e x using fun i => exists_factor (f i)
  exact ⟨A, _, _, u, e, fun _ _ _ _ => Gone.cone _ c.low'.gone h.gone, fun k t _ b => (c.high (k + 1) t (by omega) b).mono (by simp [x]), c.low,
    fun _ _ => h_cone_le ..⟩

variable (r K W) in
structure Under (F : ℕ → Cx 𝔅) (E : Cx 𝔅) (k : ℕ) : Prop where
  le (j) : ∀ q ∈ W, Tiny late fun i => ((K.twist 0 q.2).tw j 0).h (F i) - ((K.twist 0 q.2).tw j 0).h E
  gauge {U : Window σ} {C θ ψ} : U.Within r → Gauge K W U C θ ψ → Tiny late fun i => ψ (F i) - ψ E - k * θ * size K W (𝟙 E)

omit [Finite σ] in
theorem Under.size {E k} (h : Under r K W F E k) : Tiny late fun i => size K W (𝟙 (F i)) - size K W (𝟙 E) :=
  (Tiny.sum fun q n => h.le q.1 q n).mono fun _ => by simp only [← twist_eq, Finset.sum_sub_distrib]; rfl

variable {E : Cx 𝔅} (H : Tame (fun _ : ℕ => K) r m) (w : W.Within r) (c : HasCuts K m) (β : Balanced K W δ S)
include H w

theorem Under.sub {k} (h : Under r K W G E k) (u : ∀ i, F i ⟶ G i) (a : Low late (fun _ => K) F 0 (-m)) (e : High late (fun _ => K) (fun i => cone (u i)) 0 m) :
    Under r K W F E k where
  le j q n := (lt_or_ge 0 j).elim (fun l => (H.low a (w q n) j 0 l (by simp)).mono (by simp)) fun _ =>
    ((h.le j q n).add (H.high e (w q n) (j + -1) 0 (by omega) (by simp))).mono fun i => by grw [h_le_fibre _ (u i), le_target, tw_tw, add_zero]; linarith
  gauge {_ C _ _} w g := ((h.gauge w g).add ((Tiny.sum fun q n => H.high e (w q n) (-1) 0 (by simp) (by simp)).mul C.coe_nonneg)).mono fun i => by
    grw [g.sub (u i), level]; simp only [← twist_eq]; linarith

theorem Under.quot {k} (h : Under r K W G E k) (u : ∀ i, F i ⟶ G i) (a : Low late (fun _ => K) F 0 (-m)) (e : High late (fun _ => K) (fun i => cone (u i)) 0 m) : Under r K W (fun i => cone (u i)) E (k + 2) := by
  have le (j) (q) (n : q ∈ W) : Tiny late fun i => ((K.twist 0 q.2).tw j 0).h (cone (u i)) - ((K.twist 0 q.2).tw j 0).h E :=
    (lt_or_ge j 0).elim (fun l => (H.high e (w q n) j 0 l (by simp)).mono (by simp)) fun _ =>
      ((h.le j q n).add (H.low a (w q n) (j + 1) 0 (by omega) (by simp))).mono fun i => by grw [h_cone_le, le_source, tw_tw, add_zero]; linarith
  refine ⟨le, fun {_ C θ _} w g => (((h.gauge w g).add ((h.size.add (Tiny.sum fun q n => le q.1 q n)).mul θ.coe_nonneg)).add
    ((Tiny.sum fun q n => H.low a (w q n) 1 0 (by simp) (by simp)).mul C.coe_nonneg)).mono fun i => ?_⟩
  grw [g.quot (u i)]; simp only [← twist_eq, level, Langton.size, Finset.sum_sub_distrib]; push_cast; linarith

include β

theorem tiny_ext (u : ∀ i, F i ⟶ G i) (a : Low late (fun _ => K) F 0 (-m)) (b : Low late (fun _ => K) G 0 (-m)) (d : High late (fun _ => K) G 0 m)
    (e : High late (fun _ => K) (fun i => cone (u i)) 0 m) (ε) (x : High late (fun _ => K) F 0 m → Tiny late fun i => |δ (F i)| - ε)
    (y : Low late (fun _ => K) (fun i => cone (u i)) 0 (-m) → Tiny late fun i => |δ (cone (u i))| - 2 * ε) : Tiny late fun i => |δ (G i)| - 3 * ε :=
  have f : High late (fun _ => K) F 0 m := fun _ _ _ _ => Gone.source u d.gone e.gone
  have g : Low late (fun _ => K) (fun i => cone (u i)) 0 (-m) := fun _ _ _ _ => Gone.cone u a.gone b.gone
  ((((H.defect w a f).add (H.defect w b d)).add (H.defect w g e)).add ((x f).add (y g))).mono fun i => by
    grw [← β.cone, ← abs_sub_abs_le_abs_sub, ← abs_sub_abs_le_abs_sub]; linarith

include c

theorem tiny_thin {N} (pos : Positive E) (U : Under r K W P E N) (a : Low late (fun _ => K) P 0 (-3 * m)) (b : High late (fun _ => K) P 0 (7 * m))
    (z : ∀ p ∈ W, Tiny late fun i => ((K.twist 0 p.2).tw 0 (5 * m)).ρ (S.times 1 (𝟙 (P i)))) : Tiny late fun i => |δ (P i)| := by
  suffices ∀ ε > 0, Tiny late fun i => |δ (P i)| - 3 * ε from fun ε p =>
    (this (ε / 4) (by positivity) (ε / 4) (by positivity)).mono fun _ h => by dsimp only at h ⊢; linarith
  intro ε hε
  have := H.pos
  obtain ⟨R, le⟩ := Finite.exists_le fun p : E.ι × σ => 𝔅.width (E.line p.1) p.2
  obtain ⟨θ, hθ, lt⟩ := exists_pos_mul_lt hε (Fintype.card E.ι + (N + 3) * size K W (𝟙 E))
  lift θ to NNReal using hθ.le
  choose B V C ψ within g small bound using (β.side · R θ hθ)
  have side (s) {F : ℕ → Cx 𝔅} {k} (U : Under r K W F E k) (a : Low late (fun _ => K) F 0 (-m)) (b : High late (fun _ => K) F 0 m) (l : k ≤ N + 2) :
      Tiny late fun i => |δ (F i)| - ε - C s * level K W 0 (𝟙 (F i) ⊡ (B s).x) :=
    (((U.gauge (within s) (g s)).add (U.size.mul θ.coe_nonneg)).add ((H.defect w a b).mul (C s).coe_nonneg)).mono fun i => by
      have : 0 ≤ size K W (𝟙 E) := Finset.sum_nonneg (by simp)
      grw [l]; push_cast; linarith [bound s (F i), small s E fun i s => ⟨pos i s, le (i, s)⟩]
  obtain ⟨A, best⟩ := exists_best (hyperfilter ℕ) (fun (a : S.Row true) i => C true * level K W 0 (𝟙 (P i) ⊡ a.x)) (C true * level K W 0 (𝟙 E)) hε
    (fun _ _ => mul_nonneg (by simp) (Finset.sum_nonneg (by simp))) fun a => ((Tiny.sum (U.le 0)).mul (C true).coe_nonneg).mono fun i => by
      simp only [← mul_sub, level, ← Finset.sum_sub_distrib, tw_zero]; gcongr; exact (le_tensor_target ..).trans (by simp)
  have a₁ : Low late (fun _ => K) (P · ⊠ 𝔅.unit) 0 (-3 * m) := by simpa only [Low, Gone, h_tensor, tensor_unit] using a
  have o {P : ℕ → Cx 𝔅} (b : High late (fun _ => K) P 0 (7 * m)) : High late (fun _ => K) (P · ⊠ 𝔅.unit) 0 (7 * m) := by
    simpa only [High, Gone, h_tensor, tensor_unit] using b
  replace U : Under r K W (P · ⊠ 𝔅.unit) E N := ⟨by simpa only [h_tensor, tensor_unit] using U.le, fun w g => by simpa using U.gauge w g⟩
  obtain ⟨Z, I, p, u, e, x, y, v, l⟩ := c.image (T' := -2 * m) (fun i => 𝟙 (P i) ⊡ A.x) (2 * m) fun k t x y =>
    ((H.low a S.abs_le k t x (by linarith)).mul (Fintype.card A.A.ι).cast_nonneg).mono fun i => by rw [h_tensor]; simp [K.tensor_pure A.pure]
  refine (tiny_ext H w β u x.mono a₁.mono (o b).mono y.mono ε (fun h => ?_) fun h => ?_).mono (by simp)
  · refine ((side false (U.sub H w u x.mono y.mono) x.mono h (by simp)).add ((Tiny.sum fun q n => ?_).mul (C false).coe_nonneg)).mono fun _ => (sub_add_cancel ..).ge
    have s : Tiny late fun i => ((K.twist 0 q.2).tw 0 (5 * m)).ρ (u i ⊡ (B false).x) := ((z q n).add
      (((H.twist 0 q.2).low (H.low v (w q n)) S.abs_le 1 (5 * m) one_pos (by linarith)).mul (Nat.cast_nonneg _))).mono fun i => by
        grw [ρ_tensor_le _ (p i) _ _ (l i _), e, S.ρ_outside, twist_tw, tw_tw, add_zero, zero_add]
    refine (((H.twist 0 q.2).socle (H.high (o (o b)) (w q n)) s 0).add (H.high y (w q n) (-1) 0 (by simp) (by linarith))).mono fun i => ?_
    simpa using ρ_tensor_le' ..
  · obtain ⟨A', k⟩ := S.ρ_inside A (B true)
    refine (((side true (U.quot H w u x.mono y.mono) h y.mono le_rfl).add (best A')).add ((Tiny.sum fun q n => ((H.twist 0 q.2).low (H.low x (w q n)) S.abs_le 1 0 one_pos
      (by linarith)).mul (Fintype.card (B true).A.ι).cast_nonneg).mul (C true).coe_nonneg)).mono fun i => ?_
    have := mul_le_mul_of_nonneg_left (W.sum_le_sum fun q _ => (ρ_tensor_le (K.twist 0 q.2) _ (𝟙 _) (B true) (h_cone_le _ (u i))).trans
      (add_le_add (k _ _ (by simpa [← e] using comp_null (p i) (exact_cokernel₂ (u i)).null)) le_rfl)) (C true).coe_nonneg
    simp only [level, Finset.sum_add_distrib, Finset.sum_sub_distrib] at this ⊢; linarith only [this]

theorem tiny_narrow {N} (pos : Positive E) (U : Under r K W G E N) (a : Low late (fun _ => K) G 0 (-3 * m)) (b : High late (fun _ => K) G 0 (10 * m)) :
    Tiny late fun i => |δ (G i)| := by
  have := H.pos
  suffices ∀ k (F : ℕ → Cx 𝔅) (v : ∀ i, F i ⟶ G i) {N}, Under r K W F E N → Low late (fun _ => K) F 0 (-3 * m) → High late (fun _ => K) F 0 (7 * m) →
      Tiny late (fun i => (K.tw 0 m).h (F i) - (K.tw 0 m).ρ (v i)) → Tiny late (fun i => (K.tw 0 (9 * m)).ρ (S.times k (v i))) →
        Tiny late fun i => |δ (F i)| by
    obtain ⟨k, e⟩ := S.nil
    exact this k G (fun _ => 𝟙 _) U a b.mono (.zero (by simp)) (.zero fun i => by simp [show S.times k (𝟙 (G i)) = 0 by ext1; simp [e]])
  intro k F v N U a d x z
  induction k generalizing F N with
  | zero => exact (H.size w a.mono (H.earlier d ((x.add (H.socle b z m)).mono (by simp)))).mono fun _ => β.abs_le _
  | succ k h =>
    obtain ⟨A, I, p, u, e, s, y, o, l⟩ := c.image (fun i => S.times 1 (𝟙 (F i))) (8 * m) a
    refine (tiny_ext H w β u s.mono a.mono d.mono y.mono 0
      (fun _ => (h I (fun i => u i ≫ v i) (U.sub H w u s.mono y.mono) s (fun _ _ _ _ => Gone.source u d.gone y.gone) ?_ ?_).mono (by simp))
      fun _ => (tiny_thin H w c β pos (U.quot H w u s.mono y.mono) (fun _ _ _ _ => Gone.cone u s.gone a.gone) y.mono fun q n => ?_).mono (by simp)).mono (by simp)
    · refine (x.add (y (-1) m (by simp) (by linarith))).mono fun i => ?_
      have := h_le_fibre (K.tw 0 m) (u i)
      simp at this; linarith [sylvester (K.tw 0 m) (u i) (v i)]
    · refine (z.add (o 1 (9 * m) one_pos (by linarith))).mono fun i => ?_
      have := (sylvester (K.tw 0 (9 * m)) (p i) (S.times k (u i ≫ v i)))
      grw [l, S.comp_times, ← Category.assoc, e, S.times_comp, ← S.times_succ] at this
      simp at this; linarith
    · refine (H.low s (w q n) 1 (5 * m) one_pos (by linarith)).mono fun i => ?_
      have := sylvester ((K.twist 0 q.2).tw 0 (5 * m)) (toMappingCone (u i)) (S.times 1 (𝟙 _))
      have n := comp_null (p i) (exact_cokernel₂ (u i)).null
      rw [← Category.assoc, e, S.times_comp, Category.id_comp] at n
      grw [h_cone_le, S.comp_times, Category.comp_id, of_null _ n] at this; simpa using this

end SteinbergForms.Canonical.Langton
