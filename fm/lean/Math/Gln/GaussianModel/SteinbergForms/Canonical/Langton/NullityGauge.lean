import Gln.GaussianModel.SteinbergForms.Canonical.Langton.FibreFunctional
import Gln.GaussianModel.SteinbergForms.Canonical.Langton.WideSectionCones

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Finset
open Theory hiding h_tensor
open scoped NNReal

variable {σ : Type} {N : ℕ}

variable (σ N) in
theorem exists_markov {p : ℕ} {ρ : ℝ} (o : p * ρ = 1) : ∃ (c : ℕ) (C : ℝ≥0), ∀ {𝔅 : Bundles σ} {K : Theory 𝔅} {F m}, K.Dim N →
    (∀ j, Int.natAbs j ≤ c → ∀ k ≤ N, (K.tw j (k * ρ)).h F ≤ m) → ∀ {w : σ → ℝ} {δ i}, (∀ s, |w s| ≤ 1) → |δ| ≤ η i →
      (K.twist 0 w).h F ≤ ((K.twist 0 w).tw 0 δ).h F + η i * C * m := by
  have z : 0 < ρ := pos_of_mul_pos_right (o ▸ one_pos) p.cast_nonneg
  refine ⟨reach N + 1 + 2 * N + N * p * N, cost N * (spread N (1 + (reach N + 1)) * (3 ^ N) ^ (N * p)), fun {𝔅 K F m} d h w δ i b l => ?_⟩
  have q : 0 ≤ m := (nonneg ..).trans (h 0 (by simp) 0 (by simp))
  obtain ⟨s, n, v⟩ := d ρ 0 fun _ => ⟨le_rfl, z.le⟩
  have a (e : ℕ) (j : ℤ) (k : ℕ) (x : j.natAbs + e * N ≤ reach N + 1 + 2 * N + N * p * N) (y : k ≤ N + e) : (K.tw j (k * ρ)).h F ≤ (3 ^ N) ^ e * m := by
    induction e generalizing j k with
    | zero => simpa using h j (by omega) k y
    | succ e r =>
      obtain u | u := le_or_gt k N; exact (h j (by omega) k u).trans (le_mul_of_one_le_left q (one_le_pow₀ (one_le_pow₀ (by simp))))
      rw [add_one_mul] at x
      simpa [pow_succ', mul_assoc] using h_succ_le v (n.tw j (k * ρ - ρ)) (by positivity) fun i _ => le_of_eq_of_le
        (by rw [twist_zero, tw_tw, Nat.cast_sub (by omega)]; congr 2; push_cast; ring) (r (j + i) (k - (i + 1)) (by omega) (by omega))
  refine (h_le_near (d.tensor _) (m := spread N (1 + (reach N + 1)) * ((3 ^ N) ^ (N * p) * m)) (fun j x t y => ?_) l).trans_eq (by simp [mul_assoc, twist])
  have := (d.tw j 0).twist_le (F := F) (w := w + fun _ => t) (R := 1 + (reach N + 1)) (by positivity)
    (fun i _ k u => le_of_eq_of_le (by simp [mul_assoc, o]) (a (N * p) (j + i) (k * p) (by omega) (by grw [u]; simp))) fun s => by grw [Pi.add_apply, abs_add_le, b, y]; simp
  rw [← twist]; simpa [tw, ← Pi.zero_def] using this

variable {𝔅 𝔉 : Bundles σ} {F G A B : Cx 𝔅} {K : Theory 𝔅} {W U : Window σ} {r : ℝ}

theorem h_le_card {ε} (h : ∀ i, (K.twist (-F.deg i) (𝔅.width (F.line i))).h 𝔅.unit ≤ ε) : K.h F ≤ Fintype.card F.ι * ε := by
  generalize e : Fintype.card F.ι = n
  rw [← K.tensor_unit, Theory.h_tensor]
  induction n generalizing F with
  | zero => simp [K.tensor_empty (Fintype.card_eq_zero_iff.1 e)]
  | succ n r =>
    have : Nonempty F.ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨i, m⟩ := Finite.exists_max F.deg
    have s : F.Sorted fun j => if j = i then 1 else 0 := fun a b z => by have := (F.d_mem a b).2 z; have := m a; grind
    have o (j : (s.part 1 2).ι) : j.1 = i := by have := j.2; grind
    let _ : _root_.Unique (s.part 1 2).ι := ⟨⟨i, by simp⟩, fun j => Subtype.ext (o j)⟩
    rw [← K.tensor_part s (a := 0) (b := 2) (by grind), Nat.cast_succ, add_one_mul]
    refine ((K.tri (s.extension (b := 1) (by simp) (by simp))).snd.ρ_le _).trans (add_le_add (r (fun _ => h _) ?_) ?_)
    · exact (Fintype.card_congr (Equiv.subtypeEquivRight (q := (¬· = i)) (by grind))).trans (by simp [e])
    · rw [K.tensor_pure (w := 𝔅.width (F.line i)) (n := F.deg i) ⟨fun j => by simp [o j], fun j => by simp [o j]⟩, Fintype.card_unique]; simpa using h i

theorem level_nonneg (K : Theory 𝔅) (W j) (f : F ⟶ G) : 0 ≤ level K W j f := sum_nonneg (by simp)

@[simps] def Invariant.mix (δ ψ : Invariant 𝔅) (c : ℝ) : Invariant 𝔅 :=
  ⟨fun F => δ F + c * ψ F, fun e => by rw [δ.iso e, ψ.iso e], by simp [Invariant.move], by intros; simp only [Invariant.copies]; ring⟩

theorem exists_gauge {q u v : σ → ℝ} {θ : ℝ≥0} (z : A ⟶ B) (a : (K.twist 0 q).tensor A = K.twist 0 u) (b : (K.twist 0 q).tensor B = K.twist 0 v)
    (x : (0, u) ∈ U) (y : (0, v) ∈ U) (l : ∀ F, |(K.twist 0 u).h F - (K.twist 0 v).h F| ≤ θ * size K W (𝟙 F)) : ∃ ψ, Gauge K W U 1 θ ψ ∧
      (∀ F, ψ F ≤ (((K.twist 0 q).tw (-1) 0).tensor (cone z)).h F) ∧
        ∀ F {G} (s : B ⟶ G), (K.twist 0 q).ρ (𝟙 F ⊡ s) ≤ ψ F + θ * size K W (𝟙 F) + (K.twist 0 q).ρ (𝟙 F ⊡ (z ≫ s)) := by
  generalize K.twist 0 q = L at *
  have p {F G} (f : F ⟶ G) : L.ρ (f ⊡ 𝟙 A) = (K.twist 0 u).ρ f := congr(($a).ρ f)
  have q {F G} (f : F ⟶ G) : L.ρ (f ⊡ 𝟙 B) = (K.twist 0 v).ρ f := congr(($b).ρ f)
  simp only [abs_le] at l
  refine ⟨(probe L (𝟙 A)).mix (probe L z) (-1), ⟨fun F => ?_, fun {F G} f => ?_, fun {F G} f => ?_⟩, fun F => ?_, fun F G s => ?_⟩ <;>
    simp only [Invariant.mix_val, probe_val, p, NNReal.coe_one, one_mul]
  · grw [← le_level K x, tw_zero, abs_le]; have := a ▸ L.le_tensor_source (𝟙 F) z; constructor <;> linarith [L.nonneg (𝟙 F ⊡ z)]
  · have := sylvester L (f ⊡ 𝟙 A) (𝟙 G ⊡ z)
    rw [p, h_tensor, a] at this
    have e := L.le_left₁ (𝟙 F) f z
    simp only [tensor_comp, Category.id_comp, Category.comp_id] at this e; linarith [le_level K x (-1) (𝟙 (cone f)), h_le_fibre (K.twist 0 u) f]
  · have := L.frobenius (𝟙 G ⊡ z) (𝟙 G ⊡ 𝟙 B) (toMappingCone f ⊡ 𝟙 B)
    have e := L.le_right₁ (toMappingCone f) (𝟙 _) z
    simp only [tensor_comp, Category.id_comp, Category.comp_id, q] at this e
    linarith [le_level K y 1 (𝟙 F), h_cone_le (K.twist 0 v) f, (l G).1, (l (cone f)).2]
  · have := h_le_fibre (L.tensor F) z
    rw [← tw_tensor, Theory.h_tensor, a, tensor_ρ, L.comm] at this; rw [Theory.h_tensor]; linarith
  · have := sylvester L (𝟙 F ⊡ z) (𝟙 F ⊡ s)
    rw [h_tensor, b, tensor_comp, Category.id_comp] at this; linarith [(l F).1]

namespace Sides.Controls
variable {S : Sides 𝔅 r} {p : Bool} {f g : Cx 𝔅 → ℝ}

theorem mono (h : S.Controls K W p g) (l : ∀ F, f F ≤ g F) : S.Controls K W p f := fun R ε z =>
  have ⟨b, U, C, ψ, x, y, s, e⟩ := h R ε z; ⟨b, U, C, ψ, x, y, s, fun F => (l F).trans (e F)⟩

theorem of_le {C : ℝ} (h : ∀ F, g F ≤ C * defect K W F) : S.Controls K W p g := fun _ _ _ =>
  ⟨default, ∅, C.toNNReal, ⟨0, by simp, by simp, by simp⟩, by simp, ⟨by simp [level], by simp [level], fun _ => by grw [← size_nonneg, ← size_nonneg]; simp [level]⟩,
    fun _ _ => by dsimp; positivity, fun F => by have := defect_nonneg K W F; grw [h, ← size_nonneg, ← level_nonneg, add_zero, ← Real.le_coe_toNNReal]; simp⟩

theorem add (h : S.Controls K W p f) (k : S.Controls K W p g) : S.Controls K W p fun F => f F + g F := fun R ε z => by
  classical
  obtain ⟨a, U, C, φ, u, x, s, e⟩ := h R _ (half_pos z)
  obtain ⟨b, V, D, ψ, v, y, t, o⟩ := k R _ (half_pos z)
  have l (j F) : C * level K U j (𝟙 F) + D * level K V j (𝟙 F) ≤ (C + D) * level K (U ∪ V) j (𝟙 F) := by
    rw [add_mul]; unfold level; gcongr <;> simp
  have m (F : Cx 𝔅) : C * level K W 0 (𝟙 F ⊡ a.x) + D * level K W 0 (𝟙 F ⊡ b.x) ≤ (C + D) * level K W 0 (𝟙 F ⊡ desc a.x b.x) := by
    rw [add_mul]; unfold level; gcongr
    exacts [by simpa using le_right₂ _ (𝟙 F) (lift (𝟙 _) 0) (desc a.x b.x), by simpa using le_right₂ _ (𝟙 F) (lift 0 (𝟙 _)) (desc a.x b.x)]
  refine ⟨a.join b, U ∪ V, C + D, φ.mix ψ 1, forall_mem_union.2 ⟨u, v⟩, ⟨fun F => ?_, fun f => ?_, fun f => ?_⟩, fun F w => ?_, fun F => ?_⟩ <;>
    simp only [Invariant.mix_val, one_mul, NNReal.coe_add]
  · grw [abs_add_le, x.abs_le, y.abs_le, l]
  · grw [x.sub f, y.sub f, ← l]; linarith
  · grw [x.quot f, y.quot f, ← l]; push_cast; linarith
  · grw [s F w, t F w]; push_cast; linarith
  · grw [e, o]; push_cast; linarith [m F]

theorem sum {ι : Type} {s : Finset ι} {g : ι → Cx 𝔅 → ℝ} (h : ∀ i ∈ s, S.Controls K W p (g i)) : S.Controls K W p fun F => ∑ i ∈ s, g i F :=
  (sum_induction g _ (fun _ _ => add) (of_le (C := 0) (by simp)) h).mono (by simp)

theorem mul (h : S.Controls K W p g) (k : ℕ) : S.Controls K W p fun F => k * g F := (sum (s := range k) fun _ _ => h).mono (by simp)

end Sides.Controls

namespace Embedding
variable (e : Embedding 𝔅 𝔉)

@[simps] def tensorLike (F G : Cx 𝔅) : Like (e.obj (F ⊠ G)) (e.obj F ⊠ e.obj G) :=
  { e := .refl _, line := by simp [e.line_smul], deg _ := rfl
    d i j := by by_cases i.1 = j.1 <;> by_cases i.2 = j.2 <;> simp [sgn, Matrix.one_apply, e.map_smul, Units.smul_def, *] }

def coneLike (f : F ⟶ G) : Like (e.obj (cone f)) (cone (e.map f)) :=
  { e := .refl _, line := by rintro (i | i) <;> rfl, deg _ := rfl, d := by rintro (i | i) (j | j) <;> simp }

@[simp] theorem map_id : e.map (𝟙 F) = 𝟙 _ := by ext1; simp

theorem ρ_tensor (L : Theory 𝔉) (f : F ⟶ G) (g : A ⟶ B) : L.ρ (e.map f ⊡ e.map g) = L.ρ (e.map (f ⊡ g)) :=
  L.like (e.tensorLike ..) (e.tensorLike ..) (by simp [e.map_smul])

@[simps] def pull (δ : Invariant 𝔉) : Invariant 𝔅 where
  val F := δ (e.obj F)
  iso i := δ.iso (Functor.mapIso { obj := e.obj, map := e.map, map_comp _ _ := Cx.hom_ext Matrix.map_mul } i)
  move g F := by rw [← δ.move g (e.obj F)]; exact δ.like { e := .refl _, line := by simp [e.line_smul], deg _ := rfl, d := by simp [e.map_smul] }
  copies F a _ _ := by
    have (a : Type) [Fintype a] [DecidableEq a] := (δ.tensor (e.obj F)).pure (A := e.obj (free ⟨1, 𝔅.one_mem⟩ a 0)) (t := 0) ⟨by simp [e.width, Pi.zero_def], by simp⟩
    rw [δ.like (e.tensorLike ..), δ.comm]; simpa using this a

end SteinbergForms.Canonical.Langton.Embedding
