import Gln.GaussianModel.SteinbergForms.Canonical.Langton.FunctionalProductsLimits
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
namespace SteinbergForms.Canonical.Langton
open CategoryTheory Round Cx Theory Matrix Finset
open scoped NNReal

variable {σ : Type} {𝔅 : Bundles σ} {F G A B U X X' Y : Cx 𝔅} {w : ℝ} {N : ℝ≥0}

def Divisible (𝔅 : Bundles σ) : Prop := ∀ k : ℤ, k ≠ 0 → ∃ c ∈ 𝔅.Hom 1 1, k • c = 1

theorem desc_le (K : Theory 𝔅) (x : A ⟶ B) (a : X ⟶ Y) (b : X' ⟶ Y) (g : _ ⟶ G) : K.ρ (x ⊡ desc a b ≫ g) ≤ K.ρ (x ⊡ a ≫ g) + K.ρ (x ⊡ b ≫ g) := by
  grw [← K.le_right (𝟙 A ⊡ desc (𝟙 X) (0 : X' ⟶ _)) (x ⊡ a ≫ g), ← K.le_right (𝟙 A ⊡ desc (0 : X ⟶ _) (𝟙 X')) (x ⊡ b ≫ g), ← K.add_le]
  simp only [← Category.assoc, tensor_comp, Category.id_comp, ← Preadditive.add_comp, ← tensor_add]
  apply le_of_eq; congr 3; ext1; blocks []

theorem code_step (K : Theory 𝔅) (x : A ⟶ B) (u : X ⟶ Y) (v : X' ⟶ Y) (g : B ⊠ Y ⟶ G) : K.ρ g ≤
    K.ρ (𝟙 B ⊡ u ≫ g) + K.ρ (x ⊡ v ≫ g) + (K.tensor A).ρ (toMappingCone v) + (K.tensor (cone x)).ρ (toMappingCone u) + ((K.tensor A).tw 1 0).h X := by
  have a := K.snake ((exact_cokernel₂ x).tensor Y) (𝟙 B ⊡ u) (𝟙 _) g
  have b := sylvester K (𝟙 A ⊡ v) (x ⊡ 𝟙 Y ≫ g)
  have c := sylvester K (toMappingCone x ⊡ 𝟙 X) (𝟙 _ ⊡ u)
  have d := h_cone_le (K.tensor X) x
  have e := (K.tensor A).exact (exact_cokernel₂ v)
  have f := (K.tensor (cone x)).exact (exact_cokernel₂ u)
  have t := K.le_target (toMappingCone x ⊡ 𝟙 Y)
  have s (K : Theory 𝔅) (Z) {F G : Cx 𝔅} (f : F ⟶ G) : (K.tensor Z).ρ f = K.ρ (𝟙 Z ⊡ f) := K.comm ..
  simp only [← Category.assoc, tensor_comp, Category.id_comp, Category.comp_id, ← tw_tensor, Theory.h, tensor_ρ, tensor_id] at a b c d t
  simp only [← tw_tensor, Theory.h, s, tensor_id] at e f ⊢
  linarith

theorem null_desc {a : X ⟶ Y} {b : X' ⟶ Y} {g : Y ⟶ G} (h : Null (desc a b ≫ g)) : Null (a ≫ g) ∧ Null (b ≫ g) :=
  ⟨by simpa [← Category.assoc] using comp_null (lift (𝟙 _) 0) h, by simpa [← Category.assoc] using comp_null (lift 0 (𝟙 _)) h⟩

theorem exists_join (f : X ⟶ Y) (e : ℕ → (U ⟶ Y)) (S : Finset ℕ) : ∃ (Z : Cx 𝔅) (u : Z ⟶ Y),
    (∀ {G} (g : Y ⟶ G), Null (u ≫ g) → Null (f ≫ g) ∧ ∀ a ∈ S, Null (e a ≫ g)) ∧ (∀ K : Theory 𝔅, K.h Z ≤ K.h X + #S * K.h U) ∧
      ∀ (K : Theory 𝔅) {A B G} (x : A ⟶ B) (g : _ ⟶ G), K.ρ (x ⊡ u ≫ g) ≤ K.ρ (x ⊡ f ≫ g) + ∑ a ∈ S, K.ρ (x ⊡ e a ≫ g) := by
  induction S using Finset.induction with
  | empty => exact ⟨X, f, by simp⟩
  | insert a S n r =>
    obtain ⟨Z, u, p, q, r⟩ := r
    refine ⟨_, desc u (e a), fun g h => ?_, fun K => ?_, fun K _ _ _ x g => by grw [desc_le, r, sum_insert n]; linarith⟩
    · have := p g (null_desc h).1
      exact ⟨this.1, (forall_mem_insert ..).2 ⟨(null_desc h).2, this.2⟩⟩
    · grw [← K.exact (exact_glue _), K.le_source (inl _), K.le_target (Cx.snd _), q]; simp [n]; linarith

def IsCode (s : Sec 𝔅 w 1) (R N : ℕ) (f : X ⟶ Y) (e : ℕ → (U ⟶ Y)) : Prop :=
  ∀ (S : Finset ℕ) {n K m}, (∀ a ∈ S, N ≤ a) → R + n ≤ #S + N + 1 → Nil s n K → 0 ≤ m →
    (∀ j < N, ∀ k ≤ N, (K.tw (j + 1) (k * w - w)).h 𝔅.unit ≤ m) → ∀ {G} (g : Y ⟶ G), (Null (f ≫ g) ∧ ∀ a ∈ S, Null (e a ≫ g)) →
      K.ρ g ≤ Fintype.card U.ι * (4 ^ N * (#S + N) * m)

theorem isCode_zero (Q : Divisible 𝔅) (s : Sec 𝔅 w 1) {R} (y : Pure (free ⟨1, 𝔅.one_mem⟩ (Fin R) 0) 0 0) :
    IsCode s R 0 (0 : X ⟶ _) fun a => pure_unit.map y (.of fun i _ => a ^ i.1) := fun S n K m _ l z p _ G g h => by
    refine le_trans (b := 0) ?_ (by positivity)
    obtain _ | n := n; exact (K.le_source g).trans (z _)
    let v := S.orderEmbOfCardLe (k := R) (by omega)
    let V : Matrix (Fin R) (Fin R) ℤ := (vandermonde fun i => (v i : ℤ))ᵀ
    obtain ⟨c, a, b⟩ := Q V.det (by rw [det_transpose]; exact det_vandermonde_ne_zero_iff.2 (Nat.cast_injective.comp v.injective))
    have : Null (y.map y (V * V.adjugate) ≫ g) := by
      convert sum_mem fun i (_ : i ∈ univ) => comp_null (y.map pure_unit (.of fun _ => V.adjugate i)) (h.2 _ (orderEmbOfCardLe_mem S _ i : v i ∈ S))
      simp only [← Category.assoc, y.map_comp pure_unit y, ← Preadditive.sum_comp, ← _root_.map_sum]
      congr 2; ext; simp [mul_apply, Matrix.sum_apply, V, v]
    refine (K.of_null ?_).le
    convert comp_null (hom (F := free ⟨1, 𝔅.one_mem⟩ (Fin R) 0) (diagonal fun _ => c) (fun i j => ⟨by by_cases i = j <;> simp [*], by simp⟩) (by simp)) this
    rw [mul_adjugate, map_zsmul, Pure.map_one, ← Category.assoc, Preadditive.comp_zsmul]
    refine (Category.id_comp g).symm.trans (congrArg (· ≫ g) ?_)
    ext1; change 1 = V.det • (1 * diagonal _); rw [one_mul, ← diagonal_smul, ← diagonal_one]; simp only [Pi.smul_def, b]

theorem h_pure (K : Theory 𝔅) {t} (a : Pure A (fun _ => t) 0) : K.h A = Fintype.card A.ι * (K.tw 0 t).h 𝔅.unit := by
  rw [Theory.h, ← Theory.unit, Theory.comm, ← tensor_ρ, tensor_pure _ a]; rfl

theorem IsCode.succ {s : Sec 𝔅 w 1} {R N : ℕ} {f : X ⟶ Y} {e : ℕ → (U ⟶ Y)} (r : IsCode s R N f e) (pU : U.Pure (fun _ => N * w) 0)
    (pX : X.Pure (fun _ => N * w - w) 0) (cX : Fintype.card X.ι = N * Fintype.card U.ι) :
    IsCode s R (N + 1) (desc (𝟙 s.B ⊡ f) (s.x ⊡ e N)) fun a => 𝟙 s.B ⊡ e a := fun S n K m o l z p b G g h => by
  obtain _ | n := n; exact (K.le_source g).trans ((z _).trans (by positivity))
  obtain ⟨Z, u, x, y, t⟩ := exists_join f e S
  have h₁ := t K (𝟙 _) g
  rw [sum_eq_zero fun a m => K.of_null (h.2 a m), K.of_null (null_desc h.1).1] at h₁
  have h₂ := desc_le K s.x u (e N) g
  have h₀ := K.le_right (s.x ⊡ 𝟙 _) (𝟙 _ ⊡ u ≫ g)
  rw [← Category.assoc, tensor_comp, Category.comp_id, Category.id_comp] at h₀
  rw [K.of_null (null_desc h.1).2] at h₂
  have k : #(insert N S) = #S + 1 := card_insert_of_notMem fun m => by simpa using o _ m
  replace o (a) (m : a ∈ S) := Nat.le_of_succ_le (o a m)
  have v := null_desc (exact_cokernel₂ (desc u (e N))).null
  have h₃ := r (insert N S) ((forall_mem_insert ..).2 ⟨le_rfl, o⟩) (by omega) z p (fun j _ k _ => b j (by omega) k (by omega)) _
    ⟨(x _ v.1).1, (forall_mem_insert ..).2 ⟨v.2, (x _ v.1).2⟩⟩
  have h₄ := r S (m := 2 * m) o (by omega) (Cuts.refl z) (by positivity) (fun j _ k _ => by
    have x := b (j + 1) (by omega) k (by omega)
    have y := b j (by omega) (k + 1) (by omega)
    have := ((K.tw (j + 1) (k * w - w)).tri_cut s).trd.ρ_le (𝟙 𝔅.unit)
    simp [add_mul] at this x y; linarith only [this, x, y]) _ (x _ (exact_cokernel₂ u).null)
  have b₀ : (K.tw 1 (N * w - w)).h 𝔅.unit ≤ m := by simpa using b 0 (by simp) N (by simp)
  have b₁ : (K.tw 1 (N * w)).h 𝔅.unit ≤ m := by simpa [add_mul] using b 0 (by simp) (N + 1) le_rfl
  have h₅ := y (K.tw 1 0)
  simp only [h_pure _ pX, h_pure _ pU, tw_tw, add_zero, zero_add] at h₅
  grw [b₀, b₁, cX] at h₅
  rw [cut, smul_ρ, NNReal.coe_inv, inv_mul_le_iff₀ (by simp [Fintype.card_pos])] at h₄
  have c := code_step K s.x u (desc u (e N)) g
  simp only [tensor_source, smul_tw, Theory.h, smul_ρ, one_smul] at c h₅
  have d := mul_le_mul_of_nonneg_left (add_le_add h₃ h₅) (Fintype.card s.B.ι).cast_nonneg
  have := le_mul_of_one_le_left (b := Fintype.card s.B.ι * (Fintype.card U.ι * ((#S + N + 1) * m))) (by positivity) (one_le_pow₀ (n := N) (a := (4 : ℝ)) (by simp))
  have q : 0 ≤ Fintype.card s.B.ι * (Fintype.card U.ι * m) := by positivity
  rw [Fintype.card_prod]; push_cast [k, pow_succ] at c d h₄ ⊢
  linarith only [c, d, h₀, h₁, h₂, h₄, this, q, mul_nonneg q (pow_nonneg zero_le_four N)]

theorem exists_code (Q : Divisible 𝔅) (s : Sec 𝔅 w 1) (R : ℕ) : ∀ N : ℕ, ∃ (U X Y : Cx 𝔅) (f : X ⟶ Y) (e : ℕ → (U ⟶ Y)), IsCode s R N f e ∧
    (U.Pure (fun _ => N * w) 0 ∧ X.Pure (fun _ => N * w - w) 0 ∧ Y.Pure (fun _ => N * w) 0) ∧
      0 < Fintype.card U.ι ∧ Fintype.card X.ι = N * Fintype.card U.ι ∧ Fintype.card Y.ι = R * Fintype.card U.ι
  | 0 => ⟨_, free (𝔅.O 0) Empty 0, _, _, _, isCode_zero Q s ⟨by simp, by simp⟩, by refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [Pi.zero_def], by simp⟩
  | N + 1 => by
    obtain ⟨U, X, Y, f, e, r, ⟨pU, pX, pY⟩, cU, cX, cY⟩ := exists_code Q s R N
    have c : Fintype.card s.A.ι = Fintype.card s.B.ι := by simpa using s.ratio
    have x : Pure _ (fun _ => (N + 1 : ℕ) * w - w) 0 := s.target.tensor pX (by ext; simp; ring)
    have y : Pure _ (fun _ => (N + 1 : ℕ) * w - w) 0 := s.source.tensor pU (by ext; simp; ring)
    exact ⟨_, _, _, _, _, r.succ pU pX cX, ⟨s.target.tensor pU (by ext; simp; ring), ⟨Sum.rec x.1 y.1, Sum.rec x.2 y.2⟩, s.target.tensor pY (by ext; simp; ring)⟩,
      by simp [cU, Fintype.card_pos], by simp [c, cX]; ring, by simp [cY]; ring⟩

def Onto (s : Sec 𝔅 w N) (K : Theory 𝔅) (b : ℕ) : Prop :=
  ∀ Z F, ∀ m ≥ 0, (∀ j < b, ∀ k < b, ((K.tensor Z).tw (j + 1) (-k * w)).h F ≤ m) → (K.tensor Z).corank (𝟙 F) s ≤ b * m

theorem exists_onto (n : ℕ) {M : ℝ} (o : 1 < M) : ∃ b, ∀ {σ} {𝔅 : Bundles σ} {K : Theory 𝔅} {w N}, Divisible 𝔅 → K.Dim n → 0 ≤ w → Sec 𝔅 w N → M ≤ N →
    ∃ t : Sec 𝔅 w N, Onto t K b := by
  obtain ⟨R, l⟩ := exists_nat_gt (n / (M - 1))
  rw [div_lt_iff₀ (sub_pos.2 o)] at l
  have : 1 ≤ R := Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith)
  refine ⟨4 ^ (R + n) * (R + n) + (R + n + 1), fun {σ 𝔅 K w N} Q d p t u => ?_⟩
  obtain ⟨s, z⟩ := d.exists p
  obtain ⟨U, X, Y, f, e, r, ⟨-, pX, pY⟩, cU, cX, cY⟩ := exists_code Q s R (R + n)
  have : Nonempty Y.ι := Fintype.card_pos_iff.1 (by rw [cY]; positivity)
  have T := pure_free (𝔅 := 𝔅) (fun _ => w - (R + n) * w) t.B.ι 0
  have x : Pure _ 0 0 := pX.tensor T (by ext; simp)
  have y := pure_free (𝔅 := 𝔅) 0 (Y.ι × t.A.ι) 0
  obtain ⟨i⟩ : Nonempty (X.ι × t.B.ι ↪ Y.ι × t.A.ι) := Function.Embedding.nonempty_of_card_le <| by
    simp only [Fintype.card_prod, cX, cY]; rify; grw [t.ratio', ← u, l]; linarith
  refine ⟨⟨y.map x (submatrix 1 i id) ≫ f ⊡ 𝟙 _, y, pY.tensor T (by ext; simp), by simp [t.ratio, mul_assoc]⟩, fun Z F m q b => ?_⟩
  let L := ((K.tensor Z).tensor F).tw 0 (w - (R + n) * w)
  have a := r ∅ (K := L) (by simp) (by simp) (((z.tensor _).tensor _).tw ..) q (fun j _ k v => by
    convert b j (by omega) (R + n - k) (by omega) using 1
    rw [tw_tw, ← tw_tensor, Theory.h, tensor_ρ, Theory.comm, Theory.unit]; simp [v]; congr 2; ring) _ ⟨(exact_cokernel₂ f).null, by simp⟩
  have c := L.exact (exact_cokernel₂ f)
  have g : Fintype.card t.B.ι * L.ρ f ≤ (K.tensor Z).ρ (𝟙 F ⊡ (y.map x (submatrix 1 i id) ≫ f ⊡ 𝟙 _)) := by
    grw [← le_right₂ _ _ (x.map y (submatrix 1 id i)), reassoc_of% pure_split, Theory.comm, ← tensor_ρ, ← tensor_ρ, tensor_pure _ T]; rfl
  have h : L.h Y = Fintype.card Y.ι * ((K.tensor Z).tw 0 w).h F := by
    rw [h_pure _ pY, tw_tw, ← tw_tensor, Theory.h, tensor_ρ, Theory.comm, Theory.unit]; simp
  grw [corank, Theory.rank, ← g]
  have : (1 : ℝ) ≤ R := by simpa
  refine le_trans (b := 4 ^ (R + n) * (R + n) * m / R) ?_ (by grw [div_le_self (by positivity) this]; gcongr; norm_cast; omega)
  simp [cY] at a h ⊢; field_simp; linarith

end SteinbergForms.Canonical.Langton
